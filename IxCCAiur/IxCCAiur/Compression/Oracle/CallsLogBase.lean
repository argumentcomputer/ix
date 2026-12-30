import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import Ix.Cert.Aggr.FixedCheckM
import CryptixProofs.CertiFRI.P3.ByteOracle

/-! # Oracle Query-Logging Scaffold for the Child Verifier (`CallsLogBase`)

Bridges the `CompressWrapPureG.OracleTrace` representation of the oracle-parameterized pure
Protocol `v6` verifier mirror to the `Cryptix.CertiFRI.Oracle.Log ByteAns` / `CallsLogged` / `FixedCheckM`
interface used by the relativized-ROM recursion engine:

1. **Trace-to-log conversion (`oracleTraceToLog`):** maps each `(k, d) : KeyedInput × Digest` in an
   `OracleTrace` to `⟨k, d⟩ : Sigma ByteAns`, proving:
   - `TraceConsistent G tr` yields `OracleConsistent (oracleTraceToLog tr) G` (and `Agrees`), and
     under `TraceFunctional tr` the two are equivalent;
   - `dlookup_oracleTraceToLog_eq_some_iff_of_consistent` and `dlookup_oracleTraceToLog_isSome_iff`;
   - `CallsLogged` combinators (`nil`, `singleton`, `cons`, `append`, prefix monotonicity,
     `of_mem`, and order/deduplication invariance via `List.Perm` and `List.dedup` when
     `TraceConsistent G`);
   - `runQueries` / `runTrace` / `pinnedBatchCheckWeakM` / `fixedCheckWeakM` log-completeness
     corollaries from `TraceConsistent` + query-set coverage.
2. **Trace & `TracksV6Queries` combinators:** extends `CompressWrapPureG.TracksQueries` with
   `AllV6BatchQueries` (`pure`, `bind`, `map`, `ite`, `congr`, plus trace-membership `@[simp]`
   lemmas for `logPure`, `logBind`, `logMap`).
3. **Primitive log-coverage lemmas:** relates the single recorded entry of
   `v6TranscriptBatchHashGWithLog`, `v6MerkleLeafHashCheckedGWithLog`, and
   `v6MerkleCompressGWithLog` (handling `validBlake3Input` cleanly) to the exact
   `DomainSep.v6Batch.{transcriptInput, leafInput, nodeInput}` queries issued by
   `Ix.Cert.Aggr.FixedCheckM.sampleWordM` and `Cryptix.CertiFRI.P3.ByteQueries.merkleQuery` (for both base
   and `flatten3` cubic-extension rows, and internal nodes).
4. **Full query-logging verifier mirror (`*GWithLog`):** equips all 34 oracle-parameterized
   definitions of `CompressWrapPureG` (transcript, MMCS, PCS/multi-arity FRI, pinned/shard/batch,
   root, and `RecursionEntryPure` child-verifier entry points) with exact short-circuiting query
   logs, proving `TracksV6Queries` (hence `TracksQueries`, exact value agreement,
   `TraceConsistent`, `OracleConsistent`, and `AllV6BatchQueries`) for each.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false

namespace CallsLogBase

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG
  RecursionEntryPure WireBridge
open Cryptix.CertiFRI.Oracle (Log OracleComp)
open Cryptix.CertiFRI.Oracle.OracleComp (Outcome)
open Cryptix.CertiFRI.P3 (Digest DomainSep Goldilocks GoldilocksExt3)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.ByteFaithful (Agrees)
open Cryptix.CertiFRI.P3.ByteQueries (merkleQuery)
open Ix.Cert.Aggr.Recursion (CallsLogged)
open Ix.Cert.Aggr.RelativizedRom (OracleConsistent)
open Ix.Cert.Aggr.FixedCheckM (runQueries runTrace pinnedBatchCheckWeakM
  pinnedBatchCheckWeakQueries pinnedBatchCheckWeakCalls fixedCheckWeakM
  pinnedBatchCheckWeakM_complete_of_callsLogged fixedCheckWeakM_complete_of_logged
  callsLogged_runTrace_iff callsLogged_refl callsLogged_trans callsLogged_of_prefix
  sampleBytesM sampleWordM)

/-! ## Section 1: `OracleTrace` Conversion and Consistency -/

/-- Convert an `OracleTrace` of `(input, digest)` pairs into a `Cryptix.CertiFRI.Oracle.Log ByteAns`. -/
def oracleTraceToLog (tr : OracleTrace) : Log ByteAns :=
  tr.map fun e => ⟨e.1, e.2⟩

@[simp] theorem oracleTraceToLog_nil : oracleTraceToLog [] = [] := rfl

@[simp] theorem oracleTraceToLog_cons (e : DomainSep.KeyedInput × Digest) (tr : OracleTrace) :
    oracleTraceToLog (e :: tr) = ⟨e.1, e.2⟩ :: oracleTraceToLog tr := rfl

@[simp] theorem oracleTraceToLog_append (tr₁ tr₂ : OracleTrace) :
    oracleTraceToLog (tr₁ ++ tr₂) = oracleTraceToLog tr₁ ++ oracleTraceToLog tr₂ :=
  List.map_append

@[simp] theorem oracleTraceToLog_length (tr : OracleTrace) :
    (oracleTraceToLog tr).length = tr.length := by
  simp [oracleTraceToLog]

@[simp] theorem mem_oracleTraceToLog_iff {tr : OracleTrace} {x : DomainSep.KeyedInput}
    {y : Digest} :
    (⟨x, y⟩ : Sigma ByteAns) ∈ oracleTraceToLog tr ↔ (x, y) ∈ tr := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hmem, heq⟩ := List.mem_map.mp h
    cases heq
    exact hmem
  · intro h
    exact List.mem_map.mpr ⟨(x, y), h, rfl⟩

/-- A trace assigns at most one digest to each keyed input (no conflicting duplicate keys). -/
def TraceFunctional (tr : OracleTrace) : Prop :=
  ∀ e₁ ∈ tr, ∀ e₂ ∈ tr, e₁.1 = e₂.1 → e₁.2 = e₂.2

theorem traceConsistent_nil (G : ByteOracleFn) : TraceConsistent G [] :=
  fun _ h => by cases h

theorem traceConsistent_singleton (G : ByteOracleFn) (x : DomainSep.KeyedInput) :
    TraceConsistent G [(x, G x)] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

theorem traceConsistent_cons_iff {G : ByteOracleFn} {e : DomainSep.KeyedInput × Digest}
    {tr : OracleTrace} :
    TraceConsistent G (e :: tr) ↔ G e.1 = e.2 ∧ TraceConsistent G tr := by
  constructor
  · intro h
    exact ⟨h e List.mem_cons_self, fun e' he' => h e' (List.mem_cons_of_mem e he')⟩
  · rintro ⟨he, htr⟩ e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact he
    · exact htr e' hmem

theorem traceConsistent_append_iff {G : ByteOracleFn} {tr₁ tr₂ : OracleTrace} :
    TraceConsistent G (tr₁ ++ tr₂) ↔ TraceConsistent G tr₁ ∧ TraceConsistent G tr₂ := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.mp he with h | h
    · exact h₁ e h
    · exact h₂ e h

theorem traceConsistent_of_subset {G : ByteOracleFn} {tr₁ tr₂ : OracleTrace} (hsub : tr₁ ⊆ tr₂)
    (h : TraceConsistent G tr₂) : TraceConsistent G tr₁ :=
  fun e he => h e (hsub he)

theorem traceFunctional_of_consistent {G : ByteOracleFn} {tr : OracleTrace}
    (h : TraceConsistent G tr) : TraceFunctional tr :=
  fun e₁ h₁ e₂ h₂ hk => by rw [← h e₁ h₁, ← h e₂ h₂, hk]

private theorem mem_of_dlookup_eq_some_aux {X : Type} {Y : X → Type} [DecidableEq X] :
    ∀ {l : Log Y} {x : X} {y : Y x}, l.dlookup x = some y → (⟨x, y⟩ : Sigma Y) ∈ l
  | [], _, _, h => by cases h
  | ⟨a, b⟩ :: rest, x, y, h => by
    by_cases hxa : x = a
    · subst hxa
      rw [List.dlookup_cons_eq] at h
      cases Option.some.inj h
      exact List.mem_cons_self
    · rw [List.dlookup_cons_ne _ ⟨a, b⟩ hxa] at h
      exact List.mem_cons_of_mem _ (mem_of_dlookup_eq_some_aux h)

/-- Every resolved lookup in `oracleTraceToLog tr` comes from a matching entry of `tr`. -/
theorem mem_of_dlookup_oracleTraceToLog_eq_some {tr : OracleTrace} {x : DomainSep.KeyedInput}
    {y : Digest} (h : (oracleTraceToLog tr).dlookup x = some y) : (x, y) ∈ tr :=
  mem_oracleTraceToLog_iff.mp (mem_of_dlookup_eq_some_aux h)

/-- `oracleTraceToLog tr` resolves `x` to some digest iff `x` occurs in `tr`. -/
theorem dlookup_oracleTraceToLog_isSome_iff (tr : OracleTrace) (x : DomainSep.KeyedInput) :
    (∃ y : Digest, (oracleTraceToLog tr).dlookup x = some y) ↔ ∃ y : Digest, (x, y) ∈ tr := by
  induction tr with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    by_cases hxa : x = a
    · subst hxa
      simp [List.dlookup_cons_eq]
    · simp only [oracleTraceToLog_cons,
        List.dlookup_cons_ne _ (⟨a, b⟩ : Sigma ByteAns) hxa, List.mem_cons,
        Prod.mk.injEq, hxa, false_and, false_or]
      exact ih

/-- On a functional trace, `dlookup` returns `some y` iff `(x, y) ∈ tr`. -/
theorem dlookup_oracleTraceToLog_eq_some_iff_of_functional {tr : OracleTrace}
    (hf : TraceFunctional tr) (x : DomainSep.KeyedInput) (y : Digest) :
    (oracleTraceToLog tr).dlookup x = some y ↔ (x, y) ∈ tr := by
  constructor
  · exact mem_of_dlookup_oracleTraceToLog_eq_some
  · intro hmem
    obtain ⟨y', hy'⟩ := (dlookup_oracleTraceToLog_isSome_iff tr x).mpr ⟨y, hmem⟩
    have heq : y' = y := hf (x, y') (mem_of_dlookup_oracleTraceToLog_eq_some hy') (x, y) hmem rfl
    exact heq ▸ hy'

/-- Under `TraceConsistent G tr`, `dlookup` returns `some (G x)` for every queried `x ∈ tr`. -/
theorem dlookup_oracleTraceToLog_eq_some_of_mem {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) {e : DomainSep.KeyedInput × Digest} (he : e ∈ tr) :
    (oracleTraceToLog tr).dlookup e.1 = some (G e.1) := by
  rw [hc e he]
  exact (dlookup_oracleTraceToLog_eq_some_iff_of_functional (traceFunctional_of_consistent hc)
    e.1 e.2).mpr he

/-- Under `TraceConsistent G tr`, `dlookup` returns `some y` iff `x` occurs in `tr` and `y = G x`. -/
theorem dlookup_oracleTraceToLog_eq_some_iff_of_consistent {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) (x : DomainSep.KeyedInput) (y : Digest) :
    (oracleTraceToLog tr).dlookup x = some y ↔ (∃ d : Digest, (x, d) ∈ tr) ∧ y = G x := by
  rw [dlookup_oracleTraceToLog_eq_some_iff_of_functional (traceFunctional_of_consistent hc)]
  constructor
  · intro h
    exact ⟨⟨y, h⟩, (hc (x, y) h).symm⟩
  · rintro ⟨⟨d, hd⟩, rfl⟩
    rwa [hc (x, d) hd]

/-- `TraceConsistent G tr` implies `OracleConsistent (oracleTraceToLog tr) G`. -/
theorem oracleConsistent_of_traceConsistent {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) : OracleConsistent (oracleTraceToLog tr) G :=
  fun x y hxy => hc (x, y) (mem_of_dlookup_oracleTraceToLog_eq_some hxy)

/-- `TraceConsistent G tr` implies `Cryptix.CertiFRI.P3.ByteFaithful.Agrees (oracleTraceToLog tr) G`. -/
theorem agrees_of_traceConsistent {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) : Agrees (oracleTraceToLog tr) G :=
  oracleConsistent_of_traceConsistent hc

/-- Exact characterization of `TraceConsistent G tr` in terms of `OracleConsistent` on
`oracleTraceToLog tr` and absence of conflicting duplicate keys (`TraceFunctional tr`). -/
theorem traceConsistent_iff_oracleConsistent_and_functional (G : ByteOracleFn) (tr : OracleTrace) :
    TraceConsistent G tr ↔ OracleConsistent (oracleTraceToLog tr) G ∧ TraceFunctional tr := by
  constructor
  · intro hc
    exact ⟨oracleConsistent_of_traceConsistent hc, traceFunctional_of_consistent hc⟩
  · rintro ⟨hoc, hf⟩ ⟨x, y⟩ hmem
    exact hoc x y ((dlookup_oracleTraceToLog_eq_some_iff_of_functional hf x y).mpr hmem)

/-- On any functional trace, `TraceConsistent G tr` is equivalent to
`OracleConsistent (oracleTraceToLog tr) G`. -/
theorem traceConsistent_iff_oracleConsistent_of_functional {G : ByteOracleFn} {tr : OracleTrace}
    (hf : TraceFunctional tr) :
    TraceConsistent G tr ↔ OracleConsistent (oracleTraceToLog tr) G := by
  rw [traceConsistent_iff_oracleConsistent_and_functional]
  exact ⟨And.left, fun h => ⟨h, hf⟩⟩

/-- On any trace whose `oracleTraceToLog` has distinct keys (`NodupKeys`), `TraceConsistent G tr`
is equivalent to `OracleConsistent (oracleTraceToLog tr) G`. -/
theorem traceConsistent_iff_oracleConsistent_of_nodupKeys {G : ByteOracleFn} {tr : OracleTrace}
    (hnd : (tr.map Prod.fst).Nodup) :
    TraceConsistent G tr ↔ OracleConsistent (oracleTraceToLog tr) G := by
  refine traceConsistent_iff_oracleConsistent_of_functional ?_
  intro e₁ h₁ e₂ h₂ hk
  induction tr with
  | nil => cases h₁
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact absurd ⟨e₂, h₂', hk.symm⟩ hnd.1
    · exact absurd ⟨e₁, h₁', hk⟩ hnd.1
    · exact ih hnd.2 h₁' h₂'

/-- `TraceConsistent G tr` holds iff `dlookup` on `oracleTraceToLog tr` resolves every entry of
`tr` to its own recorded digest and equals `G` there. -/
theorem traceConsistent_iff_forall_dlookup (G : ByteOracleFn) (tr : OracleTrace) :
    TraceConsistent G tr ↔
      ∀ e ∈ tr, (oracleTraceToLog tr).dlookup e.1 = some e.2 ∧ G e.1 = e.2 := by
  constructor
  · intro hc e he
    exact ⟨(dlookup_oracleTraceToLog_eq_some_iff_of_functional (traceFunctional_of_consistent hc)
      e.1 e.2).mpr he, hc e he⟩
  · intro h e he
    exact (h e he).2

/-! ## Section 2: `CallsLogged` Combinators and Order/Deduplication Invariance -/

theorem callsLogged_nil {X : Type} {Y : X → Type} [DecidableEq X] (l : Log Y) :
    CallsLogged [] l :=
  fun _ _ h => by cases h

theorem callsLogged_singleton_iff {X : Type} {Y : X → Type} [DecidableEq X]
    (x : X) (y : Y x) (l : Log Y) :
    CallsLogged [⟨x, y⟩] l ↔ l.dlookup x = some y := by
  constructor
  · intro h
    exact h x y (List.dlookup_cons_eq _ _ _)
  · intro h x' y' hx'
    by_cases heq : x' = x
    · subst heq
      rw [List.dlookup_cons_eq] at hx'
      cases Option.some.inj hx'
      exact h
    · rw [List.dlookup_cons_ne _ ⟨x, y⟩ heq] at hx'
      cases hx'

theorem callsLogged_cons {X : Type} {Y : X → Type} [DecidableEq X]
    (x : X) (y : Y x) {T l : Log Y} (hxy : l.dlookup x = some y) (hT : CallsLogged T l) :
    CallsLogged (⟨x, y⟩ :: T) l := by
  intro x' y' hx'
  by_cases heq : x' = x
  · subst heq
    rw [List.dlookup_cons_eq] at hx'
    cases Option.some.inj hx'
    exact hxy
  · rw [List.dlookup_cons_ne _ ⟨x, y⟩ heq] at hx'
    exact hT x' y' hx'

theorem callsLogged_cons_iff_of_consistent {X : Type} {Y : X → Type} [DecidableEq X]
    {G : ∀ x, Y x} {x : X} {y : Y x} {T l : Log Y} (hGx : G x = y) (hGT : OracleConsistent T G) :
    CallsLogged (⟨x, y⟩ :: T) l ↔ l.dlookup x = some y ∧ CallsLogged T l := by
  constructor
  · intro h
    refine ⟨h x y (List.dlookup_cons_eq _ _ _), fun x' y' hx' => ?_⟩
    by_cases heq : x' = x
    · subst heq
      have hy : y' = y := (hGT x' y' hx').symm.trans hGx
      exact hy ▸ h x' y (List.dlookup_cons_eq _ _ _)
    · exact h x' y' (by rw [List.dlookup_cons_ne _ ⟨x, y⟩ heq]; exact hx')
  · rintro ⟨hxy, hT⟩
    exact callsLogged_cons x y hxy hT

theorem callsLogged_append {X : Type} {Y : X → Type} [DecidableEq X] {T₁ T₂ l : Log Y}
    (h₁ : CallsLogged T₁ l) (h₂ : CallsLogged T₂ l) : CallsLogged (T₁ ++ T₂) l := by
  intro x y hx
  rw [List.dlookup_append] at hx
  cases h : T₁.dlookup x with
  | some y₁ =>
    rw [h, Option.some_or, Option.some.injEq] at hx
    exact h₁ x y (hx ▸ h)
  | none =>
    rw [h, Option.none_or] at hx
    exact h₂ x y hx

theorem callsLogged_append_left {X : Type} {Y : X → Type} [DecidableEq X] {T₁ T₂ l : Log Y}
    (h : CallsLogged (T₁ ++ T₂) l) : CallsLogged T₁ l :=
  callsLogged_trans (callsLogged_of_prefix (List.prefix_append T₁ T₂)) h

theorem callsLogged_append_right_of_consistent {X : Type} {Y : X → Type} [DecidableEq X]
    {G : ∀ x, Y x} {T₁ T₂ l : Log Y}
    (hG₁ : OracleConsistent T₁ G) (hG₂ : OracleConsistent T₂ G)
    (h : CallsLogged (T₁ ++ T₂) l) : CallsLogged T₂ l := by
  intro x y hx
  cases h₁ : T₁.dlookup x with
  | some y₁ =>
    have hy : y₁ = y := (hG₁ x y₁ h₁).symm.trans (hG₂ x y hx)
    exact hy ▸ h x y₁ (by rw [List.dlookup_append, h₁]; rfl)
  | none =>
    exact h x y (by rw [List.dlookup_append, h₁, Option.none_or]; exact hx)

theorem callsLogged_append_iff_of_consistent {X : Type} {Y : X → Type} [DecidableEq X]
    {G : ∀ x, Y x} {T₁ T₂ l : Log Y}
    (hG₁ : OracleConsistent T₁ G) (hG₂ : OracleConsistent T₂ G) :
    CallsLogged (T₁ ++ T₂) l ↔ CallsLogged T₁ l ∧ CallsLogged T₂ l :=
  ⟨fun h => ⟨callsLogged_append_left h, callsLogged_append_right_of_consistent hG₁ hG₂ h⟩,
   fun h => callsLogged_append h.1 h.2⟩

theorem callsLogged_mono_left {X : Type} {Y : X → Type} [DecidableEq X] {T₁ T₂ l : Log Y}
    (hpre : T₁ <+: T₂) (h : CallsLogged T₂ l) : CallsLogged T₁ l :=
  callsLogged_trans (callsLogged_of_prefix hpre) h

theorem callsLogged_mono_right {X : Type} {Y : X → Type} [DecidableEq X] {T l₁ l₂ : Log Y}
    (hpre : l₁ <+: l₂) (h : CallsLogged T l₁) : CallsLogged T l₂ :=
  callsLogged_trans h (callsLogged_of_prefix hpre)

theorem callsLogged_of_mem {X : Type} {Y : X → Type} [DecidableEq X] {T l : Log Y}
    (h : ∀ p ∈ T, l.dlookup p.1 = some p.2) : CallsLogged T l :=
  fun x y hx => h ⟨x, y⟩ (mem_of_dlookup_eq_some_aux hx)

theorem oracleConsistent_of_callsLogged {X : Type} {Y : X → Type} [DecidableEq X]
    {T l : Log Y} {G : ∀ x, Y x} (hT : CallsLogged T l) (hl : OracleConsistent l G) :
    OracleConsistent T G :=
  fun x y hx => hl x y (hT x y hx)

theorem callsLogged_oracleTraceToLog_of_mem {tr : OracleTrace} {l : Log ByteAns}
    (h : ∀ e ∈ tr, l.dlookup e.1 = some e.2) : CallsLogged (oracleTraceToLog tr) l :=
  fun x y hx => h (x, y) (mem_of_dlookup_oracleTraceToLog_eq_some hx)

theorem callsLogged_oracleTraceToLog_iff_of_consistent {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) (l : Log ByteAns) :
    CallsLogged (oracleTraceToLog tr) l ↔ ∀ e ∈ tr, l.dlookup e.1 = some e.2 := by
  constructor
  · intro h e he
    exact h e.1 e.2 ((dlookup_oracleTraceToLog_eq_some_iff_of_functional
      (traceFunctional_of_consistent hc) e.1 e.2).mpr he)
  · exact callsLogged_oracleTraceToLog_of_mem

theorem callsLogged_oracleTraceToLog_of_key_subset {G : ByteOracleFn} {tr₁ tr₂ : OracleTrace}
    (hc₁ : TraceConsistent G tr₁) (hc₂ : TraceConsistent G tr₂)
    (hsub : ∀ x : DomainSep.KeyedInput, (∃ d, (x, d) ∈ tr₁) → ∃ d, (x, d) ∈ tr₂) :
    CallsLogged (oracleTraceToLog tr₁) (oracleTraceToLog tr₂) := by
  intro x y hx
  obtain ⟨⟨d₁, hd₁⟩, rfl⟩ := (dlookup_oracleTraceToLog_eq_some_iff_of_consistent hc₁ x y).mp hx
  obtain ⟨d₂, hd₂⟩ := hsub x ⟨d₁, hd₁⟩
  exact dlookup_oracleTraceToLog_eq_some_of_mem hc₂ hd₂

/-- Two `G`-consistent traces covering the same set of queried inputs induce identical `dlookup`
functions, regardless of entry ordering or duplicates. -/
theorem dlookup_oracleTraceToLog_eq_of_same_keys {G : ByteOracleFn} {tr₁ tr₂ : OracleTrace}
    (hc₁ : TraceConsistent G tr₁) (hc₂ : TraceConsistent G tr₂)
    (hsame : ∀ x : DomainSep.KeyedInput, (∃ d, (x, d) ∈ tr₁) ↔ ∃ d, (x, d) ∈ tr₂)
    (x : DomainSep.KeyedInput) :
    (oracleTraceToLog tr₁).dlookup x = (oracleTraceToLog tr₂).dlookup x := by
  by_cases hx : ∃ d, (x, d) ∈ tr₁
  · obtain ⟨d₁, hd₁⟩ := hx
    obtain ⟨d₂, hd₂⟩ := (hsame x).mp ⟨d₁, hd₁⟩
    rw [dlookup_oracleTraceToLog_eq_some_of_mem hc₁ hd₁,
        dlookup_oracleTraceToLog_eq_some_of_mem hc₂ hd₂]
  · have h₁ : (oracleTraceToLog tr₁).dlookup x = none := by
      cases h : (oracleTraceToLog tr₁).dlookup x with
      | none => rfl
      | some y => exact absurd ⟨y, mem_of_dlookup_oracleTraceToLog_eq_some h⟩ hx
    have h₂ : (oracleTraceToLog tr₂).dlookup x = none := by
      cases h : (oracleTraceToLog tr₂).dlookup x with
      | none => rfl
      | some y => exact absurd ((hsame x).mpr ⟨y, mem_of_dlookup_oracleTraceToLog_eq_some h⟩) hx
    rw [h₁, h₂]

theorem dlookup_oracleTraceToLog_dedup {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) (x : DomainSep.KeyedInput) :
    (oracleTraceToLog tr.dedup).dlookup x = (oracleTraceToLog tr).dlookup x :=
  dlookup_oracleTraceToLog_eq_of_same_keys
    (traceConsistent_of_subset (fun _ h => List.mem_dedup.mp h) hc)
    hc (fun _ => by simp only [List.mem_dedup]) x

theorem dlookup_oracleTraceToLog_of_perm {G : ByteOracleFn} {tr₁ tr₂ : OracleTrace}
    (hc : TraceConsistent G tr₁) (hp : tr₁.Perm tr₂) (x : DomainSep.KeyedInput) :
    (oracleTraceToLog tr₁).dlookup x = (oracleTraceToLog tr₂).dlookup x :=
  dlookup_oracleTraceToLog_eq_of_same_keys hc
    (traceConsistent_of_subset (fun _ h => hp.mem_iff.mpr h) hc)
    (fun _ => by simp only [hp.mem_iff]) x

theorem callsLogged_oracleTraceToLog_dedup_left {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) (l : Log ByteAns) :
    CallsLogged (oracleTraceToLog tr.dedup) l ↔ CallsLogged (oracleTraceToLog tr) l := by
  simp only [CallsLogged, dlookup_oracleTraceToLog_dedup hc]

theorem callsLogged_oracleTraceToLog_dedup_right {G : ByteOracleFn} {tr : OracleTrace}
    (hc : TraceConsistent G tr) (T : Log ByteAns) :
    CallsLogged T (oracleTraceToLog tr.dedup) ↔ CallsLogged T (oracleTraceToLog tr) := by
  simp only [CallsLogged, dlookup_oracleTraceToLog_dedup hc]

theorem callsLogged_oracleTraceToLog_perm_left {G : ByteOracleFn} {tr₁ tr₂ : OracleTrace}
    (hc : TraceConsistent G tr₁) (hp : tr₁.Perm tr₂) (l : Log ByteAns) :
    CallsLogged (oracleTraceToLog tr₁) l ↔ CallsLogged (oracleTraceToLog tr₂) l := by
  simp only [CallsLogged, dlookup_oracleTraceToLog_of_perm hc hp]

theorem callsLogged_oracleTraceToLog_perm_right {G : ByteOracleFn} {tr₁ tr₂ : OracleTrace}
    (hc : TraceConsistent G tr₁) (hp : tr₁.Perm tr₂) (T : Log ByteAns) :
    CallsLogged T (oracleTraceToLog tr₁) ↔ CallsLogged T (oracleTraceToLog tr₂) := by
  simp only [CallsLogged, dlookup_oracleTraceToLog_of_perm hc hp]

/-! ## Section 3: Trace Membership, `TracksV6Queries`, and `FixedCheckM` Log-Completeness -/

@[simp] theorem mem_logPure_snd {α : Type} (a : α) (e : DomainSep.KeyedInput × Digest) :
    e ∈ (logPure a).2 ↔ False := by
  simp [logPure]

@[simp] theorem mem_logBind_snd {α β : Type} (ma : α × OracleTrace) (f : α → β × OracleTrace)
    (e : DomainSep.KeyedInput × Digest) :
    e ∈ (logBind ma f).2 ↔ e ∈ ma.2 ∨ e ∈ (f ma.1).2 :=
  List.mem_append

@[simp] theorem mem_logMap_snd {α β : Type} (g : α → β) (ma : α × OracleTrace)
    (e : DomainSep.KeyedInput × Digest) :
    e ∈ (logMap g ma).2 ↔ e ∈ ma.2 :=
  Iff.rfl

theorem mem_logBind_left {α β : Type} {ma : α × OracleTrace} {f : α → β × OracleTrace}
    {e : DomainSep.KeyedInput × Digest} (h : e ∈ ma.2) : e ∈ (logBind ma f).2 :=
  (mem_logBind_snd ma f e).mpr (Or.inl h)

theorem mem_logBind_right {α β : Type} {ma : α × OracleTrace} {f : α → β × OracleTrace}
    {e : DomainSep.KeyedInput × Digest} (h : e ∈ (f ma.1).2) : e ∈ (logBind ma f).2 :=
  (mem_logBind_snd ma f e).mpr (Or.inr h)

theorem allV6BatchQueries_nil : AllV6BatchQueries [] :=
  fun _ h => by cases h

theorem allV6BatchQueries_append {tr₁ tr₂ : OracleTrace}
    (h₁ : AllV6BatchQueries tr₁) (h₂ : AllV6BatchQueries tr₂) :
    AllV6BatchQueries (tr₁ ++ tr₂) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h₁ e h
  · exact h₂ e h

theorem allV6BatchQueries_logPure {α : Type} (a : α) : AllV6BatchQueries (logPure a).2 :=
  allV6BatchQueries_nil

theorem allV6BatchQueries_logBind {α β : Type} {ma : α × OracleTrace} {f : α → β × OracleTrace}
    (h₁ : AllV6BatchQueries ma.2) (h₂ : AllV6BatchQueries (f ma.1).2) :
    AllV6BatchQueries (logBind ma f).2 :=
  allV6BatchQueries_append h₁ h₂

theorem allV6BatchQueries_logMap {α β : Type} (g : α → β) {ma : α × OracleTrace}
    (h : AllV6BatchQueries ma.2) : AllV6BatchQueries (logMap g ma).2 :=
  h

/-- Strengthens `CompressWrapPureG.TracksQueries` with `AllV6BatchQueries` on every trace. -/
structure TracksV6Queries {α : Type} (f : ByteOracleFn → α)
    (run : ByteOracleFn → α × OracleTrace) : Prop where
  tracks : TracksQueries f run
  allV6 : ∀ G, AllV6BatchQueries (run G).2

theorem TracksV6Queries.val_eq {α : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (h : TracksV6Queries f run) (G : ByteOracleFn) :
    (run G).1 = f G :=
  h.tracks.val_eq G

theorem TracksV6Queries.consistent {α : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (h : TracksV6Queries f run) (G : ByteOracleFn) :
    TraceConsistent G (run G).2 :=
  h.tracks.consistent G

theorem TracksV6Queries.oracleConsistent {α : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (h : TracksV6Queries f run) (G : ByteOracleFn) :
    OracleConsistent (oracleTraceToLog (run G).2) G :=
  oracleConsistent_of_traceConsistent (h.tracks.consistent G)

theorem TracksV6Queries.pure {α : Type} (a : α) :
    TracksV6Queries (fun _ => a) (fun _ => logPure a) where
  tracks := TracksQueries.pure a
  allV6 _ := allV6BatchQueries_nil

theorem TracksV6Queries.bind {α β : Type}
    {f : ByteOracleFn → α} {runF : ByteOracleFn → α × OracleTrace}
    {g : α → ByteOracleFn → β} {runG : α → ByteOracleFn → β × OracleTrace}
    (hf : TracksV6Queries f runF) (hg : ∀ a, TracksV6Queries (g a) (runG a)) :
    TracksV6Queries (fun G => g (f G) G) (fun G => logBind (runF G) (fun a => runG a G)) where
  tracks := TracksQueries.bind hf.tracks (fun a => (hg a).tracks)
  allV6 G := allV6BatchQueries_logBind (hf.allV6 G) ((hg _).allV6 G)

theorem TracksV6Queries.map {α β : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (g : α → β) (h : TracksV6Queries f run) :
    TracksV6Queries (fun G => g (f G)) (fun G => logMap g (run G)) where
  tracks := TracksQueries.map g h.tracks
  allV6 G := h.allV6 G

theorem TracksV6Queries.congr {α : Type} {f f' : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (h : TracksV6Queries f run)
    (heq : ∀ G, f G = f' G) :
    TracksV6Queries f' run where
  tracks := TracksQueries.congr h.tracks heq
  allV6 := h.allV6

theorem TracksV6Queries.ite {α : Type} (c : Prop) [Decidable c]
    {ft ff : ByteOracleFn → α} {rt rf : ByteOracleFn → α × OracleTrace}
    (ht : c → TracksV6Queries ft rt) (hf : ¬ c → TracksV6Queries ff rf) :
    TracksV6Queries (fun G => if c then ft G else ff G)
      (fun G => if c then rt G else rf G) := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

private def TracksV6R {α : Type} (run : ByteOracleFn → α × OracleTrace)
    (f : ByteOracleFn → α) : Prop :=
  TracksV6Queries f run

private theorem ofRev {α : Type} {run : ByteOracleFn → α × OracleTrace}
    {f f' : ByteOracleFn → α} (h : TracksV6R run f) (heq : ∀ G, f G = f' G) :
    TracksV6Queries f' run :=
  h.congr heq

private theorem rLift {α : Type} {f : ByteOracleFn → α} {run : ByteOracleFn → α × OracleTrace}
    (h : TracksV6Queries f run) : TracksV6R run f :=
  h

private theorem rPure {α : Type} (a : α) : TracksV6R (fun _ => logPure a) (fun _ => a) :=
  TracksV6Queries.pure a

private theorem rBind {α β : Type} {f : ByteOracleFn → α}
    {runF : ByteOracleFn → α × OracleTrace} {runG : α → ByteOracleFn → β × OracleTrace}
    {g : α → ByteOracleFn → β}
    (hf : TracksV6Queries f runF) (hg : ∀ a, TracksV6R (runG a) (g a)) :
    TracksV6R (fun G => logBind (runF G) (fun a => runG a G)) (fun G => g (f G) G) :=
  hf.bind hg

private theorem rBindR {α β : Type} {runF : ByteOracleFn → α × OracleTrace}
    {f : ByteOracleFn → α} {runG : α → ByteOracleFn → β × OracleTrace}
    {g : α → ByteOracleFn → β}
    (hf : TracksV6R runF f) (hg : ∀ a, TracksV6R (runG a) (g a)) :
    TracksV6R (fun G => logBind (runF G) (fun a => runG a G)) (fun G => g (f G) G) :=
  hf.bind hg

private theorem rMap {α β : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (g : α → β) (hf : TracksV6Queries f run) :
    TracksV6R (fun G => logMap g (run G)) (fun G => g (f G)) :=
  hf.map g

private theorem rIteBool {α : Type} {c : Bool} {rt rf : ByteOracleFn → α × OracleTrace}
    {ft ff : ByteOracleFn → α}
    (ht : c = true → TracksV6R rt ft) (hf : c = false → TracksV6R rf ff) :
    TracksV6R (fun G => if c = true then rt G else rf G)
      (fun G => if c = true then ft G else ff G) := by
  cases c
  · exact hf rfl
  · exact ht rfl

private theorem rIteBoolPure {α : Type} {c : Bool} {a : α}
    {rf : ByteOracleFn → α × OracleTrace} {ff : ByteOracleFn → α}
    (hf : TracksV6R rf ff) :
    TracksV6R (fun G => if c = true then logPure a else rf G)
      (fun G => if c = true then a else ff G) :=
  rIteBool (fun _ => rPure a) (fun _ => hf)

private theorem rItePure {α : Type} {c : Prop} [Decidable c] {a : α}
    {rf : ByteOracleFn → α × OracleTrace} {ff : ByteOracleFn → α}
    (hf : TracksV6R rf ff) :
    TracksV6R (fun G => if c then logPure a else rf G)
      (fun G => if c then a else ff G) :=
  TracksV6Queries.ite c (fun _ => TracksV6Queries.pure a) (fun _ => hf)

theorem TracksQueries.ite {α : Type} (c : Prop) [Decidable c]
    {ft ff : ByteOracleFn → α} {rt rf : ByteOracleFn → α × OracleTrace}
    (ht : c → TracksQueries ft rt) (hf : ¬ c → TracksQueries ff rf) :
    TracksQueries (fun G => if c then ft G else ff G)
      (fun G => if c then rt G else rf G) := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

/-- Any `G`-consistent trace covering `runQueries G c` records the full `runTrace G c` under
`CallsLogged`. -/
theorem callsLogged_runTrace_of_trace_covers {α : Type} {G : ByteOracleFn}
    {c : OracleComp ByteAns α} {tr : OracleTrace} (hc : TraceConsistent G tr)
    (hcov : ∀ x ∈ runQueries G c, ∃ d : Digest, (x, d) ∈ tr) :
    CallsLogged (runTrace G c) (oracleTraceToLog tr) := by
  refine (callsLogged_runTrace_iff G c (oracleTraceToLog tr)).mpr fun x hx => ?_
  obtain ⟨d, hd⟩ := hcov x hx
  exact dlookup_oracleTraceToLog_eq_some_of_mem hc hd

/-- Any `G`-consistent trace covering `pinnedBatchCheckWeakQueries` logs
`pinnedBatchCheckWeakCalls`. -/
theorem callsLogged_pinnedBatchCheckWeakCalls_of_trace_covers
    {P : Cryptix.CertiFRI.Stark.Profile} {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {G : ByteOracleFn}
    {pb : Cryptix.CertiFRI.P3.Wire.PinnedBatch} {tr : OracleTrace}
    (hc : TraceConsistent G tr)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P key sys G pb, ∃ d : Digest, (x, d) ∈ tr) :
    CallsLogged (pinnedBatchCheckWeakCalls P key sys G pb) (oracleTraceToLog tr) :=
  callsLogged_runTrace_of_trace_covers hc hcov

/-- Direct `TracksQueries` corollary: whenever a tracked logging run covers
`pinnedBatchCheckWeakQueries`, `pinnedBatchCheckWeakCalls` is logged in its `oracleTraceToLog`. -/
theorem TracksQueries.callsLogged_pinnedBatchCheckWeakCalls {α : Type}
    {f : ByteOracleFn → α} {run : ByteOracleFn → α × OracleTrace} (ht : TracksQueries f run)
    {P : Cryptix.CertiFRI.Stark.Profile} {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {G : ByteOracleFn}
    {pb : Cryptix.CertiFRI.P3.Wire.PinnedBatch}
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P key sys G pb, ∃ d : Digest, (x, d) ∈ (run G).2) :
    CallsLogged (pinnedBatchCheckWeakCalls P key sys G pb) (oracleTraceToLog (run G).2) :=
  callsLogged_pinnedBatchCheckWeakCalls_of_trace_covers (ht.consistent G) hcov

/-- `pinnedBatchCheckWeakM` completes without fresh queries from `l` given a `G`-consistent trace
`tr` logged in `l` covering `pinnedBatchCheckWeakQueries` and acceptance by
`P.pinnedBatchCheckWeakOf`. -/
theorem pinnedBatchCheckWeakM_complete_of_trace
    {P : Cryptix.CertiFRI.Stark.Profile} {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {G : ByteOracleFn}
    {tr : OracleTrace} {l : Log ByteAns} {pb : Cryptix.CertiFRI.P3.Wire.PinnedBatch}
    (hc : TraceConsistent G tr) (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P key sys G pb, ∃ d : Digest, (x, d) ∈ tr)
    (hacc : P.pinnedBatchCheckWeakOf key sys G pb = true) :
    Outcome (pinnedBatchCheckWeakM P key sys pb) l true l :=
  pinnedBatchCheckWeakM_complete_of_callsLogged hlogged
    (callsLogged_pinnedBatchCheckWeakCalls_of_trace_covers hc hcov) hacc

/-- `fixedCheckWeakM` completes without fresh queries from `l` given a `G`-consistent trace `tr`
logged in `l` covering `pinnedBatchCheckWeakQueries`, using `fixedCheckWeakM_complete_of_logged`. -/
theorem fixedCheckWeakM_complete_of_trace
    {P : Cryptix.CertiFRI.Stark.Profile} {k₀ : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Goldilocks}
    (hdec : ∀ e, Cryptix.CertiFRI.P3.Wire.decodeKey (Cryptix.CertiFRI.P3.Wire.encodeKey
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ e)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ e))
    (hsys : ∀ e, (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ e).toPinnedSystem =
      some (sys.withFixedCommit e))
    {G : ByteOracleFn} {l₀ l : Log ByteAns} {tr : OracleTrace} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    {a : Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch}
    (hsetup : Outcome (Cryptix.CertiFRI.Exec.Stark.merkleRootComp
      (Cryptix.CertiFRI.P3.ByteOracle.byteIface .v6Batch)
      (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T)) l₀ d l₀)
    (hpre : l₀ <+: l) (hd : a.1 = d)
    (hpb : a.2 = Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf proofBytes)
    (hG : OracleConsistent l G) (hc : TraceConsistent G tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P
        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d) (sys.withFixedCommit d) G a.2,
      ∃ y : Digest, (x, y) ∈ tr)
    (hacc : P.verifyBytesPinnedWeakOf G
      (Cryptix.CertiFRI.P3.Wire.encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d))
      claimsBytes messagesBytes proofBytes = true) :
    Outcome (fixedCheckWeakM P k₀ sys T a) l true l :=
  fixedCheckWeakM_complete_of_logged hdec hsys hsetup hpre hd hpb hG hlogged
    (fun x hx => by
      obtain ⟨y, hy⟩ := hcov x hx
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hy⟩)
    hacc

/-! ## Section 4: Primitive `TracksV6Queries` and `FixedCheckM` Log-Coverage Lemmas -/

theorem v6TranscriptBatchHashGWithLog_tracksV6 (bytes : ByteList) :
    TracksV6Queries (fun G => v6TranscriptBatchHashG G bytes)
      (fun G => v6TranscriptBatchHashGWithLog G bytes) :=
  ⟨v6TranscriptBatchHashGWithLog_tracks bytes, fun G => v6TranscriptBatchHashGWithLog_allV6Batch G bytes⟩

theorem v6MerkleLeafHashCheckedGWithLog_tracksV6 (rows : U64ListList) :
    TracksV6Queries (fun G => v6MerkleLeafHashCheckedG G rows)
      (fun G => v6MerkleLeafHashCheckedGWithLog G rows) :=
  ⟨v6MerkleLeafHashCheckedGWithLog_tracks rows, fun G => v6MerkleLeafHashCheckedGWithLog_allV6Batch G rows⟩

theorem v6MerkleCompressGWithLog_tracksV6 (a b : DigestBytes) :
    TracksV6Queries (fun G => v6MerkleCompressG G a b)
      (fun G => v6MerkleCompressGWithLog G a b) :=
  ⟨v6MerkleCompressGWithLog_tracks a b, fun G => v6MerkleCompressGWithLog_allV6Batch G a b⟩

/-- Exact trace of `v6TranscriptBatchHashGWithLog` when `validBlake3Input bytes = true`. -/
theorem v6TranscriptBatchHashGWithLog_snd_of_valid (G : ByteOracleFn) {bytes : ByteList}
    (hv : validBlake3Input bytes = true) :
    (v6TranscriptBatchHashGWithLog G bytes).2 =
      [(DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes),
        G (DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes)))] := by
  simp only [v6TranscriptBatchHashGWithLog, hv, ↓reduceIte]

theorem v6TranscriptBatchHashGWithLog_snd_of_invalid (G : ByteOracleFn) {bytes : ByteList}
    (hv : validBlake3Input bytes = false) :
    (v6TranscriptBatchHashGWithLog G bytes).2 = [] := by
  simp only [v6TranscriptBatchHashGWithLog, hv, Bool.false_eq_true, ↓reduceIte]

/-- `v6TranscriptBatchHashGWithLog` logs the exact `HashCall.transcript` query of
`FixedCheckM.sampleBytesM` on valid bytes within BLAKE3's chunk-counter range. -/
theorem v6TranscriptBatchHashGWithLog_mem_transcript (G : ByteOracleFn) {bytes : ByteList}
    (hv : ValidBytes bytes) (hlen : byteListLen bytes ≤ 1024 * 2 ^ 64) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.transcript (byteListToByteArray bytes)).input .v6Batch
    (q, G q) ∈ (v6TranscriptBatchHashGWithLog G bytes).2 := by
  have hok : validBlake3Input bytes = true := (validBlake3Input_eq_true_iff bytes).mpr ⟨hv, hlen⟩
  simp only [v6TranscriptBatchHashGWithLog_snd_of_valid G hok, List.mem_singleton]
  rfl

theorem v6TranscriptBatchHashGWithLog_dlookup_transcript (G : ByteOracleFn) {bytes : ByteList}
    (hv : ValidBytes bytes) (hlen : byteListLen bytes ≤ 1024 * 2 ^ 64) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.transcript (byteListToByteArray bytes)).input .v6Batch
    (oracleTraceToLog (v6TranscriptBatchHashGWithLog G bytes).2).dlookup q = some (G q) :=
  dlookup_oracleTraceToLog_eq_some_of_mem
    ((v6TranscriptBatchHashGWithLog_tracks bytes).consistent G)
    (v6TranscriptBatchHashGWithLog_mem_transcript G hv hlen)

/-- Exact trace of `v6MerkleLeafHashCheckedGWithLog` when `validBlake3Input` holds on the
flattened row bytes. -/
theorem v6MerkleLeafHashCheckedGWithLog_snd_of_valid (G : ByteOracleFn) {rows : U64ListList}
    (hv : validBlake3Input (flattenRowsChecked rows).bytes = true) :
    (v6MerkleLeafHashCheckedGWithLog G rows).2 =
      [(DomainSep.v6Batch.leafInput (byteListToByteArray (flattenRowsChecked rows).bytes),
        G (DomainSep.v6Batch.leafInput (byteListToByteArray (flattenRowsChecked rows).bytes)))] := by
  simp only [v6MerkleLeafHashCheckedGWithLog, hv, ↓reduceIte]

theorem v6MerkleLeafHashCheckedGWithLog_snd_of_invalid (G : ByteOracleFn) {rows : U64ListList}
    (hv : validBlake3Input (flattenRowsChecked rows).bytes = false) :
    (v6MerkleLeafHashCheckedGWithLog G rows).2 = [] := by
  simp only [v6MerkleLeafHashCheckedGWithLog, hv, Bool.false_eq_true, ↓reduceIte]

/-- `v6MerkleLeafHashCheckedGWithLog` logs the exact base-row `leafInput` query
`(HashCall.leaf xs.toArray).input .v6Batch` (matching `merkleQuery .v6Batch id`). -/
theorem v6MerkleLeafHashCheckedGWithLog_mem_base (G : ByteOracleFn) {rows : U64ListList}
    {xs : List Goldilocks} (hrel : LRel WRel (flatWords rows) xs)
    (hlen : 8 * xs.length ≤ 1024 * 2 ^ 64) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.leaf xs.toArray).input .v6Batch
    (q, G q) ∈ (v6MerkleLeafHashCheckedGWithLog G rows).2 := by
  have hvalid := validU64ListListBytes_of (LRel.forall_left (fun _ _ h => h.1) hrel)
  have hvFlat := (flattenRowsChecked_sound rows hvalid).1
  have hbytes : byteListToUInt8List (flattenRowsChecked rows).bytes =
      (Cryptix.CertiFRI.P3.Hashers.rowBytes xs.toArray).data.toList := by
    rw [byteListToUInt8List_flattenRowsChecked, flatMap_wordU8s hrel,
      Cryptix.CertiFRI.P3.Encoding.rowBytes_toList]
  have hblen : byteListLen (flattenRowsChecked rows).bytes ≤ 1024 * 2 ^ 64 := by
    rw [← length_byteListToUInt8List, hbytes, Cryptix.CertiFRI.P3.Encoding.rowBytes_toList,
      List.length_flatMap]
    simp only [Cryptix.CertiFRI.P3.Encoding.elemBytes_length, List.map_const', List.sum_replicate,
      smul_eq_mul]
    omega
  have hok : validBlake3Input (flattenRowsChecked rows).bytes = true :=
    (validBlake3Input_eq_true_iff _).mpr ⟨hvFlat, hblen⟩
  have hba : byteListToByteArray (flattenRowsChecked rows).bytes =
      Cryptix.CertiFRI.P3.Hashers.rowBytes xs.toArray :=
    Cryptix.CertiFRI.P3.Encoding.bytes_eq_of_toList (by simpa [byteListToByteArray] using hbytes)
  rw [v6MerkleLeafHashCheckedGWithLog_snd_of_valid G hok, hba]
  exact List.mem_singleton_self _

/-- Universe-polymorphic `merkleQuery` wrapper for `v6MerkleLeafHashCheckedGWithLog_mem_base`. -/
theorem v6MerkleLeafHashCheckedGWithLog_mem_merkleBase.{u, v} (G : ByteOracleFn)
    {rows : U64ListList} {xs : List Goldilocks} (hrel : LRel WRel (flatWords rows) xs)
    (hlen : 8 * xs.length ≤ 1024 * 2 ^ 64) :
    let q := merkleQuery.{u, v} .v6Batch id (.other (.rows xs.toArray))
    (q, G q) ∈ (v6MerkleLeafHashCheckedGWithLog G rows).2 :=
  v6MerkleLeafHashCheckedGWithLog_mem_base G hrel hlen

/-- `v6MerkleLeafHashCheckedGWithLog` logs the exact extension-row `leafInput` query
`(HashCall.leaf (flatten3 xs.toArray)).input .v6Batch` (matching
`merkleQuery .v6Batch flatten3`). -/
theorem v6MerkleLeafHashCheckedGWithLog_mem_ext3 (G : ByteOracleFn) {rows : U64ListList}
    {xs : List GoldilocksExt3} (hrel : LRel WRel (flatWords rows) (coords3 xs))
    (hlen : 24 * xs.length ≤ 1024 * 2 ^ 64) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.leaf (Cryptix.CertiFRI.P3.Encoding.flatten3 xs.toArray)).input
      .v6Batch
    (q, G q) ∈ (v6MerkleLeafHashCheckedGWithLog G rows).2 := by
  have hclen : (coords3 xs).length = 3 * xs.length := by
    simp only [coords3, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    omega
  have hbase := v6MerkleLeafHashCheckedGWithLog_mem_base G hrel (by omega)
  have hq : (Cryptix.CertiFRI.P3.Encoding.HashCall.leaf (coords3 xs).toArray).input .v6Batch =
      (Cryptix.CertiFRI.P3.Encoding.HashCall.leaf (Cryptix.CertiFRI.P3.Encoding.flatten3 xs.toArray)).input
        .v6Batch := by
    simp only [Cryptix.CertiFRI.P3.Encoding.HashCall.input]
    congr 2
    apply Array.toList_inj.mp
    rw [Cryptix.CertiFRI.P3.Encoding.flatten3_toList]
    rfl
  rwa [hq] at hbase

/-- Universe-polymorphic `merkleQuery` wrapper for `v6MerkleLeafHashCheckedGWithLog_mem_ext3`. -/
theorem v6MerkleLeafHashCheckedGWithLog_mem_merkleExt3.{u, v} (G : ByteOracleFn)
    {rows : U64ListList} {xs : List GoldilocksExt3}
    (hrel : LRel WRel (flatWords rows) (coords3 xs)) (hlen : 24 * xs.length ≤ 1024 * 2 ^ 64) :
    let q := merkleQuery.{u, v} .v6Batch Cryptix.CertiFRI.P3.Encoding.flatten3 (.other (.rows xs.toArray))
    (q, G q) ∈ (v6MerkleLeafHashCheckedGWithLog G rows).2 :=
  v6MerkleLeafHashCheckedGWithLog_mem_ext3 G hrel hlen

theorem v6MerkleLeafHashCheckedGWithLog_dlookup_base (G : ByteOracleFn) {rows : U64ListList}
    {xs : List Goldilocks} (hrel : LRel WRel (flatWords rows) xs)
    (hlen : 8 * xs.length ≤ 1024 * 2 ^ 64) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.leaf xs.toArray).input .v6Batch
    (oracleTraceToLog (v6MerkleLeafHashCheckedGWithLog G rows).2).dlookup q = some (G q) :=
  dlookup_oracleTraceToLog_eq_some_of_mem
    ((v6MerkleLeafHashCheckedGWithLog_tracks rows).consistent G)
    (v6MerkleLeafHashCheckedGWithLog_mem_base G hrel hlen)

theorem v6MerkleLeafHashCheckedGWithLog_dlookup_ext3 (G : ByteOracleFn) {rows : U64ListList}
    {xs : List GoldilocksExt3} (hrel : LRel WRel (flatWords rows) (coords3 xs))
    (hlen : 24 * xs.length ≤ 1024 * 2 ^ 64) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.leaf (Cryptix.CertiFRI.P3.Encoding.flatten3 xs.toArray)).input
      .v6Batch
    (oracleTraceToLog (v6MerkleLeafHashCheckedGWithLog G rows).2).dlookup q = some (G q) :=
  dlookup_oracleTraceToLog_eq_some_of_mem
    ((v6MerkleLeafHashCheckedGWithLog_tracks rows).consistent G)
    (v6MerkleLeafHashCheckedGWithLog_mem_ext3 G hrel hlen)

/-- `v6MerkleCompressGWithLog` unconditionally logs the exact `nodeInput` query
`(HashCall.node (digestBytesToP3 a) (digestBytesToP3 b)).input .v6Batch`. -/
theorem v6MerkleCompressGWithLog_mem_node (G : ByteOracleFn) (a b : DigestBytes) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.node (digestBytesToP3 a) (digestBytesToP3 b)).input
      .v6Batch
    (q, G q) ∈ (v6MerkleCompressGWithLog G a b).2 :=
  List.mem_singleton_self _

/-- Universe-polymorphic `merkleQuery` wrapper for `v6MerkleCompressGWithLog_mem_node`. -/
theorem v6MerkleCompressGWithLog_mem_merkleNode.{u, v} {T : Type}
    (enc : Array T → Array Goldilocks) (G : ByteOracleFn) (a b : DigestBytes) :
    let q := merkleQuery.{u, v} .v6Batch enc (.other (.node (digestBytesToP3 a) (digestBytesToP3 b)))
    (q, G q) ∈ (v6MerkleCompressGWithLog G a b).2 :=
  List.mem_singleton_self _

theorem v6MerkleCompressGWithLog_mem_digestBytesOf (G : ByteOracleFn) (a b : Digest) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.node a b).input .v6Batch
    (q, G q) ∈ (v6MerkleCompressGWithLog G (digestBytesOf a) (digestBytesOf b)).2 := by
  have h := v6MerkleCompressGWithLog_mem_node G (digestBytesOf a) (digestBytesOf b)
  rwa [digestBytesToP3_digestBytesOf, digestBytesToP3_digestBytesOf] at h

theorem v6MerkleCompressGWithLog_dlookup_node (G : ByteOracleFn) (a b : Digest) :
    let q := (Cryptix.CertiFRI.P3.Encoding.HashCall.node a b).input .v6Batch
    (oracleTraceToLog (v6MerkleCompressGWithLog G (digestBytesOf a) (digestBytesOf b)).2).dlookup q
      = some (G q) := by
  dsimp only
  simp only [v6MerkleCompressGWithLog, digestBytesToP3_digestBytesOf, oracleTraceToLog_cons,
    oracleTraceToLog_nil]
  exact List.dlookup_cons_eq _ _ _

/-! ## Section 5: Query-Logging Transcript Mirror -/

/-- Query-logging variant of `CompressWrapPureG.chSample8G`. -/
def chSample8GWithLog (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    SampleU64Out × OracleTrace :=
  match st.output with
  | .nil =>
    logMap (fun h =>
      let fwd := digest32Onto h .nil
      let rev := byteListRevOnto fwd .nil
      let popped := pop8Bytes rev
      { word := popped.word, state := { input := fwd, output := popped.state.output } })
      (v6TranscriptBatchHashGWithLog G st.input)
  | .cons _ _ =>
    let popped := pop8Bytes st.output
    logPure { word := popped.word, state := { input := st.input, output := popped.state.output } }

/-- Query-logging variant of `CompressWrapPureG.chSampleGlFuelG`. -/
def chSampleGlFuelGWithLog (G : ByteOracleFn) (fuel : Nat) (st : CompressWrapPure.ChallengerState) :
    SampleGlOut × OracleTrace :=
  match fuel with
  | 0 => logPure { ok := 0, raw := u64Zero, val := 0, state := st }
  | fuel' + 1 =>
    logBind (chSample8GWithLog G st) fun s =>
      if glLtPBytes s.word == 1 then
        logPure { ok := 1, raw := s.word, val := glValBytes s.word, state := s.state }
      else
        chSampleGlFuelGWithLog G fuel' s.state
termination_by structural fuel

/-- Query-logging variant of `CompressWrapPureG.chSampleGlG`. -/
def chSampleGlGWithLog (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    SampleGlOut × OracleTrace :=
  chSampleGlFuelGWithLog G 64 st

/-- Query-logging variant of `CompressWrapPureG.chSampleExtG`. -/
def chSampleExtGWithLog (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    SampleExtOut × OracleTrace :=
  let bad : SampleExtOut :=
    { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
  logBind (chSampleGlGWithLog G st) fun s0 =>
    if s0.ok == 0 then logPure bad
    else
      logBind (chSampleGlGWithLog G s0.state) fun s1 =>
        if s1.ok == 0 then logPure bad
        else
          logMap (fun s2 =>
            if s2.ok == 0 then bad
            else
              { ok := 1
                r0 := s0.raw, r1 := s1.raw, r2 := s2.raw
                val := { c0 := s0.val, c1 := s1.val, c2 := s2.val }
                state := s2.state })
            (chSampleGlGWithLog G s1.state)

/-- Query-logging variant of `CompressWrapPureG.chSampleBitsG`. -/
def chSampleBitsGWithLog (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) (n : Nat) :
    SampleBitsOut × OracleTrace :=
  logMap (fun s =>
    let bits :=
      byteBitsOnto s.word.b0
        (byteBitsOnto s.word.b1
          (byteBitsOnto s.word.b2
            (byteBitsOnto s.word.b3 .nil)))
    { bits := takeBits bits n, state := s.state })
    (chSample8GWithLog G st)

/-- Query-logging variant of `CompressWrapPureG.batchFiatShamirG`. -/
def batchFiatShamirGWithLog (G : ByteOracleFn) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) :
    BatchFsOut × OracleTrace :=
  let bad : BatchFsOut := { ok := 0, lch := extZero, fch := extZero, input := .nil }
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  logBind (chSampleExtGWithLog G { input := inp5, output := .nil }) fun sl =>
    if sl.ok == 0 then logPure bad
    else
      let inp6 := byteListAppend sl.state.input
        (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
      logMap (fun sf =>
        if sf.ok == 0 then bad
        else
          let inp7 := byteListAppend sf.state.input
            (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
          { ok := 1, lch := sl.val, fch := sf.val, input := inp7 })
        (chSampleExtGWithLog G { input := inp6, output := .nil })

/-- Query-logging variant of `CompressWrapPureG.shardFiatShamirG`. -/
def shardFiatShamirGWithLog (G : ByteOracleFn) (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) : ShardFsOut × OracleTrace :=
  let bad : ShardFsOut := { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
  let inp1 := snocU64 input (u64BytesOfU32 shard)
  let inp2 := snocCap inp1 s2
  let inp3 := byteListAppend inp2 (accsOnto accs .nil)
  logBind (chSampleExtGWithLog G { input := inp3, output := .nil }) fun sa =>
    if sa.ok == 0 then logPure bad
    else
      let inp4 := snocCap sa.state.input q
      logMap (fun sz =>
        if sz.ok == 0 then bad
        else { ok := 1, alpha := sa.val, zeta := sz.val, postZetaInput := sz.state.input })
        (chSampleExtGWithLog G { input := inp4, output := .nil })

/-- Query-logging variant of `CompressWrapPureG.pinnedFiatShamirG`. -/
def pinnedFiatShamirGWithLog (G : ByteOracleFn) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    BatchChOut × OracleTrace :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  logBind (chSampleExtGWithLog G { input := inp5, output := .nil }) fun sz =>
    if sz.ok == 0 then logPure bad
    else
      let pins := roundOnto pinned .nil
      let st : CompressWrapPure.ChallengerState := match pins with
        | .nil => sz.state
        | .cons _ _ => { input := byteListAppend sz.state.input pins, output := .nil }
      logBind (chSampleExtGWithLog G st) fun sl =>
        if sl.ok == 0 then logPure bad
        else
          let inp6 := byteListAppend sl.state.input
            (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
          logMap (fun sf =>
            if sf.ok == 0 then bad
            else
              let inp7 := byteListAppend sf.state.input
                (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
              { ok := 1, z0 := sz.val, lch := sl.val, fch := sf.val, input := inp7 })
            (chSampleExtGWithLog G { input := inp6, output := .nil })

theorem chSample8GWithLog_tracksV6 (st : CompressWrapPure.ChallengerState) :
    TracksV6Queries (fun G => chSample8G G st) (fun G => chSample8GWithLog G st) := by
  unfold chSample8G chSample8GWithLog
  cases st.output with
  | nil => exact ofRev (by dsimp only; exact rMap _ (v6TranscriptBatchHashGWithLog_tracksV6 st.input)) fun _ => rfl
  | cons _ _ => exact TracksV6Queries.pure _

theorem chSample8GWithLog_tracks (st : CompressWrapPure.ChallengerState) :
    TracksQueries (fun G => chSample8G G st) (fun G => chSample8GWithLog G st) :=
  (chSample8GWithLog_tracksV6 st).tracks

theorem chSample8GWithLog_allV6Batch (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    AllV6BatchQueries (chSample8GWithLog G st).2 :=
  (chSample8GWithLog_tracksV6 st).allV6 G

private theorem runQueries_sampleBytesM_of_le (sep : DomainSep) (G : ByteOracleFn) :
    ∀ (count : Nat) (shift acc : UInt64) (s : Cryptix.CertiFRI.P3.ChallengerState),
      count ≤ s.output.length → runQueries G (sampleBytesM sep count shift acc s) = []
  | 0, _, _, _, _ => rfl
  | count + 1, shift, acc, s, hle => by
    unfold sampleBytesM
    cases ho : s.output with
    | nil => simp [ho] at hle
    | cons b rest =>
      simp only [ho, List.length_cons] at hle
      exact runQueries_sampleBytesM_of_le sep G count (shift + 8) _ _ (by dsimp only; omega)

/-- Under `ChallengerRel st s`, `chSample8GWithLog G st` records the exact query list of
`FixedCheckM.sampleWordM .v6Batch s` against `G` (empty if `st.output` is nonempty, or the single
`transcriptInput s.input` query otherwise). -/
theorem runQueries_sampleWordM_eq_chSample8GWithLog (G : ByteOracleFn)
    {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel st s) :
    runQueries G (sampleWordM .v6Batch s) = (chSample8GWithLog G st).2.map Prod.fst := by
  rcases hrel with ⟨hvI, -, hbdI, hmod8, hinpEq, houtEq, -⟩
  cases hstOut : st.output with
  | nil =>
    have hsOut : s.output = [] := by rw [houtEq, hstOut]; rfl
    have hok : validBlake3Input st.input = true := (validBlake3Input_eq_true_iff _).mpr ⟨hvI, hbdI⟩
    unfold sampleWordM sampleBytesM chSample8GWithLog
    rw [hsOut, hstOut]
    simp only [Ix.Cert.Aggr.FixedCheckM.runQueries_bind, Ix.Cert.Aggr.FixedCheckM.runQueries_query,
      List.singleton_append, Cryptix.CertiFRI.Oracle.OracleComp.run_query, logMap,
      v6TranscriptBatchHashGWithLog_snd_of_valid G hok, List.map_cons, List.map_nil, hinpEq]
    rw [runQueries_sampleBytesM_of_le .v6Batch G 7 _ _ _ (by
      rw [Cryptix.CertiFRI.P3.ByteQueries.afterHash_output_length]; omega)]
    rfl
  | cons b rest =>
    have hge8 : 8 ≤ s.output.length := by
      rw [houtEq, byteListToUInt8List_length, hstOut]
      rw [hstOut] at hmod8
      simp only [byteListLen] at hmod8 ⊢
      omega
    unfold sampleWordM chSample8GWithLog
    rw [hstOut, runQueries_sampleBytesM_of_le .v6Batch G 8 0 0 s hge8]
    rfl

theorem chSampleGlFuelGWithLog_tracksV6 (fuel : Nat) (st : CompressWrapPure.ChallengerState) :
    TracksV6Queries (fun G => chSampleGlFuelG G fuel st)
      (fun G => chSampleGlFuelGWithLog G fuel st) := by
  induction fuel generalizing st with
  | zero => exact TracksV6Queries.pure _
  | succ fuel' ih =>
    unfold chSampleGlFuelG chSampleGlFuelGWithLog
    refine ofRev ?_ fun _ => rfl
    dsimp only
    exact rBind (chSample8GWithLog_tracksV6 st) fun s => rIteBoolPure (rLift (ih s.state))

theorem chSampleGlFuelGWithLog_tracks (fuel : Nat) (st : CompressWrapPure.ChallengerState) :
    TracksQueries (fun G => chSampleGlFuelG G fuel st)
      (fun G => chSampleGlFuelGWithLog G fuel st) :=
  (chSampleGlFuelGWithLog_tracksV6 fuel st).tracks

theorem chSampleGlFuelGWithLog_allV6Batch (G : ByteOracleFn) (fuel : Nat)
    (st : CompressWrapPure.ChallengerState) :
    AllV6BatchQueries (chSampleGlFuelGWithLog G fuel st).2 :=
  (chSampleGlFuelGWithLog_tracksV6 fuel st).allV6 G

theorem chSampleGlGWithLog_tracksV6 (st : CompressWrapPure.ChallengerState) :
    TracksV6Queries (fun G => chSampleGlG G st) (fun G => chSampleGlGWithLog G st) :=
  chSampleGlFuelGWithLog_tracksV6 64 st

theorem chSampleGlGWithLog_tracks (st : CompressWrapPure.ChallengerState) :
    TracksQueries (fun G => chSampleGlG G st) (fun G => chSampleGlGWithLog G st) :=
  (chSampleGlGWithLog_tracksV6 st).tracks

theorem chSampleGlGWithLog_allV6Batch (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    AllV6BatchQueries (chSampleGlGWithLog G st).2 :=
  (chSampleGlGWithLog_tracksV6 st).allV6 G

theorem chSampleExtGWithLog_tracksV6 (st : CompressWrapPure.ChallengerState) :
    TracksV6Queries (fun G => chSampleExtG G st) (fun G => chSampleExtGWithLog G st) := by
  unfold chSampleExtG chSampleExtGWithLog
  refine ofRev ?_ fun _ => rfl
  dsimp only
  exact rBind (chSampleGlGWithLog_tracksV6 st) fun s0 =>
    rIteBoolPure <| rBind (chSampleGlGWithLog_tracksV6 s0.state) fun s1 =>
      rIteBoolPure <| rMap _ (chSampleGlGWithLog_tracksV6 s1.state)

theorem chSampleExtGWithLog_tracks (st : CompressWrapPure.ChallengerState) :
    TracksQueries (fun G => chSampleExtG G st) (fun G => chSampleExtGWithLog G st) :=
  (chSampleExtGWithLog_tracksV6 st).tracks

theorem chSampleExtGWithLog_allV6Batch (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    AllV6BatchQueries (chSampleExtGWithLog G st).2 :=
  (chSampleExtGWithLog_tracksV6 st).allV6 G

theorem chSampleBitsGWithLog_tracksV6 (st : CompressWrapPure.ChallengerState) (n : Nat) :
    TracksV6Queries (fun G => chSampleBitsG G st n) (fun G => chSampleBitsGWithLog G st n) := by
  unfold chSampleBitsG chSampleBitsGWithLog
  exact ofRev (rMap _ (chSample8GWithLog_tracksV6 st)) fun _ => rfl

theorem chSampleBitsGWithLog_tracks (st : CompressWrapPure.ChallengerState) (n : Nat) :
    TracksQueries (fun G => chSampleBitsG G st n) (fun G => chSampleBitsGWithLog G st n) :=
  (chSampleBitsGWithLog_tracksV6 st n).tracks

theorem chSampleBitsGWithLog_allV6Batch (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState)
    (n : Nat) : AllV6BatchQueries (chSampleBitsGWithLog G st n).2 :=
  (chSampleBitsGWithLog_tracksV6 st n).allV6 G

theorem batchFiatShamirGWithLog_tracksV6 (tlimbs : U64List) (prep : DigestBytesList)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) :
    TracksV6Queries (fun G => batchFiatShamirG G tlimbs prep headers messages)
      (fun G => batchFiatShamirGWithLog G tlimbs prep headers messages) := by
  unfold batchFiatShamirG batchFiatShamirGWithLog
  apply ofRev
  · dsimp only
    exact rBind (chSampleExtGWithLog_tracksV6 _) fun _ =>
      rIteBoolPure <| rMap _ (chSampleExtGWithLog_tracksV6 _)
  · intro _; rfl

theorem batchFiatShamirGWithLog_tracks (tlimbs : U64List) (prep : DigestBytesList)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) :
    TracksQueries (fun G => batchFiatShamirG G tlimbs prep headers messages)
      (fun G => batchFiatShamirGWithLog G tlimbs prep headers messages) :=
  (batchFiatShamirGWithLog_tracksV6 tlimbs prep headers messages).tracks

theorem batchFiatShamirGWithLog_allV6Batch (G : ByteOracleFn) (tlimbs : U64List)
    (prep : DigestBytesList) (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) :
    AllV6BatchQueries (batchFiatShamirGWithLog G tlimbs prep headers messages).2 :=
  (batchFiatShamirGWithLog_tracksV6 tlimbs prep headers messages).allV6 G

theorem shardFiatShamirGWithLog_tracksV6 (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) :
    TracksV6Queries (fun G => shardFiatShamirG G input shard s2 q accs)
      (fun G => shardFiatShamirGWithLog G input shard s2 q accs) := by
  unfold shardFiatShamirG shardFiatShamirGWithLog
  apply ofRev
  · dsimp only
    exact rBind (chSampleExtGWithLog_tracksV6 _) fun _ =>
      rIteBoolPure <| rMap _ (chSampleExtGWithLog_tracksV6 _)
  · intro _; rfl

theorem shardFiatShamirGWithLog_tracks (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) :
    TracksQueries (fun G => shardFiatShamirG G input shard s2 q accs)
      (fun G => shardFiatShamirGWithLog G input shard s2 q accs) :=
  (shardFiatShamirGWithLog_tracksV6 input shard s2 q accs).tracks

theorem shardFiatShamirGWithLog_allV6Batch (G : ByteOracleFn) (input : ByteList) (shard : Nat)
    (s2 q : DigestBytesList) (accs : ExtGlList) :
    AllV6BatchQueries (shardFiatShamirGWithLog G input shard s2 q accs).2 :=
  (shardFiatShamirGWithLog_tracksV6 input shard s2 q accs).allV6 G

theorem pinnedFiatShamirGWithLog_tracksV6 (tlimbs : U64List) (prep : DigestBytesList)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    TracksV6Queries (fun G => pinnedFiatShamirG G tlimbs prep headers messages pinned)
      (fun G => pinnedFiatShamirGWithLog G tlimbs prep headers messages pinned) := by
  unfold pinnedFiatShamirG pinnedFiatShamirGWithLog
  apply ofRev
  · dsimp only
    exact rBind (chSampleExtGWithLog_tracksV6 _) fun _ =>
      rIteBoolPure <| rBind (chSampleExtGWithLog_tracksV6 _) fun _ =>
        rIteBoolPure <| rMap _ (chSampleExtGWithLog_tracksV6 _)
  · intro _; rfl

theorem pinnedFiatShamirGWithLog_tracks (tlimbs : U64List) (prep : DigestBytesList)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    TracksQueries (fun G => pinnedFiatShamirG G tlimbs prep headers messages pinned)
      (fun G => pinnedFiatShamirGWithLog G tlimbs prep headers messages pinned) :=
  (pinnedFiatShamirGWithLog_tracksV6 tlimbs prep headers messages pinned).tracks

theorem pinnedFiatShamirGWithLog_allV6Batch (G : ByteOracleFn) (tlimbs : U64List)
    (prep : DigestBytesList) (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList)
    (pinned : OpenedRound) :
    AllV6BatchQueries (pinnedFiatShamirGWithLog G tlimbs prep headers messages pinned).2 :=
  (pinnedFiatShamirGWithLog_tracksV6 tlimbs prep headers messages pinned).allV6 G

/-! ## Section 6: Query-Logging Batched MMCS Mirror -/

/-- Query-logging variant of `CompressWrapPureG.compressOrderedG`. -/
def compressOrderedGWithLog (G : ByteOracleFn) (bit : Nat) (d s : DigestBytes) :
    DigestBytes × OracleTrace :=
  if bit == 0 then v6MerkleCompressGWithLog G d s else v6MerkleCompressGWithLog G s d

/-- Query-logging variant of `CompressWrapPureG.leafHashAtG`. -/
def leafHashAtGWithLog (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList) (target : Nat) :
    LeafHashResult × OracleTrace :=
  v6MerkleLeafHashCheckedGWithLog G (selectRows rows lhs target)

/-- Query-logging variant of `CompressWrapPureG.injectMaybeG`. -/
def injectMaybeGWithLog (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList) (lh : Nat)
    (d : DigestBytes) : LeafHashResult × OracleTrace :=
  if hasHeight lhs lh == 0 then logPure { ok := 1, digest := d }
  else
    logBind (leafHashAtGWithLog G rows lhs lh) fun lhRes =>
      logMap (fun dig => { ok := lhRes.ok, digest := dig })
        (v6MerkleCompressGWithLog G d lhRes.digest)

/-- Query-logging variant of `CompressWrapPureG.frontierLeavesG`. -/
def frontierLeavesGWithLog (G : ByteOracleFn) (indices : BitListList) (rows : U64List3)
    (lhs : NatList) (logMax : Nat) : FrontierMergeRes × OracleTrace :=
  match indices with
  | .nil =>
    match rows with
    | .nil => logPure { ok := 1, nodes := .nil }
    | .cons _ _ => logPure { ok := 0, nodes := .nil }
  | .cons bits irest =>
    match rows with
    | .nil => logPure { ok := 0, nodes := .nil }
    | .cons r rrest =>
      logBind (leafHashAtGWithLog G r lhs logMax) fun d =>
        logMap (fun tail =>
          let ok := if d.ok == 1 && tail.ok == 1 then 1 else 0
          { ok := ok
            nodes := .cons { idx := bitsToNum bits, bits := bits, rows := r, digest := d.digest }
              tail.nodes })
          (frontierLeavesGWithLog G irest rrest lhs logMax)
termination_by structural indices

/-- Query-logging variant of `CompressWrapPureG.frontierLevelFuelG`. -/
def frontierLevelFuelGWithLog (G : ByteOracleFn) (fuel : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) : FrontierFoldRes × OracleTrace :=
  match fuel with
  | 0 => logPure { ok := 0, nodes := nodes, proof := proof }
  | fuel' + 1 =>
    match nodes with
    | .nil => logPure { ok := 1, nodes := .nil, proof := proof }
    | .cons a rest =>
      match a.bits with
      | .nil => logPure { ok := 0, nodes := .nil, proof := proof }
      | .cons abit aParentBits =>
        let aParent := bitsToNum aParentBits
        match rest with
        | .cons b brest =>
          match b.bits with
          | .nil => logPure { ok := 0, nodes := .nil, proof := proof }
          | .cons _ bParentBits =>
            let bParent := bitsToNum bParentBits
            if aParent == bParent then
              let sameOk := assertSameClaims (selectRowsLe a.rows lhs nextLh)
                (selectRowsLe b.rows lhs nextLh)
              logBind (v6MerkleCompressGWithLog G a.digest b.digest) fun comp =>
                logBind (injectMaybeGWithLog G a.rows lhs nextLh comp) fun merged =>
                  logMap (fun tail =>
                    let ok := if sameOk == 1 && merged.ok == 1 && tail.ok == 1 then 1 else 0
                    { ok := ok
                      nodes := .cons
                        { idx := aParent, bits := aParentBits, rows := a.rows,
                          digest := merged.digest }
                        tail.nodes
                      proof := tail.proof })
                    (frontierLevelFuelGWithLog G fuel' brest proof lhs nextLh)
            else
              match proof with
              | .nil => logPure { ok := 0, nodes := .nil, proof := .nil }
              | .cons sib prest =>
                logBind (compressOrderedGWithLog G abit a.digest sib) fun comp =>
                  logBind (injectMaybeGWithLog G a.rows lhs nextLh comp) fun merged =>
                    logMap (fun tail =>
                      let ok := if merged.ok == 1 && tail.ok == 1 then 1 else 0
                      { ok := ok
                        nodes := .cons
                          { idx := aParent, bits := aParentBits, rows := a.rows,
                            digest := merged.digest }
                          tail.nodes
                        proof := tail.proof })
                      (frontierLevelFuelGWithLog G fuel' rest prest lhs nextLh)
        | .nil =>
          match proof with
          | .nil => logPure { ok := 0, nodes := .nil, proof := .nil }
          | .cons sib prest =>
            logBind (compressOrderedGWithLog G abit a.digest sib) fun comp =>
              logMap (fun merged =>
                { ok := merged.ok
                  nodes := .cons
                    { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest }
                    .nil
                  proof := prest })
                (injectMaybeGWithLog G a.rows lhs nextLh comp)
termination_by structural fuel

/-- Query-logging variant of `CompressWrapPureG.frontierFoldG`. -/
def frontierFoldGWithLog (G : ByteOracleFn) (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) : Nat → FrontierFoldRes × OracleTrace
  | 0 => logPure { ok := 1, nodes := nodes, proof := proof }
  | levels + 1 =>
    logBind (frontierLevelFuelGWithLog G (frontierLen nodes + 1) nodes proof lhs levels) fun step =>
      if step.ok == 0 then logPure { ok := 0, nodes := .nil, proof := .nil }
      else frontierFoldGWithLog G step.nodes step.proof lhs levels
termination_by structural levels => levels

/-- Query-logging variant of `CompressWrapPureG.mmcsVerifyMultiG`. -/
def mmcsVerifyMultiGWithLog (G : ByteOracleFn) (cap : DigestBytesList) (rows : U64List3)
    (lhs : NatList) (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) :
    Nat × OracleTrace :=
  if u64List3Len rows != bitListListLen indices then logPure 0
  else
    logBind (frontierLeavesGWithLog G indices rows lhs logMax) fun leavesRes =>
      if leavesRes.ok == 0 then logPure 0
      else
        let sortedRes := frontierSortFuel (frontierLen leavesRes.nodes + 2) leavesRes.nodes
        if sortedRes.ok == 0 then logPure 0
        else
          logMap (fun foldRes =>
            if foldRes.ok == 0 then 0
            else
              match foldRes.proof with
              | .cons _ _ => 0
              | .nil =>
                match foldRes.nodes with
                | .nil => 0
                | .cons root noMore =>
                  match noMore with
                  | .cons _ _ => 0
                  | .nil =>
                    if root.idx != 0 then 0
                    else
                      match cap with
                      | .nil => 0
                      | .cons expected capRest =>
                        match capRest with
                        | .cons _ _ => 0
                        | .nil => digestBytesEq expected root.digest)
            (frontierFoldGWithLog G sortedRes.nodes proof lhs logMax)

theorem compressOrderedGWithLog_tracksV6 (bit : Nat) (d s : DigestBytes) :
    TracksV6Queries (fun G => compressOrderedG G bit d s)
      (fun G => compressOrderedGWithLog G bit d s) :=
  TracksV6Queries.ite _ (fun _ => v6MerkleCompressGWithLog_tracksV6 d s)
    (fun _ => v6MerkleCompressGWithLog_tracksV6 s d)

theorem compressOrderedGWithLog_tracks (bit : Nat) (d s : DigestBytes) :
    TracksQueries (fun G => compressOrderedG G bit d s)
      (fun G => compressOrderedGWithLog G bit d s) :=
  (compressOrderedGWithLog_tracksV6 bit d s).tracks

theorem compressOrderedGWithLog_allV6Batch (G : ByteOracleFn) (bit : Nat) (d s : DigestBytes) :
    AllV6BatchQueries (compressOrderedGWithLog G bit d s).2 :=
  (compressOrderedGWithLog_tracksV6 bit d s).allV6 G

theorem leafHashAtGWithLog_tracksV6 (rows : U64ListList) (lhs : NatList) (target : Nat) :
    TracksV6Queries (fun G => leafHashAtG G rows lhs target)
      (fun G => leafHashAtGWithLog G rows lhs target) :=
  v6MerkleLeafHashCheckedGWithLog_tracksV6 (selectRows rows lhs target)

theorem leafHashAtGWithLog_tracks (rows : U64ListList) (lhs : NatList) (target : Nat) :
    TracksQueries (fun G => leafHashAtG G rows lhs target)
      (fun G => leafHashAtGWithLog G rows lhs target) :=
  (leafHashAtGWithLog_tracksV6 rows lhs target).tracks

theorem leafHashAtGWithLog_allV6Batch (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList)
    (target : Nat) : AllV6BatchQueries (leafHashAtGWithLog G rows lhs target).2 :=
  (leafHashAtGWithLog_tracksV6 rows lhs target).allV6 G

theorem injectMaybeGWithLog_tracksV6 (rows : U64ListList) (lhs : NatList) (lh : Nat)
    (d : DigestBytes) :
    TracksV6Queries (fun G => injectMaybeG G rows lhs lh d)
      (fun G => injectMaybeGWithLog G rows lhs lh d) := by
  unfold injectMaybeG injectMaybeGWithLog
  refine ofRev ?_ fun _ => rfl
  exact rIteBoolPure <| rBind (leafHashAtGWithLog_tracksV6 rows lhs lh) fun lhRes =>
    rMap _ (v6MerkleCompressGWithLog_tracksV6 d lhRes.digest)

theorem injectMaybeGWithLog_tracks (rows : U64ListList) (lhs : NatList) (lh : Nat)
    (d : DigestBytes) :
    TracksQueries (fun G => injectMaybeG G rows lhs lh d)
      (fun G => injectMaybeGWithLog G rows lhs lh d) :=
  (injectMaybeGWithLog_tracksV6 rows lhs lh d).tracks

theorem injectMaybeGWithLog_allV6Batch (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList)
    (lh : Nat) (d : DigestBytes) : AllV6BatchQueries (injectMaybeGWithLog G rows lhs lh d).2 :=
  (injectMaybeGWithLog_tracksV6 rows lhs lh d).allV6 G

theorem frontierLeavesGWithLog_tracksV6 (indices : BitListList) (rows : U64List3)
    (lhs : NatList) (logMax : Nat) :
    TracksV6Queries (fun G => frontierLeavesG G indices rows lhs logMax)
      (fun G => frontierLeavesGWithLog G indices rows lhs logMax) := by
  induction indices generalizing rows with
  | nil =>
    cases rows <;> exact TracksV6Queries.pure _
  | cons bits irest ih =>
    cases rows with
    | nil => exact TracksV6Queries.pure _
    | cons r rrest =>
      unfold frontierLeavesG frontierLeavesGWithLog
      refine ofRev ?_ fun _ => rfl
      dsimp only
      exact rBind (leafHashAtGWithLog_tracksV6 r lhs logMax) fun _ => rMap _ (ih rrest)

theorem frontierLeavesGWithLog_tracks (indices : BitListList) (rows : U64List3)
    (lhs : NatList) (logMax : Nat) :
    TracksQueries (fun G => frontierLeavesG G indices rows lhs logMax)
      (fun G => frontierLeavesGWithLog G indices rows lhs logMax) :=
  (frontierLeavesGWithLog_tracksV6 indices rows lhs logMax).tracks

theorem frontierLeavesGWithLog_allV6Batch (G : ByteOracleFn) (indices : BitListList)
    (rows : U64List3) (lhs : NatList) (logMax : Nat) :
    AllV6BatchQueries (frontierLeavesGWithLog G indices rows lhs logMax).2 :=
  (frontierLeavesGWithLog_tracksV6 indices rows lhs logMax).allV6 G

theorem frontierLevelFuelGWithLog_tracksV6 (fuel : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) :
    TracksV6Queries (fun G => frontierLevelFuelG G fuel nodes proof lhs nextLh)
      (fun G => frontierLevelFuelGWithLog G fuel nodes proof lhs nextLh) := by
  induction fuel generalizing nodes proof with
  | zero => exact TracksV6Queries.pure _
  | succ fuel' ih =>
    cases nodes with
    | nil => exact TracksV6Queries.pure _
    | cons a rest =>
      cases hab : a.bits with
      | nil =>
        unfold frontierLevelFuelG frontierLevelFuelGWithLog
        simp only [hab]
        exact TracksV6Queries.pure _
      | cons abit aParentBits =>
        cases rest with
        | nil =>
          cases proof with
          | nil =>
            unfold frontierLevelFuelG frontierLevelFuelGWithLog
            simp only [hab]
            exact TracksV6Queries.pure _
          | cons sib prest =>
            unfold frontierLevelFuelG frontierLevelFuelGWithLog
            simp only [hab]
            refine ofRev ?_ fun _ => rfl
            exact rBind (compressOrderedGWithLog_tracksV6 abit a.digest sib) fun comp =>
              rMap _ (injectMaybeGWithLog_tracksV6 a.rows lhs nextLh comp)
        | cons b brest =>
          cases hbb : b.bits with
          | nil =>
            unfold frontierLevelFuelG frontierLevelFuelGWithLog
            simp only [hab, hbb]
            exact TracksV6Queries.pure _
          | cons bbit bParentBits =>
            unfold frontierLevelFuelG frontierLevelFuelGWithLog
            simp only [hab, hbb]
            refine ofRev ?_ fun _ => rfl
            refine rIteBool (fun _ => ?_) (fun _ => ?_)
            · exact rBind (v6MerkleCompressGWithLog_tracksV6 a.digest b.digest) fun comp =>
                rBind (injectMaybeGWithLog_tracksV6 a.rows lhs nextLh comp) fun _ =>
                  rMap _ (ih brest proof)
            · cases proof with
              | nil => exact rPure _
              | cons sib prest =>
                exact rBind (compressOrderedGWithLog_tracksV6 abit a.digest sib) fun comp =>
                  rBind (injectMaybeGWithLog_tracksV6 a.rows lhs nextLh comp) fun _ =>
                    rMap _ (ih (.cons b brest) prest)

theorem frontierLevelFuelGWithLog_tracks (fuel : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) :
    TracksQueries (fun G => frontierLevelFuelG G fuel nodes proof lhs nextLh)
      (fun G => frontierLevelFuelGWithLog G fuel nodes proof lhs nextLh) :=
  (frontierLevelFuelGWithLog_tracksV6 fuel nodes proof lhs nextLh).tracks

theorem frontierLevelFuelGWithLog_allV6Batch (G : ByteOracleFn) (fuel : Nat)
    (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) :
    AllV6BatchQueries (frontierLevelFuelGWithLog G fuel nodes proof lhs nextLh).2 :=
  (frontierLevelFuelGWithLog_tracksV6 fuel nodes proof lhs nextLh).allV6 G

theorem frontierFoldGWithLog_tracksV6 (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) (levels : Nat) :
    TracksV6Queries (fun G => frontierFoldG G nodes proof lhs levels)
      (fun G => frontierFoldGWithLog G nodes proof lhs levels) := by
  induction levels generalizing nodes proof with
  | zero => exact TracksV6Queries.pure _
  | succ levels' ih =>
    unfold frontierFoldG frontierFoldGWithLog
    refine ofRev ?_ fun _ => rfl
    dsimp only
    exact rBind (frontierLevelFuelGWithLog_tracksV6 _ nodes proof lhs levels') fun step =>
      rIteBoolPure (rLift (ih step.nodes step.proof))

theorem frontierFoldGWithLog_tracks (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) (levels : Nat) :
    TracksQueries (fun G => frontierFoldG G nodes proof lhs levels)
      (fun G => frontierFoldGWithLog G nodes proof lhs levels) :=
  (frontierFoldGWithLog_tracksV6 nodes proof lhs levels).tracks

theorem frontierFoldGWithLog_allV6Batch (G : ByteOracleFn) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (levels : Nat) :
    AllV6BatchQueries (frontierFoldGWithLog G nodes proof lhs levels).2 :=
  (frontierFoldGWithLog_tracksV6 nodes proof lhs levels).allV6 G

theorem mmcsVerifyMultiGWithLog_tracksV6 (cap : DigestBytesList) (rows : U64List3)
    (lhs : NatList) (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) :
    TracksV6Queries (fun G => mmcsVerifyMultiG G cap rows lhs indices proof logMax)
      (fun G => mmcsVerifyMultiGWithLog G cap rows lhs indices proof logMax) := by
  unfold mmcsVerifyMultiG mmcsVerifyMultiGWithLog
  apply ofRev
  · refine rIteBoolPure <| rBind (frontierLeavesGWithLog_tracksV6 indices rows lhs logMax) fun _ =>
      rIteBoolPure <| rIteBoolPure <| rMap _ (frontierFoldGWithLog_tracksV6 _ proof lhs logMax)
  · intro _; rfl

theorem mmcsVerifyMultiGWithLog_tracks (cap : DigestBytesList) (rows : U64List3)
    (lhs : NatList) (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) :
    TracksQueries (fun G => mmcsVerifyMultiG G cap rows lhs indices proof logMax)
      (fun G => mmcsVerifyMultiGWithLog G cap rows lhs indices proof logMax) :=
  (mmcsVerifyMultiGWithLog_tracksV6 cap rows lhs indices proof logMax).tracks

theorem mmcsVerifyMultiGWithLog_allV6Batch (G : ByteOracleFn) (cap : DigestBytesList)
    (rows : U64List3) (lhs : NatList) (indices : BitListList) (proof : DigestBytesList)
    (logMax : Nat) :
    AllV6BatchQueries (mmcsVerifyMultiGWithLog G cap rows lhs indices proof logMax).2 :=
  (mmcsVerifyMultiGWithLog_tracksV6 cap rows lhs indices proof logMax).allV6 G

/-! ## Section 7: Query-Logging PCS / Multi-Arity FRI Mirror -/

/-- Query-logging variant of `CompressWrapPureG.sampleExtNG`. -/
def sampleExtNGWithLog (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    Nat → SampleExtNOut × OracleTrace
  | 0 => logPure { ok := 1, vals := .nil, state := st }
  | n + 1 =>
    logBind (chSampleExtGWithLog G st) fun s =>
      if s.ok == 0 then logPure { ok := 0, vals := .nil, state := st }
      else
        logMap (fun t => { ok := t.ok, vals := .cons s.val t.vals, state := t.state })
          (sampleExtNGWithLog G s.state n)
termination_by structural n => n

/-- Query-logging variant of `CompressWrapPureG.pcsCheckWitnessG`. -/
def pcsCheckWitnessGWithLog (G : ByteOracleFn) (input : ByteList) (witness : U64Bytes)
    (bits : Nat) : PowCheckOut × OracleTrace :=
  if glLtPBytes witness == 0 then logPure { ok := 0, state := { input := .nil, output := .nil } }
  else if bits == 0 then
    if u64BytesEq witness u64Zero == 0 then
      logPure { ok := 0, state := { input := .nil, output := .nil } }
    else logPure { ok := 1, state := { input := input, output := .nil } }
  else
    logMap (fun s =>
      let ok := if bitsToNum s.bits == 0 then 1 else 0
      { ok := ok, state := s.state })
      (chSampleBitsGWithLog G { input := snocU64 input witness, output := .nil } bits)

/-- Query-logging variant of `CompressWrapPureG.pcsBetasG`. -/
def pcsBetasGWithLog (G : ByteOracleFn) (input : ByteList) (comms : MerkleCapList)
    (witnesses : U64List) (bits : Nat) : SampleExtNOut × OracleTrace :=
  let bad : SampleExtNOut := { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
  match comms with
  | .nil =>
    match witnesses with
    | .nil => logPure { ok := 1, vals := .nil, state := { input := input, output := .nil } }
    | .cons _ _ => logPure bad
  | .cons c rest =>
    match witnesses with
    | .nil => logPure bad
    | .cons w wrest =>
      logBind (pcsCheckWitnessGWithLog G (snocCap input c) w bits) fun pw =>
        if pw.ok == 0 then logPure bad
        else
          logBind (chSampleExtGWithLog G pw.state) fun sb =>
            if sb.ok == 0 then logPure bad
            else
              logMap (fun tail =>
                { ok := tail.ok, vals := .cons sb.val tail.vals, state := tail.state })
                (pcsBetasGWithLog G sb.state.input rest wrest bits)
termination_by structural comms

/-- Query-logging variant of `CompressWrapPureG.sampleQueryIndicesG`. -/
def sampleQueryIndicesGWithLog (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState)
    (n logGmax : Nat) : BitListList × OracleTrace :=
  match n with
  | 0 => logPure .nil
  | n' + 1 =>
    logBind (chSampleBitsGWithLog G st logGmax) fun s =>
      logMap (BitListList.cons s.bits) (sampleQueryIndicesGWithLog G s.state n' logGmax)
termination_by structural n

/-- Query-logging variant of `CompressWrapPureG.verifyCommitMultiG`. -/
def verifyCommitMultiGWithLog (G : ByteOracleFn) (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (allRows : U64List3) (indices : BitListList)
    (logCur maxLogArity : Nat) : Nat × OracleTrace :=
  match steps with
  | .nil => match comms with | .nil => logPure 1 | .cons _ _ => logPure 0
  | .cons st srest =>
    match comms with
    | .nil => logPure 0
    | .cons c crest =>
      let la := st.logArity
      if la == 0 || la > maxLogArity || logCur < la then logPure 0
      else if extGlListListLen st.siblingValues != bitListListLen indices then logPure 0
      else
        let nextIndices := dropIndexBits indices la
        let lh := logCur - la
        let peeled := peelRoundRows allRows
        if peeled.ok == 0 then logPure 0
        else
          logBind (mmcsVerifyMultiGWithLog G c peeled.roundRows (.cons lh .nil) nextIndices
              st.openingProof lh) fun ok =>
            if ok == 0 then logPure 0
            else verifyCommitMultiGWithLog G srest crest peeled.remRows nextIndices lh maxLogArity
termination_by structural steps

/-- Query-logging variant of `CompressWrapPureG.pcsFriVerifyG`. -/
def pcsFriVerifyGWithLog (G : ByteOracleFn) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) : Nat × OracleTrace :=
  let numRounds := merkleCapListLen opening.commitPhaseCommits
  let prepCnt := match prepOpt with | .noPreprocessed => 0 | .somePreprocessed _ => 1
  if u64ListLen opening.commitPowWitnesses != numRounds then logPure 0
  else if batchOpeningListLen opening.inputOpenings != 3 + prepCnt then logPure 0
  else if commitStepListLen opening.commitPhaseOpenings != numRounds then logPure 0
  else if extGlListLen opening.finalPoly != pow2NatSmall logFinalPolyLen then logPure 0
  else
    let obs := roundOnto stage1 (roundOnto stage2 (roundOnto qOpened (prepOnto prepOpt .nil)))
    let inp0 := byteListAppend postZetaInput obs
    let distinctHs := collectHeightsDesc logDegrees logBlowup .nil
    let maxW0 := roundMaxWidth stage1 0
    let maxW1 := roundMaxWidth stage2 maxW0
    let maxW2 := roundMaxWidth qOpened maxW1
    let maxW := match prepOpt with
      | .noPreprocessed => maxW2
      | .somePreprocessed pr => roundMaxWidth pr maxW2
    let maxOpen := maxOpeningsAcrossHeights distinctHs logBlowup logDegrees prepOpt prepIndices
      pinning 0
    let kCol := tensorNumChallenges maxW
    let kOpen := tensorNumChallenges maxOpen
    if kCol + kOpen ≥ 33 then logPure 0 else
    logBind (sampleExtNGWithLog G { input := inp0, output := .nil } kCol) fun colRes =>
      if colRes.ok == 0 then logPure 0 else
      logBind (sampleExtNGWithLog G colRes.state kOpen) fun openRes =>
        if openRes.ok == 0 then logPure 0 else
        let colWeights := tensorWeights colRes.vals maxW
        let openWeights := tensorWeights openRes.vals maxOpen
        logBind (pcsBetasGWithLog G openRes.state.input opening.commitPhaseCommits
            opening.commitPowWitnesses commitPowBits) fun betaRes =>
          if betaRes.ok == 0 then logPure 0 else
          let inp1 := byteListAppend betaRes.state.input (extRowOnto opening.finalPoly .nil)
          let inp2 := obsLogArities inp1 opening.commitPhaseOpenings
          logBind (pcsCheckWitnessGWithLog G inp2 opening.queryPowWitness queryPowBits) fun qpwRes =>
            if qpwRes.ok == 0 then logPure 0 else
            let arities := extractStepArities opening.commitPhaseOpenings
            let logFinal := logBlowup + logFinalPolyLen
            let logGmax := sumNatList arities + logFinal
            if logGmax ≥ 33 then logPure 0
            else if heightsFit logDegrees logBlowup logGmax == 0 then logPure 0
            else
              logBind (sampleQueryIndicesGWithLog G qpwRes.state numQueries logGmax) fun indices =>
                match opening.inputOpenings with
                | .cons boS1 (.cons boS2 (.cons boQ io3)) =>
                  let hall := heightsAll logDegrees logBlowup
                  logBind (mmcsVerifyMultiGWithLog G s1c boS1.openedValues hall indices
                      boS1.openingProof logGmax) fun okS1 =>
                    if okS1 == 0 then logPure 0
                    else logBind (mmcsVerifyMultiGWithLog G s2c boS2.openedValues hall indices
                        boS2.openingProof logGmax) fun okS2 =>
                      if okS2 == 0 then logPure 0
                      else logBind (mmcsVerifyMultiGWithLog G qc boQ.openedValues hall indices
                          boQ.openingProof logGmax) fun okQ =>
                        if okQ == 0 then logPure 0
                        else
                          let pCheckRun : PrepBatchCheckOut × OracleTrace := match prepOpt with
                            | .noPreprocessed =>
                              match io3 with
                              | .nil => logPure { ok := 1, rows := .nil }
                              | .cons _ _ => logPure { ok := 0, rows := .nil }
                            | .somePreprocessed _ =>
                              match io3 with
                              | .cons boP .nil =>
                                let ph := heightsPrep logDegrees logBlowup prepIndices
                                let lp := heightsMax ph
                                let pIndices := dropIndexBits indices (logGmax - lp)
                                logMap (fun ok => { ok := ok, rows := boP.openedValues })
                                  (mmcsVerifyMultiGWithLog G prepCommit boP.openedValues ph
                                    pIndices boP.openingProof lp)
                              | _ => logPure { ok := 0, rows := .nil }
                          logBind pCheckRun fun pCheck =>
                            if pCheck.ok == 0 then logPure 0
                            else
                              let initBuckets := buildInitBuckets distinctHs openWeights
                              let heightInfos := buildHeightInfos distinctHs logBlowup zeta
                              let stepSibs := extractStepSibs opening.commitPhaseOpenings
                              let qLoop := queryLoop indices boS1.openedValues boS2.openedValues
                                boQ.openedValues pCheck.rows stepSibs arities initBuckets
                                heightInfos colWeights stage1 stage2 qOpened prepOpt prepIndices
                                logDegrees zeta logBlowup logGmax logFinal maxLogArity betaRes.vals
                                opening.finalPoly pinning z0
                              if qLoop.ok == 0 then logPure 0
                              else verifyCommitMultiGWithLog G opening.commitPhaseOpenings
                                opening.commitPhaseCommits qLoop.allRows indices logGmax maxLogArity
                | _ => logPure 0

theorem sampleExtNGWithLog_tracksV6 (st : CompressWrapPure.ChallengerState) (n : Nat) :
    TracksV6Queries (fun G => sampleExtNG G st n) (fun G => sampleExtNGWithLog G st n) := by
  induction n generalizing st with
  | zero => exact TracksV6Queries.pure _
  | succ n' ih =>
    unfold sampleExtNG sampleExtNGWithLog
    refine ofRev ?_ fun _ => rfl
    dsimp only
    exact rBind (chSampleExtGWithLog_tracksV6 st) fun s =>
      rIteBoolPure (rMap _ (ih s.state))

theorem sampleExtNGWithLog_tracks (st : CompressWrapPure.ChallengerState) (n : Nat) :
    TracksQueries (fun G => sampleExtNG G st n) (fun G => sampleExtNGWithLog G st n) :=
  (sampleExtNGWithLog_tracksV6 st n).tracks

theorem sampleExtNGWithLog_allV6Batch (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState)
    (n : Nat) : AllV6BatchQueries (sampleExtNGWithLog G st n).2 :=
  (sampleExtNGWithLog_tracksV6 st n).allV6 G

theorem pcsCheckWitnessGWithLog_tracksV6 (input : ByteList) (witness : U64Bytes) (bits : Nat) :
    TracksV6Queries (fun G => pcsCheckWitnessG G input witness bits)
      (fun G => pcsCheckWitnessGWithLog G input witness bits) := by
  unfold pcsCheckWitnessG pcsCheckWitnessGWithLog
  refine ofRev ?_ fun _ => rfl
  refine rIteBoolPure ?_
  refine rIteBool (fun _ => rIteBoolPure (rPure _)) fun _ => ?_
  exact rMap _ (chSampleBitsGWithLog_tracksV6 _ bits)

theorem pcsCheckWitnessGWithLog_tracks (input : ByteList) (witness : U64Bytes) (bits : Nat) :
    TracksQueries (fun G => pcsCheckWitnessG G input witness bits)
      (fun G => pcsCheckWitnessGWithLog G input witness bits) :=
  (pcsCheckWitnessGWithLog_tracksV6 input witness bits).tracks

theorem pcsCheckWitnessGWithLog_allV6Batch (G : ByteOracleFn) (input : ByteList)
    (witness : U64Bytes) (bits : Nat) :
    AllV6BatchQueries (pcsCheckWitnessGWithLog G input witness bits).2 :=
  (pcsCheckWitnessGWithLog_tracksV6 input witness bits).allV6 G

theorem pcsBetasGWithLog_tracksV6 (input : ByteList) (comms : MerkleCapList) (witnesses : U64List)
    (bits : Nat) :
    TracksV6Queries (fun G => pcsBetasG G input comms witnesses bits)
      (fun G => pcsBetasGWithLog G input comms witnesses bits) := by
  induction comms generalizing input witnesses with
  | nil =>
    cases witnesses <;> exact TracksV6Queries.pure _
  | cons c rest ih =>
    cases witnesses with
    | nil => exact TracksV6Queries.pure _
    | cons w wrest =>
      unfold pcsBetasG pcsBetasGWithLog
      refine ofRev ?_ fun _ => rfl
      dsimp only
      exact rBind (pcsCheckWitnessGWithLog_tracksV6 _ w bits) fun pw =>
        rIteBoolPure <| rBind (chSampleExtGWithLog_tracksV6 pw.state) fun sb =>
          rIteBoolPure <| rMap _ (ih sb.state.input wrest)

theorem pcsBetasGWithLog_tracks (input : ByteList) (comms : MerkleCapList) (witnesses : U64List)
    (bits : Nat) :
    TracksQueries (fun G => pcsBetasG G input comms witnesses bits)
      (fun G => pcsBetasGWithLog G input comms witnesses bits) :=
  (pcsBetasGWithLog_tracksV6 input comms witnesses bits).tracks

theorem pcsBetasGWithLog_allV6Batch (G : ByteOracleFn) (input : ByteList) (comms : MerkleCapList)
    (witnesses : U64List) (bits : Nat) :
    AllV6BatchQueries (pcsBetasGWithLog G input comms witnesses bits).2 :=
  (pcsBetasGWithLog_tracksV6 input comms witnesses bits).allV6 G

theorem sampleQueryIndicesGWithLog_tracksV6 (st : CompressWrapPure.ChallengerState)
    (n logGmax : Nat) :
    TracksV6Queries (fun G => sampleQueryIndicesG G st n logGmax)
      (fun G => sampleQueryIndicesGWithLog G st n logGmax) := by
  induction n generalizing st with
  | zero => exact TracksV6Queries.pure _
  | succ n' ih =>
    unfold sampleQueryIndicesG sampleQueryIndicesGWithLog
    refine ofRev ?_ fun _ => rfl
    dsimp only
    exact rBind (chSampleBitsGWithLog_tracksV6 st logGmax) fun s => rMap _ (ih s.state)

theorem sampleQueryIndicesGWithLog_tracks (st : CompressWrapPure.ChallengerState)
    (n logGmax : Nat) :
    TracksQueries (fun G => sampleQueryIndicesG G st n logGmax)
      (fun G => sampleQueryIndicesGWithLog G st n logGmax) :=
  (sampleQueryIndicesGWithLog_tracksV6 st n logGmax).tracks

theorem sampleQueryIndicesGWithLog_allV6Batch (G : ByteOracleFn)
    (st : CompressWrapPure.ChallengerState) (n logGmax : Nat) :
    AllV6BatchQueries (sampleQueryIndicesGWithLog G st n logGmax).2 :=
  (sampleQueryIndicesGWithLog_tracksV6 st n logGmax).allV6 G

theorem verifyCommitMultiGWithLog_tracksV6 (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (allRows : U64List3) (indices : BitListList)
    (logCur maxLogArity : Nat) :
    TracksV6Queries (fun G => verifyCommitMultiG G steps comms allRows indices logCur maxLogArity)
      (fun G => verifyCommitMultiGWithLog G steps comms allRows indices logCur maxLogArity) := by
  induction steps generalizing comms allRows indices logCur with
  | nil =>
    cases comms <;> exact TracksV6Queries.pure _
  | cons st srest ih =>
    cases comms with
    | nil => exact TracksV6Queries.pure _
    | cons c crest =>
      unfold verifyCommitMultiG verifyCommitMultiGWithLog
      refine ofRev ?_ fun _ => rfl
      dsimp only
      refine rIteBoolPure <| rIteBoolPure <| rIteBoolPure ?_
      exact rBind (mmcsVerifyMultiGWithLog_tracksV6 c _ _ _ st.openingProof _) fun _ =>
        rIteBoolPure (rLift (ih crest _ _ _))

theorem verifyCommitMultiGWithLog_tracks (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (allRows : U64List3) (indices : BitListList)
    (logCur maxLogArity : Nat) :
    TracksQueries (fun G => verifyCommitMultiG G steps comms allRows indices logCur maxLogArity)
      (fun G => verifyCommitMultiGWithLog G steps comms allRows indices logCur maxLogArity) :=
  (verifyCommitMultiGWithLog_tracksV6 steps comms allRows indices logCur maxLogArity).tracks

theorem verifyCommitMultiGWithLog_allV6Batch (G : ByteOracleFn) (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (allRows : U64List3) (indices : BitListList)
    (logCur maxLogArity : Nat) :
    AllV6BatchQueries
      (verifyCommitMultiGWithLog G steps comms allRows indices logCur maxLogArity).2 :=
  (verifyCommitMultiGWithLog_tracksV6 steps comms allRows indices logCur maxLogArity).allV6 G

theorem pcsFriVerifyGWithLog_tracksV6 (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    TracksV6Queries
      (fun G => pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
        prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0)
      (fun G => pcsFriVerifyGWithLog G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c
        qc prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0) := by
  rcases opening with ⟨_, _, io, _, _, _⟩
  rcases prepOpt with _ | _ <;>
    rcases io with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  all_goals
    unfold pcsFriVerifyG pcsFriVerifyGWithLog
    apply ofRev
    · dsimp only
      iterate 4 apply rIteBoolPure
      apply rItePure
      apply rBind (sampleExtNGWithLog_tracksV6 _ _); intro _; apply rIteBoolPure
      apply rBind (sampleExtNGWithLog_tracksV6 _ _); intro _; apply rIteBoolPure
      apply rBind (pcsBetasGWithLog_tracksV6 _ _ _ _); intro _; apply rIteBoolPure
      apply rBind (pcsCheckWitnessGWithLog_tracksV6 _ _ _); intro _; apply rIteBoolPure
      apply rItePure; apply rIteBoolPure
      apply rBind (sampleQueryIndicesGWithLog_tracksV6 _ _ _); intro _
      first
      | exact rPure _
      | (apply rBind (mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _); intro _; apply rIteBoolPure
         apply rBind (mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _); intro _; apply rIteBoolPure
         apply rBind (mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _); intro _; apply rIteBoolPure
         apply rBindR
         · first
           | exact rPure _
           | exact rMap _ (mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _)
         · intro _
           apply rIteBoolPure; apply rIteBoolPure
           exact rLift (verifyCommitMultiGWithLog_tracksV6 _ _ _ _ _ _))
    · intro _; rfl

theorem pcsFriVerifyGWithLog_tracks (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    TracksQueries
      (fun G => pcsFriVerifyG G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
        prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0)
      (fun G => pcsFriVerifyGWithLog G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c
        qc prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0) :=
  (pcsFriVerifyGWithLog_tracksV6 postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
    prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
    commitPowBits queryPowBits pinning z0).tracks

theorem pcsFriVerifyGWithLog_allV6Batch (G : ByteOracleFn) (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : StarkWire.FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    AllV6BatchQueries
      (pcsFriVerifyGWithLog G postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
        prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0).2 :=
  (pcsFriVerifyGWithLog_tracksV6 postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc
    prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
    commitPowBits queryPowBits pinning z0).allV6 G

/-! ## Section 8: Query-Logging Shard, Batch, Root, and Child-Verifier Mirror -/

/-- Query-logging variant of `CompressWrapPureG.batchChallengesG`. -/
def batchChallengesGWithLog (G : ByteOracleFn) (sys : SysKey)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    BatchChOut × OracleTrace :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let prepCap := optCommitCap sys.prepCommit
  if sys.params.pinning == 1 then
    if pinsOk sys.circuits sys.prepIndices headers pinned == 0 then logPure bad
    else pinnedFiatShamirGWithLog G sys.transcriptLimbs prepCap headers messages pinned
  else
    match pinned with
    | .cons _ _ => logPure bad
    | .nil =>
      logMap (fun bfs =>
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input })
        (batchFiatShamirGWithLog G sys.transcriptLimbs prepCap headers messages)

/-- Query-logging variant of `CompressWrapPureG.verifyShardWithFloorG`. -/
def verifyShardWithFloorGWithLog (G : ByteOracleFn) (enforceFloor : Nat) (sys : SysKey)
    (header : StarkWire.ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) : VerifyShardOut × OracleTrace :=
  let bad : VerifyShardOut := { ok := 0, lastAcc := extZero }
  let p := sys.params
  if p.capHeight != 0 then logPure bad
  else if p.maxLogArity == 0 || p.maxLogArity > 3 then logPure bad
  else if p.logBlowup < 1 || p.numQueries < 1 || p.commitPowBits > 32 || p.queryPowBits > 32 then
    logPure bad
  else if enforceFloor != 0 && checkSecurityFloor p == 0 then logPure bad
  else
    let numCircuits := extGlListLen proof.intermediateAccs
    if numCircuits == 0 then logPure bad
    else if openedRoundLen proof.stage1Opened != numCircuits then logPure bad
    else if openedRoundLen proof.stage2Opened != numCircuits then logPure bad
    else if openedRoundLen proof.quotientOpened != numCircuits then logPure bad
    else if assertBits proof.active == 0 then logPure bad
    else if natListLen proof.active != sysCircuitListLen sys.circuits then logPure bad
    else
      let ac := selectActiveCircuits sys.circuits proof.active
      let ap := selectActivePrep sys.prepIndices proof.active
      if ac.ok == 0 || ap.ok == 0 then logPure bad
      else if sysCircuitListLen ac.circuits != numCircuits then logPure bad
      else if assertSameNatList header.active proof.active == 0 then logPure bad
      else if assertSameCap header.stage1 proof.commitments.stage1 == 0 then logPure bad
      else if assertSameNatList header.logDegrees proof.logDegrees == 0 then logPure bad
      else if assertLogDegreesOk proof.logDegrees == 0 then logPure bad
      else if countOnes proof.active != natListLen proof.logDegrees then logPure bad
      else
        let prepMatch := match sys.prepCommit, proof.preprocessedOpened with
          | .noCommit, .noPreprocessed => 1
          | .someCommit _, .somePreprocessed _ => 1
          | _, _ => 0
        if prepMatch == 0 then logPure bad
        else
          logBind (shardFiatShamirGWithLog G input shard proof.commitments.stage2
              proof.commitments.quotient proof.intermediateAccs) fun fs =>
            if fs.ok == 0 || extIsZero fs.zeta == 1 then logPure bad
            else
              let acc0Res := claimsAcc extZero header.claims lch fch
              if acc0Res.ok == 0 then logPure bad
              else if oodLoop ac.circuits ap.prepIndices proof.logDegrees proof.intermediateAccs
                proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
                acc0Res.lastAcc lch fch fs.alpha fs.zeta == 0 then logPure bad
              else
                let po := pinnedOpenings p.pinning z0 proof.logDegrees p.logBlowup ac.circuits
                  ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
                if po.ok == 0 then logPure bad
                else
                  logMap (fun ok =>
                    if ok == 0 then bad else { ok := 1, lastAcc := lastAcc proof.intermediateAccs })
                    (pcsFriVerifyGWithLog G fs.postZetaInput po.stage1 proof.stage2Opened
                      proof.quotientOpened po.prepOpt proof.openingProof
                      proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
                      (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
                      p.logBlowup p.logFinalPolyLen p.maxLogArity p.numQueries
                      p.commitPowBits p.queryPowBits p.pinning z0)

/-- Query-logging variant of `CompressWrapPureG.verifyShardG`. -/
def verifyShardGWithLog (G : ByteOracleFn) (sys : SysKey) (header : StarkWire.ShardHeader)
    (shard : Nat) (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl)
    (pins : ExtGlListList) : VerifyShardOut × OracleTrace :=
  verifyShardWithFloorGWithLog G 1 sys header shard proof input lch fch z0 pins

/-- Query-logging variant of `CompressWrapPureG.verifyShardsWithFloorG`. -/
def verifyShardsWithFloorGWithLog (G : ByteOracleFn) (enforceFloor : Nat) (sys : SysKey)
    (headers : StarkWire.ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound)
    (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) : VerifyShardOut × OracleTrace :=
  match headers with
  | .nil =>
    match proofs with
    | .nil => logPure { ok := 1, lastAcc := acc }
    | .cons _ _ => logPure { ok := 0, lastAcc := extZero }
  | .cons h hrest =>
    match proofs with
    | .nil => logPure { ok := 0, lastAcc := extZero }
    | .cons p prest =>
      logBind (verifyShardWithFloorGWithLog G enforceFloor sys h shard p input lch fch z0
          (nextPins pinned)) fun r =>
        if r.ok == 0 then logPure { ok := 0, lastAcc := extZero }
        else verifyShardsWithFloorGWithLog G enforceFloor sys hrest prest (restPins pinned)
          (shard + 1) input lch fch z0 (extAdd acc r.lastAcc)
termination_by structural headers

/-- Query-logging variant of `CompressWrapPureG.verifyShardsG`. -/
def verifyShardsGWithLog (G : ByteOracleFn) (sys : SysKey) (headers : StarkWire.ShardHeaderList)
    (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) (input : ByteList)
    (lch fch z0 acc : ExtGl) : VerifyShardOut × OracleTrace :=
  verifyShardsWithFloorGWithLog G 1 sys headers proofs pinned shard input lch fch z0 acc

/-- Query-logging variant of `CompressWrapPureG.verifyBatchWithFloorG`. -/
def verifyBatchWithFloorGWithLog (G : ByteOracleFn) (enforceFloor : Nat) (sys : SysKey)
    (batch : StarkWire.BatchProof) : VerifyBatchOut × OracleTrace :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
  let numShards := shardHeaderListLen batch.headers
  if numShards == 0 || numShards > 65536 then logPure bad
  else if shardProofListLen batch.proofs != numShards then logPure bad
  else if lookupsCountOk sys.circuits == 0 then logPure bad
  else if circuitCallPullsOk sys.circuits == 0 then logPure bad
  else if batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 == 0 then logPure bad
  else if rowBudgetOkWithFloor enforceFloor sys batch.headers == 0 then logPure bad
  else if assertClosurePairs batch.messages u64Zero u64Zero 0 == 0 then logPure bad
  else if assertNoForbiddenMemseg sys.circuits == 0 then logPure bad
  else
    let romWidths := systemRomWidths sys.circuits
    let cw := assertClosureWidthsLoop batch.messages romWidths 0
    if cw.fst == 0 || cw.snd > numShards * natListLen romWidths then logPure bad
    else if assertUnsegmentedRomShardsOk sys.circuits batch.headers == 0 then logPure bad
    else
      logBind (batchChallengesGWithLog G sys batch.headers batch.messages batch.pinned) fun bch =>
        if bch.ok == 0 then logPure bad
        else
          let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
          if mAcc.ok == 0 then logPure bad
          else
            logMap (fun total =>
              if total.ok == 0 || extIsZero total.lastAcc == 0 then bad
              else { ok := 1, claims := batchClaims batch.headers })
              (verifyShardsWithFloorGWithLog G enforceFloor sys batch.headers batch.proofs
                batch.pinned 0 bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc)

/-- Query-logging variant of `CompressWrapPureG.verifyBatchG`. -/
def verifyBatchGWithLog (G : ByteOracleFn) (sys : SysKey) (batch : StarkWire.BatchProof) :
    VerifyBatchOut × OracleTrace :=
  verifyBatchWithFloorGWithLog G 1 sys batch

/-- Query-logging variant of `CompressWrapPureG.verifyRootBytesWithFloorG`. -/
def verifyRootBytesWithFloorGWithLog (G : ByteOracleFn) (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat × OracleTrace :=
  if r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 ||
     r4 != 0 || r5 != 0 || r6 != 0 || r7 != 0 then logPure 0
  else
    let stmt := computeStatementDigest keyBytes claimsBytes
    if stmt.w0 != s0 || stmt.w1 != s1 || stmt.w2 != s2 || stmt.w3 != s3 ||
       stmt.w4 != s4 || stmt.w5 != s5 || stmt.w6 != s6 || stmt.w7 != s7 then logPure 0
    else
      let pSys := readSystem keyBytes
      if pSys.ok == 0 then logPure 0
      else
        let pClaims := readClaims claimsBytes
        if pClaims.ok == 0 then logPure 0
        else
          let pBatch := readBatchProof pSys.val.params.pinning proofBytes
          if pBatch.ok == 0 then logPure 0
          else
            logMap (fun vb => if vb.ok == 0 then 0 else assertSameClaims vb.claims pClaims.val)
              (verifyBatchWithFloorGWithLog G enforceFloor pSys.val pBatch.val)

/-- Query-logging variant of `CompressWrapPureG.verifyRootBytesG`. -/
def verifyRootBytesGWithLog (G : ByteOracleFn)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat × OracleTrace :=
  verifyRootBytesWithFloorGWithLog G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
    keyBytes claimsBytes proofBytes

/-- Query-logging variant of `CompressWrapPureG.verifyBatchBytesCoreG`. -/
def verifyBatchBytesCoreGWithLog (G : ByteOracleFn) (enforceFloor : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat × OracleTrace :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then logPure 0
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then logPure 0
    else
      let pBatch := readBatchProof pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then logPure 0
      else
        logMap (fun vb => if vb.ok == 0 then 0 else assertSameClaims vb.claims pClaims.val)
          (verifyBatchWithFloorGWithLog G enforceFloor pSys.val pBatch.val)

/-- Query-logging variant of `CompressWrapPureG.verifyMultiStarkProofWithFloorG`. -/
def verifyMultiStarkProofWithFloorGWithLog (G : ByteOracleFn) (enforceFloor : Nat)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat × OracleTrace :=
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0 then logPure 0
  else if digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0 then
    logPure 0
  else verifyBatchBytesCoreGWithLog G enforceFloor sysBytes claimsBytes proofBytes

/-- Query-logging variant of `CompressWrapPureG.verifyMultiStarkProofPureG`. -/
def verifyMultiStarkProofPureGWithLog (G : ByteOracleFn)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat × OracleTrace :=
  verifyMultiStarkProofWithFloorGWithLog G 1 systemDigest claimsDigest sysBytes claimsBytes proofBytes

/-- Query-logging variant of `CompressWrapPureG.aggrVerifyChildBytesG`. -/
def aggrVerifyChildBytesGWithLog (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat × OracleTrace :=
  let expected := if kind == 0 then ixvmVkDigest else selfVkDigest
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) expected == 0 then logPure 0
  else verifyBatchBytesCoreGWithLog G 1 sysBytes claimsBytes proofBytes

theorem batchChallengesGWithLog_tracksV6 (sys : SysKey) (headers : StarkWire.ShardHeaderList)
    (messages : BatchMessageList) (pinned : OpenedRound) :
    TracksV6Queries (fun G => batchChallengesG G sys headers messages pinned)
      (fun G => batchChallengesGWithLog G sys headers messages pinned) := by
  unfold batchChallengesG batchChallengesGWithLog
  refine ofRev ?_ fun _ => rfl
  dsimp only
  refine rIteBool (fun _ => rIteBoolPure (rLift (pinnedFiatShamirGWithLog_tracksV6 _ _ _ _ _)))
    fun _ => ?_
  cases pinned with
  | cons _ _ => exact rPure _
  | nil => exact rMap _ (batchFiatShamirGWithLog_tracksV6 _ _ _ _)

theorem batchChallengesGWithLog_tracks (sys : SysKey) (headers : StarkWire.ShardHeaderList)
    (messages : BatchMessageList) (pinned : OpenedRound) :
    TracksQueries (fun G => batchChallengesG G sys headers messages pinned)
      (fun G => batchChallengesGWithLog G sys headers messages pinned) :=
  (batchChallengesGWithLog_tracksV6 sys headers messages pinned).tracks

theorem batchChallengesGWithLog_allV6Batch (G : ByteOracleFn) (sys : SysKey)
    (headers : StarkWire.ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    AllV6BatchQueries (batchChallengesGWithLog G sys headers messages pinned).2 :=
  (batchChallengesGWithLog_tracksV6 sys headers messages pinned).allV6 G

theorem verifyShardWithFloorGWithLog_tracksV6 (enforceFloor : Nat) (sys : SysKey)
    (header : StarkWire.ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    TracksV6Queries
      (fun G => verifyShardWithFloorG G enforceFloor sys header shard proof input lch fch z0 pins)
      (fun G => verifyShardWithFloorGWithLog G enforceFloor sys header shard proof input lch fch
        z0 pins) := by
  unfold verifyShardWithFloorG verifyShardWithFloorGWithLog
  apply ofRev
  · dsimp only
    iterate 18 apply rIteBoolPure
    apply rBind (shardFiatShamirGWithLog_tracksV6 _ _ _ _ _); intro _
    iterate 4 apply rIteBoolPure
    exact rMap _ (pcsFriVerifyGWithLog_tracksV6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  · intro _; rfl

theorem verifyShardWithFloorGWithLog_tracks (enforceFloor : Nat) (sys : SysKey)
    (header : StarkWire.ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    TracksQueries
      (fun G => verifyShardWithFloorG G enforceFloor sys header shard proof input lch fch z0 pins)
      (fun G => verifyShardWithFloorGWithLog G enforceFloor sys header shard proof input lch fch
        z0 pins) :=
  (verifyShardWithFloorGWithLog_tracksV6 enforceFloor sys header shard proof input lch fch z0
    pins).tracks

theorem verifyShardWithFloorGWithLog_allV6Batch (G : ByteOracleFn) (enforceFloor : Nat)
    (sys : SysKey) (header : StarkWire.ShardHeader) (shard : Nat) (proof : ShardProof)
    (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    AllV6BatchQueries
      (verifyShardWithFloorGWithLog G enforceFloor sys header shard proof input lch fch z0
        pins).2 :=
  (verifyShardWithFloorGWithLog_tracksV6 enforceFloor sys header shard proof input lch fch z0
    pins).allV6 G

theorem verifyShardGWithLog_tracksV6 (sys : SysKey) (header : StarkWire.ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    TracksV6Queries
      (fun G => verifyShardG G sys header shard proof input lch fch z0 pins)
      (fun G => verifyShardGWithLog G sys header shard proof input lch fch z0 pins) :=
  verifyShardWithFloorGWithLog_tracksV6 1 sys header shard proof input lch fch z0 pins

theorem verifyShardsWithFloorGWithLog_tracksV6 (enforceFloor : Nat) (sys : SysKey)
    (headers : StarkWire.ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound)
    (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    TracksV6Queries
      (fun G => verifyShardsWithFloorG G enforceFloor sys headers proofs pinned shard input lch fch
        z0 acc)
      (fun G => verifyShardsWithFloorGWithLog G enforceFloor sys headers proofs pinned shard input
        lch fch z0 acc) := by
  induction headers generalizing proofs pinned shard acc with
  | nil =>
    cases proofs <;> exact TracksV6Queries.pure _
  | cons h hrest ih =>
    cases proofs with
    | nil => exact TracksV6Queries.pure _
    | cons p prest =>
      unfold verifyShardsWithFloorG verifyShardsWithFloorGWithLog
      refine ofRev ?_ fun _ => rfl
      dsimp only
      exact rBind (verifyShardWithFloorGWithLog_tracksV6 enforceFloor sys h shard p input lch fch
          z0 _) fun _ => rIteBoolPure (rLift (ih prest _ (shard + 1) _))

theorem verifyShardsWithFloorGWithLog_tracks (enforceFloor : Nat) (sys : SysKey)
    (headers : StarkWire.ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound)
    (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    TracksQueries
      (fun G => verifyShardsWithFloorG G enforceFloor sys headers proofs pinned shard input lch fch
        z0 acc)
      (fun G => verifyShardsWithFloorGWithLog G enforceFloor sys headers proofs pinned shard input
        lch fch z0 acc) :=
  (verifyShardsWithFloorGWithLog_tracksV6 enforceFloor sys headers proofs pinned shard input lch fch
    z0 acc).tracks

theorem verifyShardsWithFloorGWithLog_allV6Batch (G : ByteOracleFn) (enforceFloor : Nat)
    (sys : SysKey) (headers : StarkWire.ShardHeaderList) (proofs : ShardProofList)
    (pinned : OpenedRound) (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    AllV6BatchQueries
      (verifyShardsWithFloorGWithLog G enforceFloor sys headers proofs pinned shard input lch fch z0
        acc).2 :=
  (verifyShardsWithFloorGWithLog_tracksV6 enforceFloor sys headers proofs pinned shard input lch fch
    z0 acc).allV6 G

theorem verifyShardsGWithLog_tracksV6 (sys : SysKey) (headers : StarkWire.ShardHeaderList)
    (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) (input : ByteList)
    (lch fch z0 acc : ExtGl) :
    TracksV6Queries
      (fun G => verifyShardsG G sys headers proofs pinned shard input lch fch z0 acc)
      (fun G => verifyShardsGWithLog G sys headers proofs pinned shard input lch fch z0 acc) :=
  verifyShardsWithFloorGWithLog_tracksV6 1 sys headers proofs pinned shard input lch fch z0 acc

theorem verifyBatchWithFloorGWithLog_tracksV6 (enforceFloor : Nat) (sys : SysKey)
    (batch : StarkWire.BatchProof) :
    TracksV6Queries (fun G => verifyBatchWithFloorG G enforceFloor sys batch)
      (fun G => verifyBatchWithFloorGWithLog G enforceFloor sys batch) := by
  unfold verifyBatchWithFloorG verifyBatchWithFloorGWithLog
  apply ofRev
  · dsimp only
    iterate 10 apply rIteBoolPure
    apply rBind (batchChallengesGWithLog_tracksV6 _ _ _ _); intro _
    iterate 2 apply rIteBoolPure
    exact rMap _ (verifyShardsWithFloorGWithLog_tracksV6 _ _ _ _ _ _ _ _ _ _ _)
  · intro _; rfl

theorem verifyBatchWithFloorGWithLog_tracks (enforceFloor : Nat) (sys : SysKey)
    (batch : StarkWire.BatchProof) :
    TracksQueries (fun G => verifyBatchWithFloorG G enforceFloor sys batch)
      (fun G => verifyBatchWithFloorGWithLog G enforceFloor sys batch) :=
  (verifyBatchWithFloorGWithLog_tracksV6 enforceFloor sys batch).tracks

theorem verifyBatchWithFloorGWithLog_allV6Batch (G : ByteOracleFn) (enforceFloor : Nat)
    (sys : SysKey) (batch : StarkWire.BatchProof) :
    AllV6BatchQueries (verifyBatchWithFloorGWithLog G enforceFloor sys batch).2 :=
  (verifyBatchWithFloorGWithLog_tracksV6 enforceFloor sys batch).allV6 G

theorem verifyBatchGWithLog_tracksV6 (sys : SysKey) (batch : StarkWire.BatchProof) :
    TracksV6Queries (fun G => verifyBatchG G sys batch)
      (fun G => verifyBatchGWithLog G sys batch) :=
  verifyBatchWithFloorGWithLog_tracksV6 1 sys batch

theorem verifyBatchGWithLog_tracks (sys : SysKey) (batch : StarkWire.BatchProof) :
    TracksQueries (fun G => verifyBatchG G sys batch)
      (fun G => verifyBatchGWithLog G sys batch) :=
  (verifyBatchGWithLog_tracksV6 sys batch).tracks

theorem verifyRootBytesWithFloorGWithLog_tracksV6 (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    TracksV6Queries
      (fun G => verifyRootBytesWithFloorG G enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
        s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes)
      (fun G => verifyRootBytesWithFloorGWithLog G enforceFloor r0 r1 r2 r3 r4 r5 r6 r7
        s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes) := by
  unfold verifyRootBytesWithFloorG verifyRootBytesWithFloorGWithLog
  apply ofRev
  · dsimp only
    iterate 5 apply rIteBoolPure
    exact rMap _ (verifyBatchWithFloorGWithLog_tracksV6 enforceFloor _ _)
  · intro _; rfl

theorem verifyRootBytesGWithLog_tracksV6
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    TracksV6Queries
      (fun G => verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7
        s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes)
      (fun G => verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
        s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes) :=
  verifyRootBytesWithFloorGWithLog_tracksV6 1 r0 r1 r2 r3 r4 r5 r6 r7
    s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes

theorem verifyBatchBytesCoreGWithLog_tracksV6 (enforceFloor : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    TracksV6Queries
      (fun G => verifyBatchBytesCoreG G enforceFloor keyBytes claimsBytes proofBytes)
      (fun G => verifyBatchBytesCoreGWithLog G enforceFloor keyBytes claimsBytes proofBytes) := by
  unfold verifyBatchBytesCoreG verifyBatchBytesCoreGWithLog
  apply ofRev
  · dsimp only
    iterate 3 apply rIteBoolPure
    exact rMap _ (verifyBatchWithFloorGWithLog_tracksV6 enforceFloor _ _)
  · intro _; rfl

theorem verifyBatchBytesCoreGWithLog_tracks (enforceFloor : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    TracksQueries
      (fun G => verifyBatchBytesCoreG G enforceFloor keyBytes claimsBytes proofBytes)
      (fun G => verifyBatchBytesCoreGWithLog G enforceFloor keyBytes claimsBytes proofBytes) :=
  (verifyBatchBytesCoreGWithLog_tracksV6 enforceFloor keyBytes claimsBytes proofBytes).tracks

theorem verifyBatchBytesCoreGWithLog_allV6Batch (G : ByteOracleFn) (enforceFloor : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    AllV6BatchQueries (verifyBatchBytesCoreGWithLog G enforceFloor keyBytes claimsBytes proofBytes).2 :=
  (verifyBatchBytesCoreGWithLog_tracksV6 enforceFloor keyBytes claimsBytes proofBytes).allV6 G

theorem verifyMultiStarkProofWithFloorGWithLog_tracksV6 (enforceFloor : Nat)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    TracksV6Queries
      (fun G => verifyMultiStarkProofWithFloorG G enforceFloor systemDigest claimsDigest
        sysBytes claimsBytes proofBytes)
      (fun G => verifyMultiStarkProofWithFloorGWithLog G enforceFloor systemDigest claimsDigest
        sysBytes claimsBytes proofBytes) := by
  unfold verifyMultiStarkProofWithFloorG verifyMultiStarkProofWithFloorGWithLog
  refine ofRev ?_ fun _ => rfl
  iterate 2 (refine rIteBoolPure ?_)
  exact rLift (verifyBatchBytesCoreGWithLog_tracksV6 enforceFloor sysBytes claimsBytes proofBytes)

theorem verifyMultiStarkProofPureGWithLog_tracksV6
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    TracksV6Queries
      (fun G => verifyMultiStarkProofPureG G systemDigest claimsDigest
        sysBytes claimsBytes proofBytes)
      (fun G => verifyMultiStarkProofPureGWithLog G systemDigest claimsDigest
        sysBytes claimsBytes proofBytes) :=
  verifyMultiStarkProofWithFloorGWithLog_tracksV6 1 systemDigest claimsDigest
    sysBytes claimsBytes proofBytes

theorem aggrVerifyChildBytesGWithLog_tracksV6 (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    TracksV6Queries
      (fun G => aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes)
      (fun G => aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes) := by
  unfold aggrVerifyChildBytesG aggrVerifyChildBytesGWithLog
  refine ofRev ?_ fun _ => rfl
  dsimp only
  exact rIteBoolPure (rLift (verifyBatchBytesCoreGWithLog_tracksV6 1 sysBytes claimsBytes proofBytes))

theorem aggrVerifyChildBytesGWithLog_tracks (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    TracksQueries
      (fun G => aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes)
      (fun G => aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes) :=
  (aggrVerifyChildBytesGWithLog_tracksV6 kind ixvmVkDigest selfVkDigest
    sysBytes claimsBytes proofBytes).tracks

theorem aggrVerifyChildBytesGWithLog_allV6Batch (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    AllV6BatchQueries
      (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes).2 :=
  (aggrVerifyChildBytesGWithLog_tracksV6 kind ixvmVkDigest selfVkDigest
    sysBytes claimsBytes proofBytes).allV6 G

/-- Child-verifier log-completeness scaffold: if the trace produced by
`aggrVerifyChildBytesGWithLog` is logged in `l` and covers every query of
`pinnedBatchCheckWeakQueries P key sys G pb`, and `P.pinnedBatchCheckWeakOf key sys G pb = true`,
then `pinnedBatchCheckWeakM` accepts `pb` from `l` without making fresh queries. -/
theorem pinnedBatchCheckWeakM_complete_of_aggrChildTrace
    {P : Cryptix.CertiFRI.Stark.Profile} {key : Cryptix.CertiFRI.P3.Wire.Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {G : ByteOracleFn}
    {l : Log ByteAns} {pb : Cryptix.CertiFRI.P3.Wire.PinnedBatch}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    {sysBytes claimsBytes proofBytes : ByteList}
    (hlogged : CallsLogged
      (oracleTraceToLog (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes).2) l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P key sys G pb,
      ∃ d : Digest, (x, d) ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes).2)
    (hacc : P.pinnedBatchCheckWeakOf key sys G pb = true) :
    Outcome (pinnedBatchCheckWeakM P key sys pb) l true l :=
  pinnedBatchCheckWeakM_complete_of_trace
    ((aggrVerifyChildBytesGWithLog_tracks kind ixvmVkDigest selfVkDigest
      sysBytes claimsBytes proofBytes).consistent G)
    hlogged hcov hacc

/-! ## Section 9: Axiom Audits -/

/-- info: 'CallsLogBase.traceConsistent_iff_oracleConsistent_and_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBase.traceConsistent_iff_oracleConsistent_and_functional

/-- info: 'CallsLogBase.dlookup_oracleTraceToLog_eq_of_same_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBase.dlookup_oracleTraceToLog_eq_of_same_keys

/-- info: 'CallsLogBase.verifyBatchWithFloorGWithLog_tracksV6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBase.verifyBatchWithFloorGWithLog_tracksV6

/-- info: 'CallsLogBase.aggrVerifyChildBytesGWithLog_tracksV6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBase.aggrVerifyChildBytesGWithLog_tracksV6

/-- info: 'CallsLogBase.pinnedBatchCheckWeakM_complete_of_aggrChildTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CallsLogBase.pinnedBatchCheckWeakM_complete_of_aggrChildTrace

end CallsLogBase
