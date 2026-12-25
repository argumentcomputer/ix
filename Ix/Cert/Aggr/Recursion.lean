import CryptixProofs.CertiFRI.Theory.Oracle.Prob
import CryptixProofs.CertiFRI.Theory.Oracle.Replay

set_option autoImplicit false

/-! # Verifiers and experiments in the random-oracle model (`Ix.Cert.Aggr.Recursion`)

A recursive proof system verifies, inside the circuit of a parent proof, the proofs of its
children. A random-oracle soundness theorem for the verifier does not transfer through such a
circuit: the verifier queries an oracle, the circuit evaluates a concrete hash function. This file
sets up the model of `Cryptix.CertiFRI.Oracle` in which the root proof is analysed; the children are
covered by the recursive-composition assumption of `Ix.Cert.Aggr.RecursionPcd`.

## The model

* `RomVerifier`: a verifier with its verdict against every oracle and an oracle computation of
  that verdict with at most `queries` queries (the shape of CertiFRI's `ComputesByteVerifier`).
* `experiment V adv out`: the adversary runs, outputs a node `out a` (a statement and a proof),
  and the verifier runs on it against the same lazily sampled oracle (CertiFRI's
  `byteExperiment`).
* `KnowledgeSound V Good κ`: for every adversary with at most `Q` queries, the probability that
  the verifier accepts while the witness a straight-line extractor reads off the final log is
  not valid (`¬ Good l n`) is at most `κ Q`. This is the statement shape of CertiFRI's
  knowledge-soundness theorems (`ExtractedValidBytesField` for `Good`).
* `RecSystem`: the verifier, the validity `Good` of the extracted witness, the child nodes the
  extracted witness carries (`children`), and for each child the hash evaluations the circuit
  used to verify it (`calls`), as a table of query/answer pairs.
* `nodeAt`: the node at a path of child indices in the tree extracted from a log.

`logged` is a run that returns its own log, so that a reduction can run the adversary and the
verifier and then read a node off the log, as a straight-line extractor does;
`prob_le_experiment_logged` bounds an event of the root experiment by an event of an experiment
whose output is that node.

## A refuted shape

`InCircuitHashesAreOracleQueries R δ` asks that the hash evaluations a valid witness's circuit
used to verify its children be, outside an event of probability `δ Q`, the answers the oracle gave
in the experiment. A circuit that evaluates a fixed hash computes these values without querying
the oracle, so the shape fails: `not_inCircuitHashesAreOracleQueries` exhibits an accepted node
with a valid witness whose circuit table holds an evaluation the oracle never answered, which
forces `δ 0 ≥ 1`.
-/

namespace Ix.Cert.Aggr.Recursion

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

variable {X : Type} {Y : X → Type} [DecidableEq X]

/-! ## Runs that return their own log -/

section Logged

variable {α : Type}

/-- `logged c t` runs `c` from the log `t` and returns its result with the log of the run: a
query found in `t` is answered from `t` without asking the oracle, a fresh query is asked and
its answer appended. Started from the log of the experiment, it returns that log
(`outcome_logged`), and its result has the distribution of `c` (`prob_logged`). -/
def logged : OracleComp Y α → Log Y → OracleComp Y (α × Log Y)
  | .pure a, t => .pure (a, t)
  | .queryBind x k, t =>
    match t.dlookup x with
    | some y => logged (k y) t
    | none => .queryBind x fun y => logged (k y) (t ++ [⟨x, y⟩])

/-- A logged run makes at most the queries of the run. -/
theorem queryBound_logged {c : OracleComp Y α} {n : ℕ} (hc : c.QueryBound n) (t : Log Y) :
    (logged c t).QueryBound n := by
  induction c generalizing t n with
  | pure a => trivial
  | queryBind x k ih =>
    cases n with
    | zero => exact absurd hc (queryBound_queryBind_zero x k)
    | succ n =>
      cases hx : t.dlookup x with
      | some y =>
        simp only [logged, hx]
        exact (ih y (hc y) t).mono (Nat.le_succ n)
      | none =>
        simp only [logged, hx]
        exact (queryBound_queryBind_succ _ _ _).mpr fun y => ih y (hc y) _

/-- An outcome of a logged run started from `t` returns its final log, and its result is an
outcome of the run. -/
theorem outcome_logged {c : OracleComp Y α} {t l : Log Y} {r : α × Log Y}
    (h : Outcome (logged c t) t r l) : r.2 = l ∧ Outcome c t r.1 l := by
  induction c generalizing t with
  | pure a =>
    simp only [logged, outcome_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | queryBind x k ih =>
    cases hx : t.dlookup x with
    | some y =>
      simp only [logged, hx] at h
      exact (ih y h).imp_right fun h' => (outcome_queryBind_of_lookup hx k _ _).mpr h'
    | none =>
      simp only [logged, hx] at h
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx _ _ _).mp h
      exact (ih y hy).imp_right fun h' => (outcome_queryBind_of_fresh hx k _ _).mpr ⟨y, h'⟩

variable [∀ x, Fintype (Y x)]

/-- A logged run has the distribution of the run. -/
theorem prob_logged (E : α → Log Y → Prop) (c : OracleComp Y α) (t : Log Y) :
    prob (fun r l => E r.1 l) (logged c t) t = prob E c t := by
  induction c generalizing t with
  | pure a => rfl
  | queryBind x k ih =>
    cases hx : t.dlookup x with
    | some y =>
      simp only [logged, hx]
      rw [ih, prob_queryBind_of_lookup hx]
    | none =>
      simp only [logged, hx]
      rw [prob_queryBind_of_fresh hx, prob_queryBind_of_fresh hx]
      simp only [ih]

/-- An event is at most the expectation of a nonnegative function that is at least one on the
outcomes where the event holds. -/
theorem prob_le_expect_of_outcome {P : α → Log Y → Prop} {f : α → Log Y → ℝ}
    {c : OracleComp Y α} {l : Log Y}
    (h0 : ∀ a l', Outcome c l a l' → 0 ≤ f a l')
    (h1 : ∀ a l', Outcome c l a l' → P a l' → 1 ≤ f a l') : prob P c l ≤ expect f c l := by
  unfold prob
  refine expect_mono_of_outcome fun a l' ha => ?_
  split
  · next hP => exact h1 a l' ha hP
  · exact h0 a l' ha

end Logged

/-! ## Runs that add nothing to the log -/

section Stays

variable {α : Type}

/-- A run that can end with the log it started from makes no fresh query, so it has no other
outcome. -/
theorem outcome_eq_of_stays {c : OracleComp Y α} {l l' : Log Y} {a a' : α}
    (h : Outcome c l a l) (h' : Outcome c l a' l') : a' = a ∧ l' = l := by
  induction c with
  | pure b => exact ⟨h'.1.trans h.1.symm, h'.2⟩
  | queryBind x k ih =>
    cases hx : l.dlookup x with
    | some y =>
      exact ih y ((outcome_queryBind_of_lookup hx k a l).mp h)
        ((outcome_queryBind_of_lookup hx k a' l').mp h')
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a l).mp h
      have := hy.prefix.length_le
      rw [List.length_append, List.length_singleton] at this
      omega

/-- Every answer of the table `T` is the answer the log `l` holds for that query. -/
def CallsLogged (T l : Log Y) : Prop :=
  ∀ x y, T.dlookup x = some y → l.dlookup x = some y

end Stays

/-! ## Verifiers, experiments and knowledge soundness -/

/-- A verifier in the random-oracle model: its verdict against every oracle, computed by an
oracle computation with at most `queries` queries on every path. -/
structure RomVerifier (Y : X → Type) (Node : Type) where
  /-- The verdict on a node against the oracle `G`. -/
  verdict : (∀ x, Y x) → Node → Bool
  /-- The verifier as an oracle computation. -/
  verifyM : Node → OracleComp Y Bool
  /-- The query bound of the verifier. -/
  queries : ℕ
  /-- Against every oracle, the computation returns the verdict. -/
  run_eq : ∀ n G, (verifyM n).run G = verdict G n
  /-- The computation makes at most `queries` queries. -/
  queryBound : ∀ n, (verifyM n).QueryBound queries

variable {Node : Type}

/-- The adversary runs and outputs the node `out a`; the verifier then runs on it against the
same oracle. -/
def experiment (V : RomVerifier Y Node) {A : Type} (adv : OracleComp Y A) (out : A → Node) :
    OracleComp Y (A × Bool) :=
  adv.bind fun a => (V.verifyM (out a)).bind fun b => .pure (a, b)

omit [DecidableEq X] in
/-- The experiment makes at most the adversary's queries and the verifier's. -/
theorem queryBound_experiment (V : RomVerifier Y Node) {A : Type} {adv : OracleComp Y A} {Q : ℕ}
    (hQ : adv.QueryBound Q) (out : A → Node) :
    (experiment V adv out).QueryBound (Q + V.queries) :=
  hQ.bind fun a => by
    simpa using (V.queryBound (out a)).bind (m := 0) fun b => queryBound_pure (a, b) 0

/-- The verifier accepts the node `n` against an oracle that agrees with the log `l`. -/
def Accepts (V : RomVerifier Y Node) (l : Log Y) (n : Node) : Prop :=
  ∃ G : ∀ x, Y x, (∀ x y, l.dlookup x = some y → G x = y) ∧ V.verdict G n = true

/-- A run of the verifier that accepts and ends with the log `l` is an acceptance against an
oracle agreeing with `l`. -/
theorem accepts_of_outcome [∀ x, Nonempty (Y x)] {V : RomVerifier Y Node} {l₀ l : Log Y}
    {n : Node} (h : Outcome (V.verifyM n) l₀ true l) : Accepts V l n :=
  ⟨l.toFun fun _ => Classical.choice inferInstance, fun _ _ hxy => Log.toFun_of_dlookup _ hxy,
    (V.run_eq n _).symm.trans (h.run_toFun _)⟩

variable [∀ x, Fintype (Y x)]

/-- **Knowledge soundness with a straight-line extractor**: for every adversary with at most `Q`
queries and every output map, the probability that the verifier accepts the output while the
witness read off the final log is not valid (`¬ Good l n`) is at most `κ Q`. `Good l n` is the
validity of the extractor's witness for `n` from the log `l`. -/
def KnowledgeSound (V : RomVerifier Y Node) (Good : Log Y → Node → Prop) (κ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : OracleComp Y A) (Q : ℕ), adv.QueryBound Q → ∀ out : A → Node,
    prob (fun r l => Accepts V l (out r.1) ∧ ¬ Good l (out r.1)) (experiment V adv out) [] ≤ κ Q

/-! ## Recursive systems -/

/-- A recursive proof system: a verifier, the validity of the witness extracted from a log for a
node, the child nodes that witness carries, and, for each child, the hash evaluations the circuit
used to verify it, as a table of queries and answers. -/
structure RecSystem (Y : X → Type) (Node : Type) where
  /-- The verifier of every node. -/
  verifier : RomVerifier Y Node
  /-- The witness extracted from the log for the node is valid. -/
  Good : Log Y → Node → Prop
  /-- The children carried by the witness extracted from the log for the node. -/
  children : Log Y → Node → List Node
  /-- The hash evaluations the circuit of the node used to verify the child. -/
  calls : Log Y → Node → Node → Log Y

/-- **A refuted shape: the circuit's hash evaluations as oracle queries.** For every adversary
with at most `Q` queries and every output map, the probability that the verifier accepts the
output, its extracted witness is valid, and some hash evaluation its circuit used to verify a
child is not the answer the oracle gave in the experiment (`¬ CallsLogged`) is at most `δ Q`.

The shape fails for a circuit that evaluates a fixed hash function. The circuit computes its
table entries itself, so the experiment need not query the oracle at them, and an accepted node
with a valid witness whose table holds an unqueried entry makes the event certain
(`not_inCircuitHashesAreOracleQueries`: `δ 0 ≥ 1`). For the deployed aggregation circuit, which
computes keyed BLAKE3, an honest prover produces such tables with no oracle query at all. -/
def InCircuitHashesAreOracleQueries (R : RecSystem Y Node) (δ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : OracleComp Y A) (Q : ℕ), adv.QueryBound Q → ∀ out : A → Node,
    prob (fun r l => Accepts R.verifier l (out r.1) ∧ R.Good l (out r.1) ∧
        ∃ c ∈ R.children l (out r.1), ¬ CallsLogged (R.calls l (out r.1) c) l)
      (experiment R.verifier adv out) [] ≤ δ Q

/-! ## The extracted tree -/

/-- The node at the path `p` of child indices below `n`, in the tree extracted from `l`. -/
def nodeAt (children : Log Y → Node → List Node) (l : Log Y) : Node → List ℕ → Option Node
  | n, [] => some n
  | n, i :: p =>
    match (children l n)[i]? with
    | some c => nodeAt children l c p
    | none => none

/-- The union bound over a list of events. -/
theorem prob_exists_mem_le [∀ x, Nonempty (Y x)] {α β : Type} (E : β → α → Log Y → Prop)
    (c : OracleComp Y α)
    (l : Log Y) : ∀ P : List β,
      prob (fun a l' => ∃ q ∈ P, E q a l') c l ≤ (P.map fun q => prob (E q) c l).sum
  | [] => by
    rw [List.map_nil, List.sum_nil]
    exact (prob_mono (fun _ _ h => by simp at h) c l).trans_eq (prob_false c l)
  | q :: P => by
    calc prob (fun a l' => ∃ q' ∈ q :: P, E q' a l') c l
        ≤ prob (fun a l' => E q a l' ∨ ∃ q' ∈ P, E q' a l') c l :=
          prob_mono (fun a l' h => by
            obtain ⟨q', hq', hE⟩ := h
            rcases List.mem_cons.mp hq' with rfl | hq'
            · exact Or.inl hE
            · exact Or.inr ⟨q', hq', hE⟩) c l
      _ ≤ prob (E q) c l + prob (fun a l' => ∃ q' ∈ P, E q' a l') c l := prob_or_le _ _ c l
      _ ≤ ((q :: P).map fun q => prob (E q) c l).sum := by
          rw [List.map_cons, List.sum_cons]
          exact add_le_add le_rfl (prob_exists_mem_le E c l P)

/-! ## The reduction: reading a node off the experiment's log -/

variable [∀ x, Nonempty (Y x)]

/-- **A straight-line reduction.** Let `Ev` be an event of a computation `E₀` that, on every
outcome, makes the verifier accept the node `pick b l` read off the final log without a fresh
query, with `F` holding of it. Then `Ev` is at most the event that the verifier accepts and `F`
holds in the experiment whose adversary is `E₀` run with its log, outputting `pick b l`. -/
theorem prob_le_experiment_logged (V : RomVerifier Y Node) {B : Type} (E₀ : OracleComp Y B)
    (pick : B → Log Y → Node) (F : Log Y → Node → Prop) (Ev : B → Log Y → Prop)
    (hEv : ∀ b l, Outcome E₀ [] b l → Ev b l →
      Outcome (V.verifyM (pick b l)) l true l ∧ F l (pick b l)) :
    prob Ev E₀ [] ≤
      prob (fun r l => Accepts V l (pick r.1.1 r.1.2) ∧ F l (pick r.1.1 r.1.2))
        (experiment V (logged E₀ []) fun r => pick r.1 r.2) [] := by
  rw [← prob_logged Ev E₀ [], experiment, prob_bind]
  refine prob_le_expect_of_outcome (fun _ _ _ => prob_nonneg _ _ _) ?_
  rintro ⟨b₀, t⟩ l hr hE
  obtain ⟨ht, hout⟩ := outcome_logged hr
  simp only at ht hout
  subst ht
  obtain ⟨hacc, hF⟩ := hEv b₀ t hout hE
  refine (prob_eq_one_of_outcome fun s l'' hs => ?_).ge
  obtain ⟨v, l', hv, hpure⟩ := outcome_bind.mp hs
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨rfl, rfl⟩ := outcome_eq_of_stays hacc hv
  exact ⟨accepts_of_outcome hacc, hF⟩

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- An accepting root verification is replayed from the final log of the experiment without a
fresh query. -/
theorem root_stays {V : RomVerifier Y Node} {A : Type} {adv : OracleComp Y A} {root : A → Node}
    {r : A × Bool} {l : Log Y} (hr : Outcome (experiment V adv root) [] r l) (hacc : r.2 = true) :
    Outcome (V.verifyM (root r.1)) l true l := by
  obtain ⟨a, l₁, -, h₁⟩ := outcome_bind.mp hr
  obtain ⟨v, l₂, hv, hpure⟩ := outcome_bind.mp h₁
  obtain ⟨rfl, rfl⟩ := hpure
  simp only at hacc
  subst hacc
  exact hv.replay (List.prefix_refl _)

/-! ## Controls -/

section Controls

/-- One query, answered by a bit. -/
abbrev BitAns : Unit → Type := fun _ => Bool

/-- The verifier that accepts every node without a query. -/
def acceptAll (Node : Type) : RomVerifier BitAns Node where
  verdict _ _ := true
  verifyM _ := .pure true
  queries := 0
  run_eq _ _ := rfl
  queryBound _ := trivial

/-- The circuit verifies its one child with the evaluation `() ↦ true`, which the experiment
never asks the oracle for. -/
def unloggedCall : RecSystem BitAns Unit where
  verifier := acceptAll Unit
  Good _ _ := True
  children _ _ := [()]
  calls _ _ _ := [⟨(), true⟩]

/-- **Negative result: `InCircuitHashesAreOracleQueries` fails as soon as a circuit table holds a
value the oracle was not asked for.** For `unloggedCall`, whose circuit verifies its one child
with the evaluation `() ↦ true`, the adversary that outputs the root without a query has, with
probability one, an accepted node with a valid witness whose table entry is absent from the log.
So every error `δ` for which the shape holds has `δ 0 ≥ 1`. -/
theorem not_inCircuitHashesAreOracleQueries {δ : ℕ → ℝ}
    (h : InCircuitHashesAreOracleQueries unloggedCall δ) : 1 ≤ δ 0 := by
  have hb := h Unit (.pure ()) 0 trivial id
  rwa [prob_eq_one_of_outcome] at hb
  intro r l hr
  obtain ⟨rfl, rfl⟩ := hr
  refine ⟨⟨fun _ => true, fun _ _ hxy => by simp at hxy, rfl⟩, trivial, (),
    by simp [unloggedCall], fun hT => ?_⟩
  have := hT () true (by simp [unloggedCall])
  simp at this

end Controls

/-! ## The relativized-oracle recursion model (R24)

In the idealized recursive model where the in-circuit child verifier queries the same random oracle
`G` as the root verifier rather than a fixed hash function, every child carried by an accepted
parent with a valid extracted witness has its verification hash table logged in the experiment's
log (`Relativized.logged`) and replays to acceptance from that log without any fresh oracle query
(`Relativized.stays`). Both clauses are guarded by `Accepts R.verifier l n ∧ R.Good l n`, which is
essential when `R.Good` is vacuous on unaccepted nodes (e.g., `twoKeyGood` on nodes outside the
dispatched key families) and still suffices for straight-line log extraction
(`Valid := Accepts ∧ Good`, `children := R.children`). -/

section RelativizedModel

/-- **The relativized-oracle recursion model.** Every child of an accepted node with a valid
extracted witness has all its in-circuit hash calls recorded in the final log (`logged`) and
replays to acceptance under `R.verifier` from that log without any fresh query (`stays`). -/
structure Relativized (R : RecSystem Y Node) : Prop where
  /-- Every hash evaluation the parent's circuit used to verify a child is in the log `l`. -/
  logged : ∀ l n, Accepts R.verifier l n → R.Good l n →
    ∀ c ∈ R.children l n, CallsLogged (R.calls l n c) l
  /-- Every child of an accepted valid parent replays to acceptance from `l` with no fresh
  oracle query. -/
  stays : ∀ l n, Accepts R.verifier l n → R.Good l n →
    ∀ c ∈ R.children l n, Outcome (R.verifier.verifyM c) l true l

omit [∀ x, Fintype (Y x)] in
/-- In a relativized system, every child of an accepted valid node is accepted against an oracle
agreeing with the log. -/
theorem Relativized.accepts_child {R : RecSystem Y Node}
    (hRel : Relativized R) {l : Log Y} {n c : Node}
    (hAcc : Accepts R.verifier l n) (hG : R.Good l n) (hc : c ∈ R.children l n) :
    Accepts R.verifier l c :=
  accepts_of_outcome (hRel.stays l n hAcc hG c hc)

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- Path concatenation for `nodeAt`. -/
theorem nodeAt_append {children : Log Y → Node → List Node} {l : Log Y} :
    ∀ (p q : List ℕ) {n₀ : Node},
      nodeAt children l n₀ (p ++ q) =
        match nodeAt children l n₀ p with
        | some m => nodeAt children l m q
        | none => none
  | [], _, _ => rfl
  | i :: p, q, n₀ => by
    simp only [List.cons_append, nodeAt]
    cases (children l n₀)[i]? with
    | none => rfl
    | some c => exact nodeAt_append p q

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- Splitting a snoc path `q ++ [i]` under `nodeAt`. -/
theorem nodeAt_snoc_mem {children : Log Y → Node → List Node} {l : Log Y}
    {n₀ m : Node} {q : List ℕ} {i : ℕ}
    (h : nodeAt children l n₀ (q ++ [i]) = some m) :
    ∃ m', nodeAt children l n₀ q = some m' ∧ m ∈ children l m' := by
  rw [nodeAt_append] at h
  cases hq : nodeAt children l n₀ q with
  | none => rw [hq] at h; cases h
  | some m' =>
    rw [hq] at h
    simp only [nodeAt] at h
    cases hi : (children l m')[i]? with
    | none => rw [hi] at h; cases h
    | some c =>
      rw [hi] at h
      cases h
      exact ⟨m', rfl, List.mem_of_getElem? hi⟩

/-- Every nonempty list splits as `q ++ [i]`. -/
theorem list_exists_snoc {α : Type} :
    ∀ {p : List α}, p ≠ [] → ∃ (q : List α) (i : α), p = q ++ [i]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨q, i, hq⟩ := list_exists_snoc (p := y :: rest) (by simp)
    exact ⟨x :: q, i, by simp [hq]⟩

/-- All paths of exact length `d` with every child index in `{0, ..., B - 1}`. -/
def allPaths (B : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => (List.range B).flatMap fun i => (allPaths B d).map (i :: ·)

/-- `allPaths B d` has exact length `B ^ d`. -/
theorem length_allPaths (B : ℕ) : ∀ d : ℕ, (allPaths B d).length = B ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [allPaths, List.length_flatMap, List.length_map, length_allPaths B d,
      List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.pow_succ,
      Nat.mul_comm]

/-- Membership in `allPaths B d`: paths of length `d` whose entries are strictly below `B`. -/
theorem mem_allPaths_iff {B : ℕ} :
    ∀ {d : ℕ} {p : List ℕ}, p ∈ allPaths B d ↔ p.length = d ∧ ∀ i ∈ p, i < B
  | 0, p => by
    cases p with
    | nil => simp [allPaths]
    | cons _ _ => simp [allPaths]
  | d + 1, p => by
    cases p with
    | nil => simp [allPaths]
    | cons i q =>
      simp only [allPaths, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨j, hj, r, hr, rfl, rfl⟩
        exact ⟨(mem_allPaths_iff.mp hr).1, hj, (mem_allPaths_iff.mp hr).2⟩
      · rintro ⟨hlen, hi, hq⟩
        exact ⟨i, hi, q, mem_allPaths_iff.mpr ⟨hlen, hq⟩, rfl, rfl⟩

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- If every node has at most `B` children, every reachable path has all indices strictly below `B`. -/
theorem forall_lt_of_nodeAt_some {children : Log Y → Node → List Node} {B : ℕ}
    (hB : ∀ l n, (children l n).length ≤ B) {l : Log Y} :
    ∀ {p : List ℕ} {n₀ m : Node}, nodeAt children l n₀ p = some m → ∀ i ∈ p, i < B
  | [], _, _, _, _, hi => by simp at hi
  | i :: q, n₀, m, hm, j, hj => by
    simp only [nodeAt] at hm
    cases hi : (children l n₀)[i]? with
    | none => rw [hi] at hm; cases hm
    | some c =>
      rw [hi] at hm
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hlt : j < (children l n₀).length := (List.getElem?_eq_some_iff.mp hi).1
        exact Nat.lt_of_lt_of_le hlt (hB l n₀)
      · exact forall_lt_of_nodeAt_some hB hm j hj'

/-- **Negative control (unlogged circuit call refutes `Relativized`).**
`unloggedCall` accepts `()` with `Good [] () = True`, yet its circuit hash table for child `()`
contains `() ↦ true` which is absent from the empty log. -/
theorem not_relativized_unloggedCall : ¬ Relativized unloggedCall := by
  intro hRel
  have hAcc : Accepts unloggedCall.verifier [] () :=
    ⟨fun _ => true, fun _ _ hxy => by simp at hxy, rfl⟩
  have hLog := hRel.logged [] () hAcc trivial () (by simp [unloggedCall])
  have := hLog () true (by simp [unloggedCall])
  simp at this

/-- A system whose verifier accepts only `true`, with empty circuit hash tables (`logged` holds
vacuously), whose accepted valid node `true` carries the unaccepted child `false`. -/
def unverifiedChildSystem : RecSystem BitAns Bool where
  verifier := {
    verdict := fun _ b => b
    verifyM := fun b => .pure b
    queries := 0
    run_eq := fun _ _ => rfl
    queryBound := fun _ => trivial
  }
  Good _ _ := True
  children _ b := bif b then [false] else []
  calls _ _ _ := []

/-- **Negative control (`stays` is not redundant with `logged`).**
In `unverifiedChildSystem`, `logged` holds vacuously (empty hash tables), yet `stays` fails because
the accepted parent `true` carries child `false` which the verifier rejects. -/
theorem not_relativized_unverifiedChildSystem : ¬ Relativized unverifiedChildSystem := by
  intro hRel
  have hAcc : Accepts unverifiedChildSystem.verifier [] true :=
    ⟨fun _ => true, fun _ _ hxy => by simp at hxy, rfl⟩
  have hStays := hRel.stays [] true hAcc trivial false (by simp [unverifiedChildSystem])
  have hEq : (true : Bool) = false := hStays.1
  cases hEq

end RelativizedModel

end Ix.Cert.Aggr.Recursion

/-! ## Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.Recursion.Relativized.accepts_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.Relativized.accepts_child

/-- info: 'Ix.Cert.Aggr.Recursion.not_relativized_unloggedCall' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.not_relativized_unloggedCall

/-- info: 'Ix.Cert.Aggr.Recursion.not_relativized_unverifiedChildSystem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.Recursion.not_relativized_unverifiedChildSystem
