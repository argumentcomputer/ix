import CertiFriProofs.Theory.Oracle.Prob
import CertiFriProofs.Theory.Oracle.Replay

set_option autoImplicit false

/-! # Knowledge soundness of recursive proof trees in the random-oracle model (`Ix.Cert.Aggr.Recursion`)

A recursive proof system verifies, inside the circuit of a parent proof, the proofs of its
children. A random-oracle soundness theorem for the verifier does not transfer through such a
circuit: the verifier queries an oracle, the circuit evaluates a concrete hash function. This file
states the composition in the random-oracle model of `CertiFri.Oracle` with the gap isolated in
one named hypothesis, and proves everything else.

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
* `CircuitVerifies R b`: what the circuit enforces on a valid extracted witness: at most `b`
  children, and for each child, the verifier answered from the circuit's table accepts without
  any evaluation outside the table.

## The named assumption

`InCircuitHashesAreOracleQueries R δ`: for every adversary with at most `Q` queries, the
probability that the verifier accepts a node whose extracted witness is valid while some
hash evaluation the circuit used to verify a child is not the oracle's logged answer is at most
`δ Q`. This is the recursion heuristic: the circuit's evaluations of the hash function are treated
as oracle queries of the prover. It is a hypothesis, not a theorem: a circuit computing a fixed
hash function cannot be shown to agree with a random oracle, and for a literal uniformly random
oracle and a table of concrete hash values it fails (`not_inCircuitHashesAreOracleQueries`
exhibits a circuit table the oracle never answered). It is the idealisation under which recursive
arguments built from hash-based SNARKs are analysed; an attack on the instantiated system that
the idealised bound excludes refutes it.

## The theorem

`prob_tree_not_good_le`: for every adversary with at most `Q` queries outputting a root node, and
every depth `d`, the probability that the root verifier accepts while some node at depth at most
`d` of the tree extracted from the final log has an invalid witness is at most
`(∑_{k ≤ d} b ^ k) · (κ (Q + N) + δ (Q + N))`, with `N` the verifier's query bound. The tree is
extracted straight-line: every node is read off the one final log. The error is one knowledge
error and one heuristic error per node position, at the query budget of the adversary followed
by one verification; on the event bounded, the verifications of the children add no queries.
`prob_tree_not_holds_le` turns invalid witnesses into false node statements through any
predicate that valid witnesses imply.

The proof goes through `logged`, a run that returns its own log, so that a reduction can run the
adversary and the verifier and then read a node off the log, as a straight-line extractor does;
`prob_le_experiment_logged` bounds an event of the root experiment by an event of an experiment
whose output is that node.
-/

namespace Ix.Cert.Aggr.Recursion

open CertiFri.Oracle CertiFri.Oracle.OracleComp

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

/-- A run answered entirely from the table `T`, whose answers the log `l` holds, is answered
entirely from `l`, with the same result. -/
theorem outcome_of_callsLogged {c : OracleComp Y α} {T l : Log Y} {a : α}
    (h : Outcome c T a T) (hT : CallsLogged T l) : Outcome c l a l := by
  induction c with
  | pure b => exact ⟨h.1, rfl⟩
  | queryBind x k ih =>
    cases hx : T.dlookup x with
    | some y =>
      exact (outcome_queryBind_of_lookup (hT x y hx) k a l).mpr
        (ih y ((outcome_queryBind_of_lookup hx k a T).mp h))
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a T).mp h
      have := hy.prefix.length_le
      rw [List.length_append, List.length_singleton] at this
      omega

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

/-- **What the recursive circuit enforces on a valid witness**: at most `b` children, and for
every child, the verifier answered from the circuit's table of hash evaluations accepts it
without an evaluation outside the table. -/
structure CircuitVerifies (R : RecSystem Y Node) (b : ℕ) : Prop where
  /-- A valid witness carries at most `b` children. -/
  arity : ∀ l n, R.Good l n → (R.children l n).length ≤ b
  /-- The in-circuit verifier, answered from the circuit's table, accepts every child. -/
  verifies : ∀ l n, R.Good l n → ∀ c ∈ R.children l n,
    Outcome (R.verifier.verifyM c) (R.calls l n c) true (R.calls l n c)

/-- **The recursion heuristic (the named assumption).** For every adversary with at most `Q`
queries and every output map, the probability that the verifier accepts the output, its
extracted witness is valid, and some hash evaluation its circuit used to verify a child is not
the answer the oracle gave in the experiment (`¬ CallsLogged`) is at most `δ Q`.

In words: the circuit's hash evaluations behave as queries of the prover to the random oracle.
This cannot be proved for a circuit that evaluates a fixed hash function, and it is false for a
literal uniformly random oracle against a table of concrete hash values
(`not_inCircuitHashesAreOracleQueries`). For a circuit computing a concrete hash (the deployed
aggregation circuit computes keyed BLAKE3) it fails with `δ` close to `1`: an honest prover
computes the child tables without oracle queries, so they are not the oracle's answers. Theorems
under it are lemmas about idealised systems, not soundness of the deployed system; the
recursive-composition assumption of `Ix.Cert.Aggr.RecursionPcd` replaces it. -/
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

/-- The node at the path `p` below `n₀` exists, its verifier accepts from `l` without a fresh
query, and its extracted witness is not valid. -/
def NodeFails (R : RecSystem Y Node) (l : Log Y) (n₀ : Node) (p : List ℕ) : Prop :=
  ∃ n, nodeAt R.children l n₀ p = some n ∧ Outcome (R.verifier.verifyM n) l true l ∧
    ¬ R.Good l n

/-- The node at the path `p` below `n₀` exists, its verifier accepts from `l` without a fresh
query, its extracted witness is valid, and its circuit verified a child with a hash evaluation
that is not the logged answer. -/
def NodeCallsUnlogged (R : RecSystem Y Node) (l : Log Y) (n₀ : Node) (p : List ℕ) : Prop :=
  ∃ n, nodeAt R.children l n₀ p = some n ∧ Outcome (R.verifier.verifyM n) l true l ∧
    R.Good l n ∧ ∃ c ∈ R.children l n, ¬ CallsLogged (R.calls l n c) l

omit [∀ x, Fintype (Y x)] in
/-- **The deterministic core.** Below a node whose verifier accepts from `l` without a fresh
query, an invalid witness at depth `|p|` gives, at a path no longer than `p` with indices below
the arity bound, a node whose witness is invalid though its verifier accepts, or a node whose
circuit verified a child with an unlogged hash evaluation. -/
theorem exists_bad_of_not_good {R : RecSystem Y Node} {b : ℕ} (hC : CircuitVerifies R b)
    {l : Log Y} :
    ∀ (p : List ℕ) (n m : Node), Outcome (R.verifier.verifyM n) l true l →
      nodeAt R.children l n p = some m → ¬ R.Good l m →
      ∃ q : List ℕ, q.length ≤ p.length ∧ (∀ i ∈ q, i < b) ∧
        (NodeFails R l n q ∨ NodeCallsUnlogged R l n q)
  | [], n, m, hacc, hm, hbad => by
    simp only [nodeAt, Option.some.injEq] at hm
    subst hm
    exact ⟨[], le_rfl, by simp, Or.inl ⟨n, rfl, hacc, hbad⟩⟩
  | i :: p, n, m, hacc, hm, hbad => by
    by_cases hG : R.Good l n
    · cases hci : (R.children l n)[i]? with
      | none => simp [nodeAt, hci] at hm
      | some c =>
        obtain ⟨hlt, hceq⟩ := List.getElem?_eq_some_iff.mp hci
        have hmem : c ∈ R.children l n := hceq ▸ List.getElem_mem hlt
        have hi : i < b := lt_of_lt_of_le hlt (hC.arity l n hG)
        by_cases hT : CallsLogged (R.calls l n c) l
        · have hacc' := outcome_of_callsLogged (hC.verifies l n hG c hmem) hT
          have hm' : nodeAt R.children l c p = some m := by simpa [nodeAt, hci] using hm
          obtain ⟨q, hq, hqb, hbadq⟩ := exists_bad_of_not_good hC p c m hacc' hm' hbad
          have hnode : ∀ q', nodeAt R.children l n (i :: q') = nodeAt R.children l c q' :=
            fun q' => by simp [nodeAt, hci]
          refine ⟨i :: q, by simp only [List.length_cons]; omega, ?_, ?_⟩
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · exact hi
            · exact hqb j hj
          · unfold NodeFails NodeCallsUnlogged
            simp only [hnode]
            exact hbadq
        · exact ⟨[], by simp, by simp, Or.inr ⟨n, rfl, hacc, hG, c, hmem, hT⟩⟩
    · exact ⟨[], by simp, by simp, Or.inl ⟨n, rfl, hacc, hG⟩⟩

/-! ## Node positions -/

/-- The paths of length `k` with every index below `b`. -/
def pathsOfLength (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range b).flatMap fun i => (pathsOfLength b k).map (i :: ·)

/-- The paths of length at most `d` with every index below `b`. -/
def paths (b d : ℕ) : List (List ℕ) := (List.range (d + 1)).flatMap (pathsOfLength b)

/-- The number of node positions in a tree of arity `b` and depth `d`. -/
def nodeBound (b d : ℕ) : ℕ := ∑ k ∈ Finset.range (d + 1), b ^ k

theorem mem_pathsOfLength {b : ℕ} : ∀ {p : List ℕ}, (∀ i ∈ p, i < b) →
    p ∈ pathsOfLength b p.length
  | [], _ => by simp [pathsOfLength]
  | i :: p, h => by
    simp only [List.length_cons, pathsOfLength, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, h i (by simp), p, mem_pathsOfLength fun j hj => h j (by simp [hj]), rfl⟩

theorem mem_paths {b d : ℕ} {p : List ℕ} (hp : p.length ≤ d) (hb : ∀ i ∈ p, i < b) :
    p ∈ paths b d := by
  simp only [paths, List.mem_flatMap, List.mem_range]
  exact ⟨p.length, by omega, mem_pathsOfLength hb⟩

theorem length_pathsOfLength (b : ℕ) : ∀ k, (pathsOfLength b k).length = b ^ k
  | 0 => rfl
  | k + 1 => by
    simp [pathsOfLength, List.length_flatMap, length_pathsOfLength b k, pow_succ, mul_comm]

theorem length_paths (b d : ℕ) : (paths b d).length = nodeBound b d := by
  induction d with
  | zero => simp [paths, nodeBound, length_pathsOfLength]
  | succ d ih =>
    have hsplit : paths b (d + 1) = paths b d ++ pathsOfLength b (d + 1) := by
      simp [paths, List.range_succ, List.flatMap_append]
    rw [hsplit, List.length_append, ih, length_pathsOfLength, nodeBound, nodeBound,
      Finset.sum_range_succ _ (d + 1)]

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

/-! ## The composition theorem -/

/-- **Knowledge soundness of recursive proof trees.** For a recursive system whose circuit
verifies at most `b` children of a valid witness (`CircuitVerifies`), whose verifier is
knowledge-sound with error `κ` (`KnowledgeSound`), under the recursion heuristic with error `δ`
(`InCircuitHashesAreOracleQueries`): for every adversary with at most `Q` queries outputting a
root node and every depth `d`, the probability that the verifier accepts the root while some
node at depth at most `d` of the tree extracted from the final log has an invalid witness is at
most `nodeBound b d · (κ (Q + N) + δ (Q + N))`, `N` the verifier's query bound and
`nodeBound b d = ∑_{k ≤ d} b ^ k` the number of node positions. -/
theorem prob_tree_not_good_le [Inhabited Node] (R : RecSystem Y Node) {b : ℕ}
    (hC : CircuitVerifies R b) {κ δ : ℕ → ℝ} (hKS : KnowledgeSound R.verifier R.Good κ)
    (hH : InCircuitHashesAreOracleQueries R δ) {A : Type} (adv : OracleComp Y A) {Q : ℕ}
    (hQ : adv.QueryBound Q) (root : A → Node) (d : ℕ) :
    prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p.length ≤ d ∧
        ∃ n, nodeAt R.children l (root r.1) p = some n ∧ ¬ R.Good l n)
      (experiment R.verifier adv root) [] ≤
      (nodeBound b d : ℝ) * (κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries)) := by
  set N := Q + R.verifier.queries
  set E₀ := experiment R.verifier adv root
  have hE₀ : E₀.QueryBound N := queryBound_experiment R.verifier hQ root
  have hL : (logged E₀ []).QueryBound N := queryBound_logged hE₀ []
  let pick : List ℕ → A × Bool → Log Y → Node := fun q r l =>
    (nodeAt R.children l (root r.1) q).getD default
  have hpick : ∀ {q r l n}, nodeAt R.children l (root (r : A × Bool).1) q = some n →
      pick q r l = n := fun h => by simp only [pick, h, Option.getD_some]
  have hFails : ∀ q, prob (fun r l => NodeFails R l (root r.1) q) E₀ [] ≤ κ N := fun q =>
    (prob_le_experiment_logged R.verifier E₀ (pick q) (fun l n => ¬ R.Good l n)
      (fun r l => NodeFails R l (root r.1) q) fun r l _ h => by
        obtain ⟨n, hn, hacc, hbad⟩ := h
        rw [hpick hn]
        exact ⟨hacc, hbad⟩).trans
      (hKS _ (logged E₀ []) N hL fun r => pick q r.1 r.2)
  have hCalls : ∀ q, prob (fun r l => NodeCallsUnlogged R l (root r.1) q) E₀ [] ≤ δ N :=
    fun q =>
    (prob_le_experiment_logged R.verifier E₀ (pick q)
      (fun l n => R.Good l n ∧ ∃ c ∈ R.children l n, ¬ CallsLogged (R.calls l n c) l)
      (fun r l => NodeCallsUnlogged R l (root r.1) q) fun r l _ h => by
        obtain ⟨n, hn, hacc, hG, hc⟩ := h
        rw [hpick hn]
        exact ⟨hacc, hG, hc⟩).trans
      (hH _ (logged E₀ []) N hL fun r => pick q r.1 r.2)
  have hcover : prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p.length ≤ d ∧
        ∃ n, nodeAt R.children l (root r.1) p = some n ∧ ¬ R.Good l n) E₀ [] ≤
      prob (fun r l => ∃ q ∈ paths b d,
        NodeFails R l (root r.1) q ∨ NodeCallsUnlogged R l (root r.1) q) E₀ [] := by
    refine prob_mono_of_outcome fun r l hr ⟨hacc, p, hp, n, hn, hbad⟩ => ?_
    obtain ⟨q, hq, hqb, hbadq⟩ :=
      exists_bad_of_not_good hC p (root r.1) n (root_stays hr hacc) hn hbad
    exact ⟨q, mem_paths (hq.trans hp) hqb, hbadq⟩
  refine hcover.trans ((prob_exists_mem_le _ E₀ [] (paths b d)).trans ?_)
  calc ((paths b d).map fun q => prob (fun r l =>
          NodeFails R l (root r.1) q ∨ NodeCallsUnlogged R l (root r.1) q) E₀ []).sum
      ≤ ((paths b d).map fun _ => κ N + δ N).sum :=
        List.sum_le_sum fun q _ =>
          (prob_or_le _ _ E₀ []).trans (add_le_add (hFails q) (hCalls q))
    _ = (nodeBound b d : ℝ) * (κ N + δ N) := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul, length_paths]

/-- **Node statements.** Under the hypotheses of `prob_tree_not_good_le`, for any predicate
`Holds` that a valid extracted witness implies (for a leaf: its statement holds; for an
aggregation node: its local aggregation relation), the probability that the verifier accepts the
root while some node at depth at most `d` of the extracted tree does not satisfy `Holds` has the
same bound. -/
theorem prob_tree_not_holds_le [Inhabited Node] (R : RecSystem Y Node) {b : ℕ}
    (hC : CircuitVerifies R b) {κ δ : ℕ → ℝ} (hKS : KnowledgeSound R.verifier R.Good κ)
    (hH : InCircuitHashesAreOracleQueries R δ) (Holds : Log Y → Node → Prop)
    (hHolds : ∀ l n, R.Good l n → Holds l n) {A : Type} (adv : OracleComp Y A) {Q : ℕ}
    (hQ : adv.QueryBound Q) (root : A → Node) (d : ℕ) :
    prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p.length ≤ d ∧
        ∃ n, nodeAt R.children l (root r.1) p = some n ∧ ¬ Holds l n)
      (experiment R.verifier adv root) [] ≤
      (nodeBound b d : ℝ) * (κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries)) :=
  (prob_mono (fun _ _ ⟨hacc, p, hp, n, hn, hnh⟩ =>
    ⟨hacc, p, hp, n, hn, fun hg => hnh (hHolds _ _ hg)⟩) _ _).trans
    (prob_tree_not_good_le R hC hKS hH adv hQ root d)

/-! ## Controls

`chain` satisfies every hypothesis of `prob_tree_not_good_le` with an extracted tree of every
depth, so the hypotheses are jointly satisfiable and the theorem is not vacuous. `unloggedCall`
shows that `InCircuitHashesAreOracleQueries` is not automatic: a circuit table holding an
evaluation the oracle was never asked for forces `δ 0 ≥ 1`. -/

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

/-- Every node `n` has the one child `n + 1`, which the circuit verifies without a hash
evaluation. -/
def chain : RecSystem BitAns ℕ where
  verifier := acceptAll ℕ
  Good _ _ := True
  children _ n := [n + 1]
  calls _ _ _ := []

theorem chain_circuitVerifies : CircuitVerifies chain 1 :=
  ⟨fun _ _ _ => le_rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

theorem chain_knowledgeSound : KnowledgeSound chain.verifier chain.Good fun _ => 0 :=
  fun _ _ _ _ _ => (prob_eq_zero_of_outcome fun _ _ _ h => h.2 trivial).le

theorem chain_inCircuit : InCircuitHashesAreOracleQueries chain fun _ => 0 :=
  fun _ _ _ _ _ => (prob_eq_zero_of_outcome fun _ _ _ ⟨_, _, _, _, hc⟩ =>
    hc fun _ _ h => by simp [chain] at h).le

/-- The hypotheses of `prob_tree_not_good_le` hold together for `chain`, whose extracted tree has
a node at every depth. -/
theorem chain_tree_bound {A : Type} (adv : OracleComp BitAns A) {Q : ℕ} (hQ : adv.QueryBound Q)
    (root : A → ℕ) (d : ℕ) :
    prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p.length ≤ d ∧
        ∃ n, nodeAt chain.children l (root r.1) p = some n ∧ ¬ chain.Good l n)
      (experiment chain.verifier adv root) [] ≤ 0 := by
  simpa using prob_tree_not_good_le chain chain_circuitVerifies chain_knowledgeSound
    chain_inCircuit adv hQ root d

/-- The circuit verifies its one child with the evaluation `() ↦ true`, which the experiment
never asks the oracle for. -/
def unloggedCall : RecSystem BitAns Unit where
  verifier := acceptAll Unit
  Good _ _ := True
  children _ _ := [()]
  calls _ _ _ := [⟨(), true⟩]

/-- **The recursion heuristic is a constraint.** For `unloggedCall`, the adversary that outputs
the root without a query has a valid accepted node whose circuit used an evaluation the oracle
never answered, with probability one. -/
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

end Ix.Cert.Aggr.Recursion
