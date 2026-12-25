import Ix.Cert.Aggr.Recursion

set_option autoImplicit false

/-! # Generic Unlogged-Pair Random-Oracle Bound (`Ix.Cert.Aggr.UnloggedPairs`)

Pure oracle-model definitions and single-query unlogged-pair bounds factored out of
`Ix.Cert.Aggr.RelativizedRom` so Protocol `v7-128` QROM (`Ix.Cert.Aggr.RelativizedQrom`)
and `IxCCArgument.V10ExeArgument` depend strictly on `Cryptix.CertiFRI.Oracle` and
`Ix.Cert.Aggr.Recursion` without importing legacy 32-byte BLAKE3 circuits. -/

namespace Ix.Cert.Aggr.RelativizedRom

open Ix.Cert.Aggr.Recursion
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

/-- Run `c` from the empty log while recording its final log `l`, then execute `post a l` against
the same lazily sampled random oracle, returning `(a, l)`. -/
def resolveWith {X : Type} {Y : X → Type} [DecidableEq X] {α β : Type}
    (c : OracleComp Y α) (post : α → Log Y → OracleComp Y β) : OracleComp Y (α × Log Y) :=
  (logged c []).bind fun al => (post al.1 al.2).bind fun _ => .pure al

/-- Decompose an outcome of `resolveWith c post` into an outcome `(a, l)` of `c` and an outcome of
`post a l` extending `l` to `l'`. -/
theorem outcome_resolveWith {X : Type} {Y : X → Type} [DecidableEq X] {α β : Type}
    {c : OracleComp Y α} {post : α → Log Y → OracleComp Y β} {al : α × Log Y} {l' : Log Y}
    (h : Outcome (resolveWith c post) [] al l') :
    Outcome c [] al.1 al.2 ∧ ∃ b : β, Outcome (post al.1 al.2) al.2 b l' := by
  obtain ⟨⟨a, l⟩, l₁, hlog, hpost⟩ := outcome_bind.mp h
  obtain ⟨hl, hc⟩ := outcome_logged hlog
  simp only at hl hc
  subst hl
  obtain ⟨b, l₂, hb, hpure⟩ := outcome_bind.mp hpost
  obtain ⟨rfl, rfl⟩ := hpure
  exact ⟨hc, b, hb⟩

/-- Any event depending solely on the first-phase result and log `(a, l)` has the same probability
in `resolveWith c post` as in `c`. -/
theorem prob_resolveWith_fst
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α β : Type} (E : α → Log Y → Prop) (c : OracleComp Y α)
    (post : α → Log Y → OracleComp Y β) :
    prob (fun al _ => E al.1 al.2) (resolveWith c post) [] = prob E c [] := by
  rw [resolveWith, prob_bind, ← prob_logged E c []]
  refine expect_congr_of_outcome fun ⟨a, l'⟩ l hal => ?_
  obtain ⟨hl, -⟩ := outcome_logged hal
  simp only at hl
  subst hl
  rw [prob_bind_pure]
  unfold prob
  by_cases hE : E a l'
  · simpa [hE] using expect_const (1 : ℝ) (post a l') l'
  · simpa [hE] using expect_const (0 : ℝ) (post a l') l'

/-- Starting from a log `l` that has no entry for `q`, any oracle computation `post` ends in a log
mapping `q` to a fixed target `a : Y q` with probability at most `1 / Fintype.card (Y q)`. -/
theorem prob_dlookup_eq_of_fresh
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {β : Type} :
    ∀ (post : OracleComp Y β) (l : Log Y) (q : X) (a : Y q), l.dlookup q = none →
      prob (fun _ l' => l'.dlookup q = some a) post l ≤ 1 / (Fintype.card (Y q) : ℝ)
  | .pure _, l, q, a, hq => by
    rw [prob_eq_zero_of_outcome fun _ l' hl => by
      obtain ⟨rfl, rfl⟩ := hl
      simp [hq]]
    positivity
  | .queryBind x k, l, q, a, hq => by
    cases hx : l.dlookup x with
    | some y =>
      rw [prob_queryBind_of_lookup hx]
      exact prob_dlookup_eq_of_fresh (k y) l q a hq
    | none =>
      rw [prob_queryBind_of_fresh hx]
      by_cases hxq : x = q
      · subst hxq
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        classical
        calc ∑ y : Y x, prob (fun _ l' => l'.dlookup x = some a) (k y) (l ++ [⟨x, y⟩])
            ≤ ∑ y : Y x, (if y = a then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun y _ => ?_
              split
              · exact prob_le_one _ _ _
              · next hne =>
                refine (prob_eq_zero_of_outcome fun _ l' hl' hlook => ?_).le
                have hxy : (l ++ [(⟨x, y⟩ : Sigma Y)]).dlookup x = some y := by
                  rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
                have hsame := dlookup_of_prefix hxy hl'.prefix
                rw [hsame, Option.some.injEq] at hlook
                exact hne hlook
          _ = 1 := by simp
      · have hcard_ne : (Fintype.card (Y x) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        calc (∑ y : Y x, prob (fun _ l' => l'.dlookup q = some a) (k y) (l ++ [⟨x, y⟩])) /
              Fintype.card (Y x)
            ≤ (∑ _y : Y x, (1 / (Fintype.card (Y q) : ℝ))) / Fintype.card (Y x) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_)
                (Nat.cast_nonneg _)
              refine prob_dlookup_eq_of_fresh (k y) (l ++ [⟨x, y⟩]) q a ?_
              simp [List.dlookup_append, hq, List.dlookup, hxq]
          _ = 1 / (Fintype.card (Y q) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_ne]

/-- Classically choose a single unlogged `(query, answer)` pair from `P a l`, purely as a function
of the first-phase outcome `(a, l)`. -/
noncomputable def pickUnlogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) : Option (Sigma Y) :=
  @dite _ (∃ e : Sigma Y, P a l e ∧ l.dlookup e.1 ≠ some e.2) (Classical.propDecidable _)
    (fun h => some h.choose) (fun _ => none)

/-- Query the single chosen unlogged pair `pickUnlogged P a l` once and report whether the oracle
returned its claimed answer. -/
noncomputable def probeUnlogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) : OracleComp Y Bool :=
  match pickUnlogged P a l with
  | none => .pure false
  | some ⟨q, y⟩ => (query q).bind fun y' => .pure (@decide (y' = y) (Classical.propDecidable _))

/-- `probeUnlogged` makes at most one oracle query. -/
theorem queryBound_probeUnlogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) :
    (probeUnlogged P a l).QueryBound 1 := by
  unfold probeUnlogged
  cases pickUnlogged P a l with
  | none => exact trivial
  | some _ => exact fun _ => trivial

/-- **Generic unlogged-pair bound.** For any family of claimed pairs `P a l : Sigma Y → Prop`
depending purely on the outcome `(a, l)` of `E₀` and any continuation `post a l`, the probability
that every pair in `P a l` is recorded consistently in the final log `l'` while at least one pair is
absent from (or disagrees with) `l` is at most `1 / M` whenever every `Y x` has cardinality at least
`M > 0`. No factor for the number of pairs enters. -/
theorem prob_unlogged_pairs_le_inv_card
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α β : Type} (E₀ : OracleComp Y α) (post : α → Log Y → OracleComp Y β)
    (P : α → Log Y → Sigma Y → Prop) {M : ℕ} (hM : 0 < M)
    (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun al l' =>
        (∀ e, P al.1 al.2 e → l'.dlookup e.1 = some e.2) ∧
        ¬ (∀ e, P al.1 al.2 e → al.2.dlookup e.1 = some e.2))
      (resolveWith E₀ post) [] ≤ 1 / (M : ℝ) := by
  rw [resolveWith]
  refine prob_bind_le fun ⟨a, l⟩ l₁ hal => ?_
  obtain ⟨hl, -⟩ := outcome_logged hal
  simp only at hl
  subst hl
  rw [prob_bind_pure]
  by_cases hall : ∀ e, P a l e → l.dlookup e.1 = some e.2
  · rw [prob_eq_zero_of_outcome fun _ _ _ h => h.2 hall]
    positivity
  · have hex : ∃ e : Sigma Y, P a l e ∧ l.dlookup e.1 ≠ some e.2 := by
      simpa [not_forall] using hall
    let eStar : Sigma Y := Classical.choose hex
    have heP : P a l eStar := (Classical.choose_spec hex).1
    have hene : l.dlookup eStar.1 ≠ some eStar.2 := (Classical.choose_spec hex).2
    cases hq : l.dlookup eStar.1 with
    | some _ =>
      rw [prob_eq_zero_of_outcome fun _ l' hl' h => by
        have hpre := dlookup_of_prefix hq hl'.prefix
        rw [h.1 eStar heP] at hpre
        exact hene (hq.trans hpre.symm)]
      positivity
    | none =>
      refine (prob_mono (fun _ l' h => h.1 eStar heP) (post a l) l).trans ?_
      refine (prob_dlookup_eq_of_fresh (post a l) l eStar.1 eStar.2 hq).trans ?_
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr (hcard eStar.1))

/-- **Single-query probe bound**: picking one unlogged pair `pickUnlogged P a l` purely from `(a, l)`
and querying it once hits its claimed answer with probability at most `1 / M`. -/
theorem prob_probeUnlogged_le_inv_card
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α : Type} (E₀ : OracleComp Y α) (P : α → Log Y → Sigma Y → Prop) {M : ℕ} (hM : 0 < M)
    (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun b _ => b = true) ((logged E₀ []).bind fun al => probeUnlogged P al.1 al.2) [] ≤
      1 / (M : ℝ) := by
  refine prob_bind_le fun ⟨a, l⟩ l₁ hal => ?_
  obtain ⟨hl, -⟩ := outcome_logged hal
  simp only at hl
  subst hl
  unfold probeUnlogged
  by_cases hex : ∃ e : Sigma Y, P a l e ∧ l.dlookup e.1 ≠ some e.2
  · rw [show pickUnlogged P a l = some hex.choose from by
      unfold pickUnlogged; exact dite_eq_left hex]
    have hene : l.dlookup hex.choose.1 ≠ some hex.choose.2 := hex.choose_spec.2
    cases hq : l.dlookup hex.choose.1 with
    | some _ =>
      rw [prob_bind_pure, prob_eq_zero_of_outcome fun y' l' hl' hdec => by
        have hy : y' = hex.choose.2 := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        subst hy
        have hdl := hl'.dlookup_query
        rw [dlookup_of_prefix hq hl'.prefix] at hdl
        exact hene (hq.trans hdl)]
      positivity
    | none =>
      refine (prob_bind_pure _ _ _ _).le.trans ?_
      refine (prob_mono_of_outcome (E' := fun _ l' => l'.dlookup hex.choose.1 = some hex.choose.2)
        fun y' _ hl' hdec => ?_).trans ?_
      · have hy : y' = hex.choose.2 := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        exact hy ▸ hl'.dlookup_query
      · exact (prob_dlookup_eq_of_fresh (query hex.choose.1) l hex.choose.1 hex.choose.2 hq).trans
          (one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr (hcard hex.choose.1)))
  · rw [show pickUnlogged P a l = none from by
      unfold pickUnlogged; exact dite_eq_right hex]
    rw [prob_eq_zero_of_outcome fun _ _ hl => by obtain ⟨rfl, rfl⟩ := hl; decide]
    positivity

/-- Every claimed `(query, answer)` pair in `P a l` is already recorded with the same answer in
the first-phase log `l` (`P a l ⊆ l`). Depends strictly on `(a, l)` — never on `G` or `l'`. -/
def PairLogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l : Log Y) : Prop :=
  ∀ e, P a l e → l.dlookup e.1 = some e.2

/-- Every claimed `(query, answer)` pair in `P a l` agrees with the resolved oracle log `l'`. -/
def PairResolved {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (P : α → Log Y → Sigma Y → Prop) (a : α) (l l' : Log Y) : Prop :=
  ∀ e, P a l e → l'.dlookup e.1 = some e.2

/-- **Non-circular `(a, l)`-only split lemma.** For any `(a, l)`-only pair family `P` and event
`Ev`, the probability in `resolveWith E₀ post` that all pairs in `P a l` match the resolved log
`l'` and `Ev a l` holds is at most the probability in `E₀` alone that `P a l ⊆ l` and `Ev a l`,
plus `1 / M`. Splitting strictly on `(a, l)`-only `PairLogged P a l` keeps `prob_resolveWith_fst`
completely non-circular; the unlogged branch is bounded by `prob_unlogged_pairs_le_inv_card`. -/
theorem prob_rom_split_logged_le
    {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {α β : Type} (E₀ : OracleComp Y α) (post : α → Log Y → OracleComp Y β)
    (P : α → Log Y → Sigma Y → Prop) (Ev : α → Log Y → Prop)
    {M : ℕ} (hM : 0 < M) (hcard : ∀ x, M ≤ Fintype.card (Y x)) :
    prob (fun al l' => PairResolved P al.1 al.2 l' ∧ Ev al.1 al.2) (resolveWith E₀ post) [] ≤
      prob (fun a l => PairLogged P a l ∧ Ev a l) E₀ [] + 1 / (M : ℝ) := by
  refine (prob_le_add_of_outcome
    (E₁ := fun al _ => PairLogged P al.1 al.2 ∧ Ev al.1 al.2)
    (E₂ := fun al l' => PairResolved P al.1 al.2 l' ∧ ¬ PairLogged P al.1 al.2)
    fun al l' _ ⟨hres, hev⟩ => ?_).trans ?_
  · refine add_le_add ?_
      (prob_unlogged_pairs_le_inv_card E₀ post P hM hcard)
    rw [prob_resolveWith_fst (E := fun a l => PairLogged P a l ∧ Ev a l)]
  · by_cases hlog : PairLogged P al.1 al.2
    · exact Or.inl ⟨hlog, hev⟩
    · exact Or.inr ⟨hres, hlog⟩

end Ix.Cert.Aggr.RelativizedRom
