import Aiur.Library.U32.Goldilocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Telescoping Timestamp Acyclicity and Unique Execution Tree

Algebraic and graph-theoretic soundness for mutable function traces whose rows
carry fixed unit provide multiplicity (`1`) and a mandatory `+1` entry timestamp
bump before executing an ordered sequence of `+1` RAM operations and mutable
subcalls.

Main results:

1. `ActiveMutRow.telescoping_eq`: every row with valid step timing satisfies
   `tOut - tIn = ownTicks + ∑_{c ∈ mutCalls} (c.tOut - c.tIn)` with `ownTicks ≥ 1`.
2. `mutCallBalanced_of_field_ledger`: a zero field-valued `Finsupp` balance
   ledger lifts to exact `List.Perm` balance when row and send counts lie below
   the field characteristic (or in characteristic zero).
3. `no_detached_component`: any detached component (closed under children and
   parents and excluding the root row) has total `ownTicks` vanishing in `F`,
   contradicting the characteristic bound; in particular every row is reachable
   from the root and the call graph is acyclic.
4. `rooted_tree_complete`, `rooted_tree_unique`, and `exists_unique_matching`:
   there is a unique claim-preserving bijection between demand sites and rows,
   and a unique well-formed finite `MutTree` rooted at `root` that visits every
   active row index exactly once.
5. `tree_nat_timestamps`: when `root.tIn = 0`, every node carries a natural
   timestamp interval `[a, b)` with `a < b ≤ totalOwnTicks`, and the pre-order
   flattening `treeRamTimestamps` assigns every RAM tick a strictly increasing,
   globally unique natural timestamp in `[1, totalOwnTicks)` matching its field
   value (so field RAM timestamps are globally `Nodup` as well).
6. `goldilocks_telescoping_bound`: explicit specialization to
   `Aiur.Library.U32.Goldilocks.F` with `rows.length ≤ 2^39` and
   `∀ r ∈ rows, r.ownTicks ≤ 32` (`totalOwnTicks ≤ 2^44 < p`).
-/

namespace Aiur.Mutable.Circuit.Telescoping

/-! ## 1. Data Structures and Local Telescoping -/

/-- A mutable call claim pairing a message payload with its entry and exit
timestamps in the field `F`. -/
structure CallClaim (Msg F : Type) where
  msg : Msg
  tIn : F
  tOut : F
  deriving DecidableEq, BEq, Repr

instance {Msg F : Type} [BEq Msg] [LawfulBEq Msg] [BEq F] [LawfulBEq F] :
    LawfulBEq (CallClaim Msg F) where
  eq_of_beq {a b} h := by
    cases a with | mk m₁ i₁ o₁ =>
    cases b with | mk m₂ i₂ o₂ =>
    have h' : (m₁ == m₂ && (i₁ == i₂ && o₁ == o₂)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl
  rfl {a} := by
    cases a with | mk m i o =>
    change (m == m && (i == i && o == o)) = true
    simp

/-- An ordered active step inside a mutable row's body: either a single `+1`
RAM operation occurring at timestamp `ts`, or a mutable subcall advancing
`claim.tIn → claim.tOut`. -/
inductive MutStep (Msg F : Type) where
  | ramTick (ts : F)
  | mutCall (claim : CallClaim Msg F)
  deriving DecidableEq, BEq, Repr

/-- Predicate identifying a RAM tick step. -/
def MutStep.isRamTick {Msg F : Type} : MutStep Msg F → Bool
  | .ramTick _ => true
  | .mutCall _ => false

/-- Extract the timestamp of a RAM tick step, if any. -/
def MutStep.ramTimestamp? {Msg F : Type} : MutStep Msg F → Option F
  | .ramTick ts => some ts
  | .mutCall _ => none

/-- Extract the call claim of a mutable subcall step, if any. -/
def MutStep.mutCall? {Msg F : Type} : MutStep Msg F → Option (CallClaim Msg F)
  | .ramTick _ => none
  | .mutCall c => some c

/-- An active mutable row providing `claim` with fixed multiplicity `1` and
executing `steps` in chronological order. -/
structure ActiveMutRow (Msg F : Type) where
  claim : CallClaim Msg F
  steps : List (MutStep Msg F)
  deriving DecidableEq, BEq, Repr

/-- Ordered list of mutable subcalls issued by an active row. -/
def ActiveMutRow.mutCalls {Msg F : Type} (r : ActiveMutRow Msg F) : List (CallClaim Msg F) :=
  r.steps.filterMap MutStep.mutCall?

/-- Ordered list of RAM tick timestamps executed directly by an active row. -/
def ActiveMutRow.ramTicks {Msg F : Type} (r : ActiveMutRow Msg F) : List F :=
  r.steps.filterMap MutStep.ramTimestamp?

/-- Number of timestamps consumed directly by an active row: `1` for the
mandatory entry bump plus one per direct RAM tick (always `≥ 1`). -/
def ActiveMutRow.ownTicks {Msg F : Type} (r : ActiveMutRow Msg F) : Nat :=
  1 + (r.steps.filter MutStep.isRamTick).length

theorem ActiveMutRow.ownTicks_pos {Msg F : Type} (r : ActiveMutRow Msg F) :
    0 < r.ownTicks := by
  simp [ActiveMutRow.ownTicks]

theorem ramTimestamp_length_eq_filter_isRamTick {Msg F : Type} (steps : List (MutStep Msg F)) :
    (steps.filterMap MutStep.ramTimestamp?).length =
      (steps.filter MutStep.isRamTick).length := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | ramTick ts =>
          simp [List.filter_cons, MutStep.ramTimestamp?, MutStep.isRamTick, ih]
      | mutCall c =>
          simp [List.filterMap_cons, MutStep.ramTimestamp?, MutStep.isRamTick, ih]

/-- Sequential timestamp chaining across a list of steps from `cur` to `fin`. -/
def ValidSteps {Msg F : Type} [Add F] [One F] : F → List (MutStep Msg F) → F → Prop
  | cur, [], fin => cur = fin
  | cur, .ramTick ts :: rest, fin => ts = cur ∧ ValidSteps (cur + 1) rest fin
  | cur, .mutCall c :: rest, fin => c.tIn = cur ∧ ValidSteps c.tOut rest fin

/-- Timing validity for an active mutable row: after the mandatory `+1` entry
bump from `r.claim.tIn`, the row's steps chain sequentially to `r.claim.tOut`. -/
def ActiveMutRow.ValidTiming {Msg F : Type} [Field F] (r : ActiveMutRow Msg F) : Prop :=
  ValidSteps (r.claim.tIn + 1) r.steps r.claim.tOut

theorem ValidSteps.telescoping_eq {Msg F : Type} [Field F] {cur fin : F}
    {steps : List (MutStep Msg F)} (h : ValidSteps cur steps fin) :
    fin - cur = ((steps.filter MutStep.isRamTick).length : F) +
      ((steps.filterMap MutStep.mutCall?).map fun c => c.tOut - c.tIn).sum := by
  induction steps generalizing cur with
  | nil =>
      simp only [ValidSteps] at h
      subst h
      simp
  | cons step rest ih =>
      cases step with
      | ramTick ts =>
          rcases h with ⟨_, hrest⟩
          have hsub := ih hrest
          simp only [List.filter_cons, MutStep.isRamTick, ↓reduceIte, List.length_cons,
            List.filterMap_cons, MutStep.mutCall?, Nat.cast_add, Nat.cast_one]
          linear_combination hsub
      | mutCall c =>
          rcases h with ⟨hIn, hrest⟩
          have hsub := ih hrest
          simp only [List.filter_cons, MutStep.isRamTick, Bool.false_eq_true, ↓reduceIte,
            List.filterMap_cons, MutStep.mutCall?, List.map_cons, List.sum_cons]
          rw [← hIn]
          linear_combination hsub

/-- Row-level telescoping identity: a valid active row's exit minus entry
timestamp equals its `ownTicks` plus the sum of its subcalls' durations. -/
theorem ActiveMutRow.telescoping_eq {Msg F : Type} [Field F] {r : ActiveMutRow Msg F}
    (h : r.ValidTiming) :
    r.claim.tOut - r.claim.tIn = (r.ownTicks : F) +
      (r.mutCalls.map fun c => c.tOut - c.tIn).sum := by
  have hsteps := ValidSteps.telescoping_eq h
  simp only [ActiveMutRow.ownTicks, ActiveMutRow.mutCalls, Nat.cast_add, Nat.cast_one]
  linear_combination hsteps

/-! ## 2. Exact 1-to-1 Multiplicity Balance and Field Ledger Bridge -/

/-- Exact multiset (`List.Perm`) balance between unit-multiplicity row provides
and the root demand plus all mutable subcall demands. -/
def MutCallBalanced {Msg F : Type} (rows : List (ActiveMutRow Msg F))
    (root : CallClaim Msg F) : Prop :=
  (rows.map (·.claim)).Perm (root :: rows.flatMap (·.mutCalls))

/-- Field-valued `Finsupp` multiplicity ledger built by summing unit point
masses over a list of claims. -/
noncomputable def listLedger {α F : Type} [AddCommMonoid F] [One F] (xs : List α) : α →₀ F :=
  (xs.map fun x => Finsupp.single x (1 : F)).sum

theorem listLedger_apply {α F : Type} [BEq α] [LawfulBEq α] [AddCommMonoidWithOne F]
    (xs : List α) (a : α) :
    listLedger (F := F) xs a = (xs.count a : F) := by
  classical
  induction xs with
  | nil =>
      simp [listLedger]
  | cons x rest ih =>
      simp only [listLedger, List.map_cons, List.sum_cons, Finsupp.add_apply,
        Finsupp.single_apply, List.count_cons]
      have htail : (rest.map fun y => Finsupp.single y (1 : F)).sum a = (rest.count a : F) := ih
      rw [htail]
      by_cases hxa : x = a
      · subst hxa
        simp [Nat.cast_add, add_comm]
      · have hne : (x == a) = false := beq_false_of_ne hxa
        simp [Ne.symm hxa, hne]

/-- Provide ledger over `F`: each active row contributes `+1` at `r.claim`. -/
noncomputable def provideLedger {Msg F : Type} [Field F] (rows : List (ActiveMutRow Msg F)) :
    CallClaim Msg F →₀ F :=
  listLedger (rows.map (·.claim))

/-- Demand ledger over `F`: `root` and every mutable subcall contribute `+1`. -/
noncomputable def demandLedger {Msg F : Type} [Field F] (rows : List (ActiveMutRow Msg F))
    (root : CallClaim Msg F) : CallClaim Msg F →₀ F :=
  listLedger (root :: rows.flatMap (·.mutCalls))

theorem provideLedger_eq_sum {Msg F : Type} [Field F] (rows : List (ActiveMutRow Msg F)) :
    provideLedger rows = (rows.map fun r => Finsupp.single r.claim (1 : F)).sum := by
  simp [provideLedger, listLedger, List.map_map, Function.comp_def]

theorem demandLedger_eq_single_add {Msg F : Type} [Field F] (rows : List (ActiveMutRow Msg F))
    (root : CallClaim Msg F) :
    demandLedger rows root =
      Finsupp.single root (1 : F) +
        ((rows.flatMap (·.mutCalls)).map fun c => Finsupp.single c (1 : F)).sum := by
  simp [demandLedger, listLedger]

/-- Bridge from a zero field-valued ledger difference to exact `List.Perm`
balance under a generic cast non-vanishing bound. -/
theorem mutCallBalanced_of_field_ledger_of_smallCast {Msg F : Type}
    [DecidableEq Msg] [DecidableEq F] [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hzero : provideLedger rows - demandLedger rows root = 0)
    (hcast : ∀ k : Nat, 0 < k →
      k ≤ max rows.length (1 + (rows.flatMap (·.mutCalls)).length) → (k : F) ≠ 0) :
    MutCallBalanced rows root := by
  have heq : provideLedger rows = demandLedger rows root := sub_eq_zero.mp hzero
  rw [MutCallBalanced, List.perm_iff_count]
  intro c
  have hc : provideLedger rows c = demandLedger rows root c := congrArg (fun f => f c) heq
  simp only [provideLedger, demandLedger, listLedger_apply] at hc
  let a := (rows.map (·.claim)).count c
  let b := (root :: rows.flatMap (·.mutCalls)).count c
  have hcab : (a : F) = (b : F) := hc
  have ha : a ≤ rows.length := by
    calc a ≤ (rows.map (·.claim)).length := List.count_le_length
      _ = rows.length := List.length_map _
  have hb : b ≤ 1 + (rows.flatMap (·.mutCalls)).length := by
    calc b ≤ (root :: rows.flatMap (·.mutCalls)).length := List.count_le_length
      _ = 1 + (rows.flatMap (·.mutCalls)).length := by simp [Nat.add_comm]
  change a = b
  rcases Nat.lt_trichotomy a b with hlt | heqNat | hgt
  · exfalso
    have hdiff : ((b - a : Nat) : F) = 0 := by
      rw [Nat.cast_sub hlt.le, hcab, sub_self]
    exact hcast (b - a) (by omega) (by omega) hdiff
  · exact heqNat
  · exfalso
    have hdiff : ((a - b : Nat) : F) = 0 := by
      rw [Nat.cast_sub hgt.le, hcab, sub_self]
    exact hcast (a - b) (by omega) (by omega) hdiff

/-- Bridge from a zero field-valued ledger difference in a field of positive
characteristic `p` exceeding both `rows.length` and `1 + totalMutSends`. -/
theorem mutCallBalanced_of_field_ledger {Msg F : Type}
    [DecidableEq Msg] [DecidableEq F] [Field F] {p : Nat} [CharP F p]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hzero : provideLedger rows - demandLedger rows root = 0)
    (hrows : rows.length < p)
    (hsends : 1 + (rows.flatMap (·.mutCalls)).length < p) :
    MutCallBalanced rows root := by
  refine mutCallBalanced_of_field_ledger_of_smallCast hzero ?_
  intro k hkpos hkle hcast
  rw [CharP.cast_eq_zero_iff F p] at hcast
  have hle : p ≤ k := Nat.le_of_dvd hkpos hcast
  omega

/-- Bridge from a zero field-valued ledger difference in characteristic zero. -/
theorem mutCallBalanced_of_field_ledger_charZero {Msg F : Type}
    [DecidableEq Msg] [DecidableEq F] [Field F] [CharZero F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hzero : provideLedger rows - demandLedger rows root = 0) :
    MutCallBalanced rows root := by
  refine mutCallBalanced_of_field_ledger_of_smallCast hzero ?_
  intro k hkpos _ hcast
  have : k = 0 := Nat.cast_eq_zero.mp hcast
  omega

/-! ## 3. Demand Sites, Claim-Preserving Matchings, and Telescoping Acyclicity -/

/-- A demand site in the mutable call ledger: either the single external `root`
demand, or the `pos`-th mutable subcall issued by row `caller`. -/
inductive DemandSite {Msg F : Type} (rows : List (ActiveMutRow Msg F)) where
  | root
  | call (caller : Fin rows.length) (pos : Fin (rows[caller]).mutCalls.length)

instance {Msg F : Type} {rows : List (ActiveMutRow Msg F)} : DecidableEq (DemandSite rows) := by
  intro a b
  cases a with
  | root =>
      cases b with
      | root => exact isTrue rfl
      | call _ _ => exact isFalse (fun h => by cases h)
  | call c₁ p₁ =>
      cases b with
      | root => exact isFalse (fun h => by cases h)
      | call c₂ p₂ =>
          by_cases hc : c₁ = c₂
          · subst hc
            by_cases hp : p₁ = p₂
            · subst hp; exact isTrue rfl
            · exact isFalse (fun h => by cases h; exact hp rfl)
          · exact isFalse (fun h => by cases h; exact hc rfl)

/-- The call claim required at a demand site. -/
def DemandSite.claim {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (root : CallClaim Msg F) : DemandSite rows → CallClaim Msg F
  | .root => root
  | .call caller pos => (rows[caller]).mutCalls[pos]

/-- All subcall demand sites belonging to row `i`, in call order. -/
def rowCallSites {Msg F : Type} (rows : List (ActiveMutRow Msg F))
    (i : Fin rows.length) : List (DemandSite rows) :=
  (List.finRange (rows[i]).mutCalls.length).map (DemandSite.call i)

/-- Complete duplicate-free enumeration of all demand sites (`root` followed by
all row subcalls). -/
def allDemandSites {Msg F : Type} (rows : List (ActiveMutRow Msg F)) :
    List (DemandSite rows) :=
  .root :: (List.finRange rows.length).flatMap (rowCallSites rows)

private theorem map_getElem_finRange {α : Type} (xs : List α) :
    (List.finRange xs.length).map (fun i => xs[i]) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem map_getElem_finRange_comp {α β : Type} (xs : List α) (f : α → β) :
    (List.finRange xs.length).map (fun i => f xs[i]) = xs.map f := by
  rw [show (fun i : Fin xs.length => f xs[i]) = f ∘ (fun i : Fin xs.length => xs[i]) from rfl,
    ← List.map_map, map_getElem_finRange]

private theorem perm_flatMap {α β : Type} (f : α → List β) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
      simp only [List.flatMap_cons]
      exact ih.append_left (f x)
  | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem mem_allDemandSites {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (s : DemandSite rows) : s ∈ allDemandSites rows := by
  cases s with
  | root => exact List.mem_cons_self
  | call caller pos =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨caller, List.mem_finRange caller, ?_⟩
      exact List.mem_map.mpr ⟨pos, List.mem_finRange pos, rfl⟩

theorem nodup_allDemandSites {Msg F : Type} (rows : List (ActiveMutRow Msg F)) :
    (allDemandSites rows).Nodup := by
  rw [allDemandSites, List.nodup_cons]
  constructor
  · intro hmem
    obtain ⟨i, _, hcall⟩ := List.mem_flatMap.mp hmem
    obtain ⟨pos, _, heq⟩ := List.mem_map.mp hcall
    cases heq
  · rw [List.nodup_flatMap]
    constructor
    · intro i _
      exact (List.nodup_finRange _).map (fun a b h => by cases h; rfl)
    · refine (List.nodup_finRange rows.length).imp_of_mem ?_
      intro i j _ _ hne s hi hj
      obtain ⟨p₁, _, rfl⟩ := List.mem_map.mp hi
      obtain ⟨p₂, _, heq⟩ := List.mem_map.mp hj
      cases heq
      exact hne rfl

theorem map_claim_allDemandSites {Msg F : Type} (rows : List (ActiveMutRow Msg F))
    (root : CallClaim Msg F) :
    (allDemandSites rows).map (DemandSite.claim root) =
      root :: rows.flatMap (·.mutCalls) := by
  simp only [allDemandSites, List.map_cons, DemandSite.claim, List.map_flatMap]
  congr 1
  have hrow : ∀ i : Fin rows.length,
      (rowCallSites rows i).map (DemandSite.claim root) = (rows[i]).mutCalls := by
    intro i
    simp only [rowCallSites, List.map_map]
    exact map_getElem_finRange (rows[i]).mutCalls
  have hflat : (List.finRange rows.length).flatMap
      (fun i => (rowCallSites rows i).map (DemandSite.claim root)) =
      (List.finRange rows.length).flatMap (fun i => (rows[i]).mutCalls) := by
    congr 1
    funext i
    exact hrow i
  rw [hflat, ← List.flatMap_map (g := fun r : ActiveMutRow Msg F => r.mutCalls)
    (f := fun i : Fin rows.length => rows[i]), map_getElem_finRange]

private def finConsEquiv {n m : Nat} (e : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) where
  toFun i := Fin.cases 0 (fun j => (e j).succ) i
  invFun j := Fin.cases 0 (fun i => (e.symm i).succ) j
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv j := by refine Fin.cases ?_ ?_ j <;> simp

private theorem perm_fin_equiv {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[e i] = l₁[i] := by
  induction h with
  | nil =>
      exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨finConsEquiv e, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simp [finConsEquiv]
      · intro j
        simpa [finConsEquiv] using he j
  | @swap x y l =>
      let e : Fin (l.length + 2) ≃ Fin (l.length + 2) :=
        Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      refine ⟨e, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · have h0 : e 0 = ⟨1, by omega⟩ := by
          change Equiv.swap (⟨0, by omega⟩ : Fin (l.length + 2)) ⟨1, by omega⟩ ⟨0, by omega⟩ = _
          simp
        exact congrArg (fun idx : Fin (x :: y :: l).length => (x :: y :: l)[idx]) h0
      · have h1 : e (0 : Fin (l.length + 1)).succ = ⟨0, by omega⟩ := by
          change Equiv.swap (⟨0, by omega⟩ : Fin (l.length + 2)) ⟨1, by omega⟩ ⟨1, by omega⟩ = _
          simp
        exact congrArg (fun idx : Fin (x :: y :: l).length => (x :: y :: l)[idx]) h1
      · have hk0 : k.succ.succ ≠ (⟨0, by omega⟩ : Fin (l.length + 2)) := by
          intro hEq; have := congrArg Fin.val hEq; simp at this
        have hk1 : k.succ.succ ≠ (⟨1, by omega⟩ : Fin (l.length + 2)) := by
          intro hEq; have := congrArg Fin.val hEq; simp at this
        have hk : e k.succ.succ = k.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne hk0 hk1
        exact congrArg (fun idx : Fin (x :: y :: l).length => (x :: y :: l)[idx]) hk
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
      obtain ⟨e₁, he₁⟩ := ih₁
      obtain ⟨e₂, he₂⟩ := ih₂
      exact ⟨e₁.trans e₂, fun i => by simpa [Equiv.trans_apply] using (he₂ (e₁ i)).trans (he₁ i)⟩

/-- A claim-preserving bijection pairing every demand site (`root` or
`(caller, pos)`) with a unique active row index. -/
structure CallMatching {Msg F : Type} (rows : List (ActiveMutRow Msg F))
    (root : CallClaim Msg F) where
  equiv : DemandSite rows ≃ Fin rows.length
  claim_eq : ∀ s : DemandSite rows, (rows[equiv s]).claim = s.claim root

/-- The unique row index matched to the external `root` demand. -/
def CallMatching.rootIdx {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    {root : CallClaim Msg F} (m : CallMatching rows root) : Fin rows.length :=
  m.equiv .root

/-- The unique row index matched to the `pos`-th mutable subcall of row `caller`. -/
def CallMatching.childIdx {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    {root : CallClaim Msg F} (m : CallMatching rows root)
    (caller : Fin rows.length) (pos : Fin (rows[caller]).mutCalls.length) : Fin rows.length :=
  m.equiv (.call caller pos)

theorem CallMatching.rootIdx_claim {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    {root : CallClaim Msg F} (m : CallMatching rows root) :
    (rows[m.rootIdx]).claim = root :=
  m.claim_eq .root

theorem CallMatching.childIdx_claim {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    {root : CallClaim Msg F} (m : CallMatching rows root)
    (caller : Fin rows.length) (pos : Fin (rows[caller]).mutCalls.length) :
    (rows[m.childIdx caller pos]).claim = (rows[caller]).mutCalls[pos] :=
  m.claim_eq (.call caller pos)

/-- Every row has in-degree exactly `1`: `m.rootIdx` is matched solely to `root`
(no caller edge enters it), and every other row is matched to a unique
`(parent, pos)`. -/
theorem CallMatching.in_degree_one {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    {root : CallClaim Msg F} (m : CallMatching rows root) (i : Fin rows.length) :
    (i = m.rootIdx ∧ ∀ p pos, m.childIdx p pos ≠ i) ∨
      (i ≠ m.rootIdx ∧
        ∃! cp : Σ p : Fin rows.length, Fin (rows[p]).mutCalls.length,
          m.childIdx cp.1 cp.2 = i) := by
  cases hs : m.equiv.symm i with
  | root =>
      left
      have hi : i = m.rootIdx := by
        simpa [CallMatching.rootIdx] using congrArg m.equiv hs
      refine ⟨hi, fun p pos hchild => ?_⟩
      have heq : DemandSite.call p pos = DemandSite.root :=
        m.equiv.injective (hchild.trans hi)
      cases heq
  | call p pos =>
      right
      have hchild : m.childIdx p pos = i := by
        simpa [CallMatching.childIdx] using (congrArg m.equiv hs).symm
      refine ⟨?_, ⟨⟨p, pos⟩, hchild, ?_⟩⟩
      · intro hroot
        have heq : DemandSite.call p pos = DemandSite.root :=
          m.equiv.injective (hchild.trans hroot)
        cases heq
      · rintro ⟨p', pos'⟩ hchild'
        have heq : DemandSite.call p' pos' = DemandSite.call p pos :=
          m.equiv.injective (hchild'.trans hchild.symm)
        cases heq
        rfl

/-- From exact `List.Perm` balance alone, there exists a claim-preserving
bijection `DemandSite rows ≃ Fin rows.length`. -/
theorem exists_matching_of_balanced {Msg F : Type}
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hbal : MutCallBalanced rows root) :
    Nonempty (CallMatching rows root) := by
  have hperm : ((allDemandSites rows).map (DemandSite.claim root)).Perm
      (rows.map (·.claim)) := by
    rw [map_claim_allDemandSites]
    exact hbal.symm
  obtain ⟨ePerm, hePerm⟩ := perm_fin_equiv hperm
  let sites := allDemandSites rows
  have hnodup : sites.Nodup := nodup_allDemandSites rows
  let siteEquiv : DemandSite rows ≃ Fin sites.length :=
    { toFun := fun s => ⟨sites.idxOf s, List.idxOf_lt_length_iff.mpr (mem_allDemandSites s)⟩
      invFun := fun k => sites[k]
      left_inv := fun s => by simp
      right_inv := fun k => Fin.ext (List.Nodup.idxOf_getElem hnodup k.val k.isLt) }
  let lenSites : Fin sites.length ≃ Fin (sites.map (DemandSite.claim root)).length :=
    finCongr (List.length_map _).symm
  let lenRows : Fin (rows.map (·.claim)).length ≃ Fin rows.length :=
    finCongr (List.length_map _)
  let eqv : DemandSite rows ≃ Fin rows.length :=
    (siteEquiv.trans lenSites).trans (ePerm.trans lenRows)
  refine ⟨⟨eqv, fun s => ?_⟩⟩
  have hidx := hePerm (lenSites (siteEquiv s))
  have hL : (rows.map (·.claim))[ePerm (lenSites (siteEquiv s))] = (rows[eqv s]).claim := by
    simp [eqv, lenRows]
  have hR : (sites.map (DemandSite.claim root))[lenSites (siteEquiv s)] = s.claim root := by
    simp [lenSites, siteEquiv]
  exact hL.symm.trans (hidx.trans hR)

/-- Directed caller-to-callee edge relation induced by a `CallMatching`. -/
def ChildEdge {Msg F : Type} {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root) (u v : Fin rows.length) : Prop :=
  ∃ pos : Fin (rows[u]).mutCalls.length, m.childIdx u pos = v

theorem CallMatching.no_parent_root {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    {root : CallClaim Msg F} (m : CallMatching rows root) (u : Fin rows.length) :
    ¬ ChildEdge m u m.rootIdx := by
  rintro ⟨pos, h⟩
  have heq : DemandSite.call u pos = DemandSite.root := m.equiv.injective h
  cases heq

theorem CallMatching.parent_unique {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    {root : CallClaim Msg F} (m : CallMatching rows root) {u₁ u₂ v : Fin rows.length}
    (h₁ : ChildEdge m u₁ v) (h₂ : ChildEdge m u₂ v) : u₁ = u₂ := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  have heq : DemandSite.call u₁ p₁ = DemandSite.call u₂ p₂ :=
    m.equiv.injective (hp₁.trans hp₂.symm)
  cases heq
  rfl

private theorem list_sum_map_eq_fin_sum {α β : Type} [AddCommMonoid β]
    (xs : List α) (f : α → β) :
    (xs.map f).sum = ∑ i : Fin xs.length, f xs[i] := by
  rw [Fin.sum_univ_def, map_getElem_finRange_comp]

/-- Core telescoping sum lemma: for any set `S` of row indices closed under
children and parents and excluding `m.rootIdx`, the sum of `ownTicks` over `S`
vanishes in `F`. -/
theorem telescoping_sum_eq_zero {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (S : Finset (Fin rows.length))
    (hchildren : ∀ i ∈ S, ∀ pos : Fin (rows[i]).mutCalls.length, m.childIdx i pos ∈ S)
    (hparents : ∀ i : Fin rows.length, ∀ pos : Fin (rows[i]).mutCalls.length,
      m.childIdx i pos ∈ S → i ∈ S)
    (hroot : m.rootIdx ∉ S) :
    ((∑ i ∈ S, (rows[i]).ownTicks : Nat) : F) = 0 := by
  let Δ : Fin rows.length → F := fun i => (rows[i]).claim.tOut - (rows[i]).claim.tIn
  have hrow : ∀ i : Fin rows.length,
      Δ i = ((rows[i]).ownTicks : F) +
        ∑ pos : Fin (rows[i]).mutCalls.length, Δ (m.childIdx i pos) := by
    intro i
    have ht := ActiveMutRow.telescoping_eq (htiming (rows[i]) (List.getElem_mem i.isLt))
    change (rows[i]).claim.tOut - (rows[i]).claim.tIn = _
    rw [ht, list_sum_map_eq_fin_sum]
    congr 1
    refine Finset.sum_congr rfl fun pos _ => ?_
    have hc := m.childIdx_claim i pos
    dsimp only [Δ]
    rw [hc]
  have hsum : ∑ i ∈ S, Δ i =
      (∑ i ∈ S, ((rows[i]).ownTicks : F)) +
        ∑ i ∈ S, ∑ pos : Fin (rows[i]).mutCalls.length, Δ (m.childIdx i pos) := by
    calc ∑ i ∈ S, Δ i
        = ∑ i ∈ S, (((rows[i]).ownTicks : F) +
            ∑ pos : Fin (rows[i]).mutCalls.length, Δ (m.childIdx i pos)) :=
          Finset.sum_congr rfl fun i _ => hrow i
      _ = (∑ i ∈ S, ((rows[i]).ownTicks : F)) +
            ∑ i ∈ S, ∑ pos : Fin (rows[i]).mutCalls.length, Δ (m.childIdx i pos) :=
          Finset.sum_add_distrib
  have hbij : ∑ i ∈ S, ∑ pos : Fin (rows[i]).mutCalls.length, Δ (m.childIdx i pos) =
      ∑ j ∈ S, Δ j := by
    rw [← Finset.sum_sigma S (fun i => (Finset.univ : Finset (Fin (rows[i]).mutCalls.length)))
      (fun p => Δ (m.childIdx p.1 p.2))]
    refine Finset.sum_bij (fun p _ => m.childIdx p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      exact hchildren p.1 (Finset.mem_sigma.mp hp).1 p.2
    · rintro ⟨i₁, pos₁⟩ _ ⟨i₂, pos₂⟩ _ heq
      have hsite : DemandSite.call i₁ pos₁ = DemandSite.call i₂ pos₂ :=
        m.equiv.injective heq
      cases hsite
      rfl
    · intro j hj
      cases hs : m.equiv.symm j with
      | root =>
          have hjr : j = m.rootIdx := by
            simpa [CallMatching.rootIdx] using congrArg m.equiv hs
          exact absurd (hjr ▸ hj) hroot
      | call i pos =>
          have hchild : m.childIdx i pos = j := by
            simpa [CallMatching.childIdx] using (congrArg m.equiv hs).symm
          refine ⟨⟨i, pos⟩, Finset.mem_sigma.mpr ⟨hparents i pos (hchild.symm ▸ hj),
            Finset.mem_univ _⟩, hchild⟩
  rw [hbij] at hsum
  have hcast : ((∑ i ∈ S, (rows[i]).ownTicks : Nat) : F) =
      ∑ i ∈ S, ((rows[i]).ownTicks : F) := by
    push_cast
    rfl
  rw [hcast]
  linear_combination -hsum

/-- No detached component exists: any set `S` of active row indices closed under
children and parents and excluding `m.rootIdx` must be empty. -/
theorem no_detached_component {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (S : Finset (Fin rows.length))
    (hchildren : ∀ i ∈ S, ∀ pos : Fin (rows[i]).mutCalls.length, m.childIdx i pos ∈ S)
    (hparents : ∀ i : Fin rows.length, ∀ pos : Fin (rows[i]).mutCalls.length,
      m.childIdx i pos ∈ S → i ∈ S)
    (hroot : m.rootIdx ∉ S) :
    S = ∅ := by
  by_contra hne
  have hnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨i₀, hi₀⟩ := hnonempty
  have hpos : 0 < ∑ i ∈ S, (rows[i]).ownTicks := by
    have hown : 0 < (rows[i₀]).ownTicks := (rows[i₀]).ownTicks_pos
    have hle : (rows[i₀]).ownTicks ≤ ∑ i ∈ S, (rows[i]).ownTicks :=
      Finset.single_le_sum (f := fun i : Fin rows.length => (rows[i]).ownTicks)
        (fun _ _ => Nat.zero_le _) hi₀
    omega
  have hbound : ∑ i ∈ S, (rows[i]).ownTicks ≤ (rows.map (·.ownTicks)).sum := by
    rw [list_sum_map_eq_fin_sum]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  exact hchar _ hpos hbound (telescoping_sum_eq_zero m htiming S hchildren hparents hroot)

/-- Any set of row indices closed under parents and excluding `m.rootIdx` is
empty (its downward closure under children forms a detached component). -/
theorem no_parent_closed_detached {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (S : Finset (Fin rows.length))
    (hparents : ∀ i : Fin rows.length, ∀ pos : Fin (rows[i]).mutCalls.length,
      m.childIdx i pos ∈ S → i ∈ S)
    (hroot : m.rootIdx ∉ S) :
    S = ∅ := by
  classical
  let S' : Finset (Fin rows.length) :=
    Finset.univ.filter fun v => ∃ u ∈ S, Relation.ReflTransGen (ChildEdge m) u v
  have hsub : S ⊆ S' := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, .refl⟩
  have hS' : S' = ∅ := by
    refine no_detached_component m htiming hchar S' ?_ ?_ ?_
    · intro i hi pos
      obtain ⟨u, hu, hpath⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hpath.tail ⟨pos, rfl⟩⟩
    · intro i pos hchild
      obtain ⟨u, hu, hpath⟩ := (Finset.mem_filter.mp hchild).2
      cases hpath with
      | refl =>
          exact hsub (hparents i pos hu)
      | tail hpath' hedge =>
          have hwi := m.parent_unique hedge ⟨pos, rfl⟩
          subst hwi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hpath'⟩
    · intro hmem
      obtain ⟨u, hu, hpath⟩ := (Finset.mem_filter.mp hmem).2
      cases hpath with
      | refl => exact hroot hu
      | tail _ hedge => exact m.no_parent_root _ hedge
  exact Finset.subset_empty.mp (hS' ▸ hsub)

/-- Every active row index is reachable from `m.rootIdx` by following matched
call edges. -/
theorem all_reachable_from_root {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (v : Fin rows.length) :
    Relation.ReflTransGen (ChildEdge m) m.rootIdx v := by
  classical
  let Unreach : Finset (Fin rows.length) :=
    Finset.univ.filter fun x => ¬ Relation.ReflTransGen (ChildEdge m) m.rootIdx x
  have hUnreach : Unreach = ∅ := by
    refine no_detached_component m htiming hchar Unreach ?_ ?_ ?_
    · intro i hi pos
      have hni : ¬ Relation.ReflTransGen (ChildEdge m) m.rootIdx i :=
        (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hreach => hni ?_⟩
      generalize hv : m.childIdx i pos = v at hreach
      cases hreach with
      | refl =>
          exact absurd hv (fun h => m.no_parent_root i ⟨pos, h⟩)
      | tail hpath hedge =>
          have hwi := m.parent_unique hedge ⟨pos, hv⟩
          exact hwi ▸ hpath
    · intro i pos hchild
      have hnc : ¬ Relation.ReflTransGen (ChildEdge m) m.rootIdx (m.childIdx i pos) :=
        (Finset.mem_filter.mp hchild).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hreach =>
        hnc (hreach.tail ⟨pos, rfl⟩)⟩
    · intro hmem
      exact (Finset.mem_filter.mp hmem).2 .refl
  by_contra hnot
  have hv : v ∈ Unreach := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  rw [hUnreach] at hv
  exact Finset.notMem_empty v hv

private theorem no_cycle_of_reachable {Msg F : Type}
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root) {v : Fin rows.length}
    (hreach : Relation.ReflTransGen (ChildEdge m) m.rootIdx v) :
    ¬ Relation.TransGen (ChildEdge m) v v := by
  induction hreach with
  | refl =>
      intro hcyc
      cases hcyc with
      | single hedge => exact m.no_parent_root m.rootIdx hedge
      | tail _ hedge => exact m.no_parent_root _ hedge
  | @tail u v _ e_uv ih =>
      intro hcyc
      have hvu : Relation.ReflTransGen (ChildEdge m) v u := by
        cases hcyc with
        | single hedge =>
            have hvu' : v = u := m.parent_unique hedge e_uv
            rw [hvu']
        | tail hpath hedge =>
            have hwu := m.parent_unique hedge e_uv
            exact hwu ▸ hpath.to_reflTransGen
      exact ih (Relation.TransGen.head' e_uv hvu)

/-- Acyclicity of the matched mutable call graph. -/
theorem acyclic_childEdge {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (v : Fin rows.length) :
    ¬ Relation.TransGen (ChildEdge m) v v :=
  no_cycle_of_reachable m (all_reachable_from_root m htiming hchar v)

private theorem ancestor_linear {Msg F : Type}
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root) {a b w : Fin rows.length}
    (ha : Relation.ReflTransGen (ChildEdge m) a w)
    (hb : Relation.ReflTransGen (ChildEdge m) b w) :
    Relation.ReflTransGen (ChildEdge m) a b ∨ Relation.ReflTransGen (ChildEdge m) b a := by
  induction ha with
  | refl => exact Or.inr hb
  | @tail x y hax e_xy ih =>
      cases hb with
      | refl => exact Or.inl (hax.tail e_xy)
      | tail hbz e_zy =>
          have hzx : _ = x := m.parent_unique e_zy e_xy
          exact ih (hzx ▸ hbz)

/-! ## 4. Finite Inductive Execution Tree (`MutTree`) -/

/-- A finite inductive execution tree over `rows`, where each node carries its
row index `idx : Fin rows.length` and the ordered list of child subtrees. -/
inductive MutTree {Msg F : Type} (rows : List (ActiveMutRow Msg F)) where
  | node (idx : Fin rows.length) (children : List (MutTree rows))

/-- Row index at the root of a `MutTree`. -/
def MutTree.rootIdx {Msg F : Type} {rows : List (ActiveMutRow Msg F)} :
    MutTree rows → Fin rows.length
  | .node idx _ => idx

/-- Pre-order list of all row indices visited by a `MutTree`. -/
def MutTree.indices {Msg F : Type} {rows : List (ActiveMutRow Msg F)} :
    MutTree rows → List (Fin rows.length)
  | .node idx children => idx :: children.attach.flatMap (fun ⟨c, _⟩ => c.indices)

@[simp] theorem MutTree.indices_node {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (idx : Fin rows.length) (children : List (MutTree rows)) :
    (MutTree.node idx children).indices = idx :: children.flatMap MutTree.indices := by
  simp [MutTree.indices]

/-- Total `ownTicks` summed over every node of a `MutTree`. -/
def MutTree.totalOwnTicks {Msg F : Type} {rows : List (ActiveMutRow Msg F)} :
    MutTree rows → Nat
  | .node idx children =>
      (rows[idx]).ownTicks + (children.attach.map (fun ⟨c, _⟩ => c.totalOwnTicks)).sum

@[simp] theorem MutTree.totalOwnTicks_node {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (idx : Fin rows.length) (children : List (MutTree rows)) :
    (MutTree.node idx children).totalOwnTicks =
      (rows[idx]).ownTicks + (children.map MutTree.totalOwnTicks).sum := by
  simp [MutTree.totalOwnTicks]

theorem MutTree.totalOwnTicks_eq_indices_sum {Msg F : Type}
    {rows : List (ActiveMutRow Msg F)} (t : MutTree rows) :
    t.totalOwnTicks = (t.indices.map fun i => (rows[i]).ownTicks).sum := by
  match t with
  | .node idx children =>
      simp only [MutTree.totalOwnTicks_node, MutTree.indices_node, List.map_cons,
        List.sum_cons, List.map_flatMap]
      congr 1
      have hrec : ∀ c ∈ children,
          c.totalOwnTicks = (c.indices.map fun i => (rows[i]).ownTicks).sum :=
        fun c _ => c.totalOwnTicks_eq_indices_sum
      clear idx
      induction children with
      | nil => simp
      | cons c rest ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
          rw [hrec c List.mem_cons_self, ih (fun d hd => hrec d (List.mem_cons_of_mem _ hd))]
termination_by t

/-- A `MutTree` is well-formed when every node's children match
`(rows[idx]).mutCalls` in exact order. -/
def MutTree.WellFormed {Msg F : Type} {rows : List (ActiveMutRow Msg F)} :
    MutTree rows → Prop
  | .node idx children =>
      children.map (fun c => (rows[c.rootIdx]).claim) = (rows[idx]).mutCalls ∧
      ∀ c ∈ children, c.WellFormed

@[simp] theorem MutTree.wellFormed_node {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (idx : Fin rows.length) (children : List (MutTree rows)) :
    (MutTree.node idx children).WellFormed ↔
      children.map (fun c => (rows[c.rootIdx]).claim) = (rows[idx]).mutCalls ∧
      ∀ c ∈ children, c.WellFormed := by
  simp [MutTree.WellFormed]

private noncomputable def descendants {Msg F : Type}
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root) (u : Fin rows.length) : Finset (Fin rows.length) := by
  classical
  exact Finset.univ.filter fun w => Relation.ReflTransGen (ChildEdge m) u w

private theorem descendants_card_lt {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    {u v : Fin rows.length} (hedge : ChildEdge m u v) :
    (descendants m v).card < (descendants m u).card := by
  classical
  have hle : descendants m v ⊆ descendants m u := by
    intro w hw
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Relation.ReflTransGen.head hedge hw
  have hsub : descendants m v ⊂ descendants m u := by
    rw [Finset.ssubset_iff_of_subset hle]
    refine ⟨u, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    · simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hvu
      exact acyclic_childEdge m htiming hchar u (Relation.TransGen.head' hedge hvu)
  exact Finset.card_lt_card hsub

/-- Construct the execution subtree rooted at any active row index `u` by
well-founded recursion on descendant count. -/
noncomputable def buildTree {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (u : Fin rows.length) : MutTree rows :=
  .node u ((List.finRange (rows[u]).mutCalls.length).attach.map fun ⟨pos, _⟩ =>
    buildTree m htiming hchar (m.childIdx u pos))
termination_by (descendants m u).card
decreasing_by
  exact descendants_card_lt m htiming hchar ⟨pos, rfl⟩

private theorem buildTree_eq {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (u : Fin rows.length) :
    buildTree m htiming hchar u =
      .node u ((List.finRange (rows[u]).mutCalls.length).map fun pos =>
        buildTree m htiming hchar (m.childIdx u pos)) := by
  rw [buildTree]
  simp

private theorem buildTree_rootIdx {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (u : Fin rows.length) :
    (buildTree m htiming hchar u).rootIdx = u := by
  rw [buildTree_eq]
  rfl

private theorem buildTree_wellFormed {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (u : Fin rows.length) :
    (buildTree m htiming hchar u).WellFormed := by
  rw [buildTree_eq, MutTree.wellFormed_node]
  constructor
  · rw [List.map_map]
    have hfun : (fun pos : Fin (rows[u]).mutCalls.length =>
        (rows[(buildTree m htiming hchar (m.childIdx u pos)).rootIdx]).claim) =
        (fun pos : Fin (rows[u]).mutCalls.length => (rows[u]).mutCalls[pos]) := by
      funext pos
      have hr : (buildTree m htiming hchar (m.childIdx u pos)).rootIdx = m.childIdx u pos :=
        buildTree_rootIdx m htiming hchar (m.childIdx u pos)
      exact (congrArg (fun k : Fin rows.length => (rows[k]).claim) hr).trans
        (m.childIdx_claim u pos)
    change ((List.finRange (rows[u]).mutCalls.length).map
      (fun pos : Fin (rows[u]).mutCalls.length =>
        (rows[(buildTree m htiming hchar (m.childIdx u pos)).rootIdx]).claim)) = _
    rw [hfun]
    exact map_getElem_finRange (rows[u]).mutCalls
  · intro c hc
    obtain ⟨pos, _, rfl⟩ := List.mem_map.mp hc
    exact buildTree_wellFormed m htiming hchar (m.childIdx u pos)
termination_by (descendants m u).card
decreasing_by
  exact descendants_card_lt m htiming hchar ⟨pos, rfl⟩

private theorem mem_indices_buildTree_iff {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (u w : Fin rows.length) :
    w ∈ (buildTree m htiming hchar u).indices ↔
      Relation.ReflTransGen (ChildEdge m) u w := by
  rw [buildTree_eq, MutTree.indices_node, List.mem_cons, List.mem_flatMap]
  constructor
  · rintro (rfl | ⟨c, hc, hw⟩)
    · exact .refl
    · obtain ⟨pos, _, rfl⟩ := List.mem_map.mp hc
      have hrec := (mem_indices_buildTree_iff m htiming hchar (m.childIdx u pos) w).mp hw
      exact Relation.ReflTransGen.head ⟨pos, rfl⟩ hrec
  · intro hpath
    rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨v, ⟨pos, rfl⟩, hrest⟩
    · exact Or.inl rfl
    · right
      refine ⟨buildTree m htiming hchar (m.childIdx u pos),
        List.mem_map.mpr ⟨pos, List.mem_finRange _, rfl⟩, ?_⟩
      exact (mem_indices_buildTree_iff m htiming hchar (m.childIdx u pos) w).mpr hrest
termination_by (descendants m u).card
decreasing_by
  all_goals exact descendants_card_lt m htiming hchar ⟨pos, rfl⟩

private theorem nodup_indices_buildTree {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (m : CallMatching rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (u : Fin rows.length) :
    (buildTree m htiming hchar u).indices.Nodup := by
  rw [buildTree_eq, MutTree.indices_node, List.nodup_cons]
  constructor
  · intro hmem
    obtain ⟨c, hc, hu⟩ := List.mem_flatMap.mp hmem
    obtain ⟨pos, _, rfl⟩ := List.mem_map.mp hc
    have hpath := (mem_indices_buildTree_iff m htiming hchar (m.childIdx u pos) u).mp hu
    exact acyclic_childEdge m htiming hchar u (Relation.TransGen.head' ⟨pos, rfl⟩ hpath)
  · rw [List.flatMap_map, List.nodup_flatMap]
    constructor
    · intro pos _
      exact nodup_indices_buildTree m htiming hchar (m.childIdx u pos)
    · refine (List.nodup_finRange _).imp_of_mem ?_
      intro p₁ p₂ _ _ hne w hw₁ hw₂
      have h₁ := (mem_indices_buildTree_iff m htiming hchar (m.childIdx u p₁) w).mp hw₁
      have h₂ := (mem_indices_buildTree_iff m htiming hchar (m.childIdx u p₂) w).mp hw₂
      have hcne : m.childIdx u p₁ ≠ m.childIdx u p₂ := by
        intro heq
        have hsite : DemandSite.call u p₁ = DemandSite.call u p₂ := m.equiv.injective heq
        cases hsite
        exact hne rfl
      rcases ancestor_linear m h₁ h₂ with h12 | h21
      · generalize hc₂ : m.childIdx u p₂ = c₂ at h12
        cases h12 with
        | refl => exact hcne hc₂.symm
        | tail hpath hedge =>
            have hyu := m.parent_unique hedge ⟨p₂, hc₂⟩
            exact acyclic_childEdge m htiming hchar u
              (Relation.TransGen.head' ⟨p₁, rfl⟩ (hyu ▸ hpath))
      · generalize hc₁ : m.childIdx u p₁ = c₁ at h21
        cases h21 with
        | refl => exact hcne hc₁
        | tail hpath hedge =>
            have hyu := m.parent_unique hedge ⟨p₁, hc₁⟩
            exact acyclic_childEdge m htiming hchar u
              (Relation.TransGen.head' ⟨p₂, rfl⟩ (hyu ▸ hpath))
termination_by (descendants m u).card
decreasing_by
  exact descendants_card_lt m htiming hchar ⟨pos, rfl⟩

/-- Complete rooted tree theorem: under exact balance, valid row timing, and
the telescoping characteristic bound, there exists a finite well-formed
`MutTree` rooted at `root` that visits every active row index exactly once
(no cycles, no detached ghost rows). -/
theorem rooted_tree_complete {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hbal : MutCallBalanced rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0) :
    ∃ t : MutTree rows,
      t.WellFormed ∧
      (rows[t.rootIdx]).claim = root ∧
      t.indices.Perm (List.finRange rows.length) := by
  obtain ⟨m⟩ := exists_matching_of_balanced hbal
  let t := buildTree m htiming hchar m.rootIdx
  refine ⟨t, buildTree_wellFormed m htiming hchar m.rootIdx, ?_, ?_⟩
  · have hr : t.rootIdx = m.rootIdx := buildTree_rootIdx m htiming hchar m.rootIdx
    exact (congrArg (fun k : Fin rows.length => (rows[k]).claim) hr).trans m.rootIdx_claim
  · refine (List.perm_ext_iff_of_nodup (nodup_indices_buildTree m htiming hchar m.rootIdx)
      (List.nodup_finRange rows.length)).mpr fun i => ?_
    simp only [List.mem_finRange, iff_true]
    exact (mem_indices_buildTree_iff m htiming hchar m.rootIdx i).mpr
      (all_reachable_from_root m htiming hchar i)

/-! ## 5. Natural-Number Timestamps, Pre-Order RAM Flattening, and Uniqueness -/

/-- Step-by-step chronological traversal of a row's steps using child traversal
callbacks, returning `(endNat, ramTicks)`. -/
def walkStepsWith {Msg F : Type} :
    List (MutStep Msg F) → List (Nat → Nat × List (Nat × F)) → Nat → Nat × List (Nat × F)
  | [], _, cur => (cur, [])
  | .ramTick ts :: rest, children, cur =>
      let (fin, restTicks) := walkStepsWith rest children (cur + 1)
      (fin, (cur, ts) :: restTicks)
  | .mutCall _ :: rest, [], cur =>
      walkStepsWith rest [] cur
  | .mutCall _ :: rest, childFn :: restFns, cur =>
      let (afterChild, childTicks) := childFn cur
      let (fin, restTicks) := walkStepsWith rest restFns afterChild
      (fin, childTicks ++ restTicks)

/-- Chronological pre-order traversal of a `MutTree` starting at natural
timestamp `start`, returning `(endNat, ticks)` where each `(tNat, ts)` pairs
a RAM tick's natural timestamp with its field timestamp. -/
def MutTree.walkTree {Msg F : Type} {rows : List (ActiveMutRow Msg F)} :
    MutTree rows → Nat → Nat × List (Nat × F)
  | .node idx children, start =>
      walkStepsWith (rows[idx]).steps
        (children.attach.map fun ⟨c, _⟩ => c.walkTree) (start + 1)

@[simp] theorem MutTree.walkTree_node {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (idx : Fin rows.length) (children : List (MutTree rows)) (start : Nat) :
    (MutTree.node idx children).walkTree start =
      walkStepsWith (rows[idx]).steps (children.map MutTree.walkTree) (start + 1) := by
  simp [MutTree.walkTree]

/-- Exact natural-number pre-order flattening of all `ramTick`s in a `MutTree`
starting from `start : Nat`, pairing each natural timestamp `tNat` with the
field element `ts` recorded in the step. -/
def treeRamTimestamps {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (t : MutTree rows) (start : Nat) : List (Nat × F) :=
  (t.walkTree start).2

/-- Step-by-step chronological traversal collecting node timestamp intervals
`(tInNat, tOutNat, idx)` in pre-order. -/
private def walkNodesWith {Msg F : Type} {n : Nat} :
    List (MutStep Msg F) → List (Nat → Nat × List (Nat × Nat × Fin n)) → Nat →
      Nat × List (Nat × Nat × Fin n)
  | [], _, cur => (cur, [])
  | .ramTick _ :: rest, children, cur =>
      walkNodesWith rest children (cur + 1)
  | .mutCall _ :: rest, [], cur =>
      walkNodesWith rest [] cur
  | .mutCall _ :: rest, childFn :: restFns, cur =>
      let (afterChild, childNodes) := childFn cur
      let (fin, restNodes) := walkNodesWith rest restFns afterChild
      (fin, childNodes ++ restNodes)

/-- Pre-order list of `(tInNat, tOutNat, idx)` intervals for every node in a
`MutTree`. -/
private def MutTree.walkNodes {Msg F : Type} {rows : List (ActiveMutRow Msg F)} :
    MutTree rows → Nat → Nat × List (Nat × Nat × Fin rows.length)
  | .node idx children, start =>
      let res :=
        walkNodesWith (rows[idx]).steps
          (children.attach.map fun ⟨c, _⟩ => c.walkNodes) (start + 1)
      (res.1, (start, res.1, idx) :: res.2)

private theorem MutTree.walkNodes_node {Msg F : Type} {rows : List (ActiveMutRow Msg F)}
    (idx : Fin rows.length) (children : List (MutTree rows)) (start : Nat) :
    (MutTree.node idx children).walkNodes start =
      let res := walkNodesWith (rows[idx]).steps (children.map MutTree.walkNodes) (start + 1)
      (res.1, (start, res.1, idx) :: res.2) := by
  simp [MutTree.walkNodes]

/-- Full specification of a single `MutTree` traversal starting at `base + start`. -/
private def TreeWalkSpec {Msg F : Type} [Field F] {rows : List (ActiveMutRow Msg F)}
    (base : F) (t : MutTree rows) : Prop :=
  ∀ start : Nat, (rows[t.rootIdx]).claim.tIn = base + (start : F) →
    let res := t.walkTree start
    let nres := t.walkNodes start
    res.1 = start + t.totalOwnTicks ∧
    nres.1 = res.1 ∧
    (rows[t.rootIdx]).claim.tOut = base + (res.1 : F) ∧
    (∀ p ∈ res.2, start + 1 ≤ p.1 ∧ p.1 < res.1 ∧ p.2 = base + (p.1 : F)) ∧
    (res.2.map Prod.fst).Pairwise (· < ·) ∧
    (res.2.map Prod.snd).Perm (t.indices.flatMap fun i => (rows[i]).ramTicks) ∧
    nres.2.map (fun x => x.2.2) = t.indices ∧
    (nres.2.map Prod.fst).Pairwise (· < ·) ∧
    (∀ x ∈ nres.2, start ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ res.1 ∧
      (rows[x.2.2]).claim.tIn = base + (x.1 : F) ∧
      (rows[x.2.2]).claim.tOut = base + (x.2.1 : F))

private theorem walkSteps_spec {Msg F : Type} [Field F] {rows : List (ActiveMutRow Msg F)}
    (base : F) (steps : List (MutStep Msg F)) (children : List (MutTree rows))
    (cur : Nat) (finF : F)
    (hmatch : children.map (fun c => (rows[c.rootIdx]).claim) =
      steps.filterMap MutStep.mutCall?)
    (hspec : ∀ c ∈ children, TreeWalkSpec base c)
    (hsteps : ValidSteps (base + (cur : F)) steps finF) :
    let res := walkStepsWith steps (children.map MutTree.walkTree) cur
    let nres := walkNodesWith steps (children.map MutTree.walkNodes) cur
    res.1 = cur + (steps.filter MutStep.isRamTick).length +
        (children.map MutTree.totalOwnTicks).sum ∧
    nres.1 = res.1 ∧
    finF = base + (res.1 : F) ∧
    (∀ p ∈ res.2, cur ≤ p.1 ∧ p.1 < res.1 ∧ p.2 = base + (p.1 : F)) ∧
    (res.2.map Prod.fst).Pairwise (· < ·) ∧
    (res.2.map Prod.snd).Perm
      (steps.filterMap MutStep.ramTimestamp? ++
        children.flatMap fun c => c.indices.flatMap fun i => (rows[i]).ramTicks) ∧
    nres.2.map (fun x => x.2.2) = children.flatMap MutTree.indices ∧
    (nres.2.map Prod.fst).Pairwise (· < ·) ∧
    (∀ x ∈ nres.2, cur ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ res.1 ∧
      (rows[x.2.2]).claim.tIn = base + (x.1 : F) ∧
      (rows[x.2.2]).claim.tOut = base + (x.2.1 : F)) := by
  induction steps generalizing children cur with
  | nil =>
      simp only [List.filterMap_nil] at hmatch
      have hnil : children = [] := List.map_eq_nil_iff.mp hmatch
      subst hnil
      simp only [ValidSteps] at hsteps
      simp [walkStepsWith, walkNodesWith, hsteps]
  | cons step rest ih =>
      cases step with
      | ramTick ts =>
          rcases hsteps with ⟨hts, hrest⟩
          have hrest' : ValidSteps (base + ((cur + 1 : Nat) : F)) rest finF := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hrest
          have hmatch' : children.map (fun c => (rows[c.rootIdx]).claim) =
              rest.filterMap MutStep.mutCall? := by
            simpa [List.filterMap_cons, MutStep.mutCall?] using hmatch
          have hih := ih children (cur + 1) hmatch' hspec hrest'
          rcases hih with ⟨hfin, hnfin, hfinF, hticks, hpw, hperm, hnodesIdx, hnodesPw, hnodesRng⟩
          simp only [walkStepsWith, walkNodesWith, List.filter_cons, MutStep.isRamTick,
            ↓reduceIte, List.length_cons, List.filterMap_cons, MutStep.ramTimestamp?,
            List.map_cons, List.cons_append]
          refine ⟨by omega, hnfin, hfinF, ?_, ?_, ?_, hnodesIdx, hnodesPw, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨le_rfl, by omega, hts⟩
            · have ⟨hlo, hhi, hval⟩ := hticks p hp'
              exact ⟨by omega, hhi, hval⟩
          · rw [List.pairwise_cons]
            refine ⟨?_, hpw⟩
            intro t ht
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
            have ⟨hlo, _, _⟩ := hticks p hp
            omega
          · exact hperm.cons ts
          · intro x hx
            have ⟨hlo, hlt, hhi, hIn, hOut⟩ := hnodesRng x hx
            exact ⟨by omega, hlt, hhi, hIn, hOut⟩
      | mutCall c =>
          rcases hsteps with ⟨hIn, hrest⟩
          cases children with
          | nil =>
              simp [MutStep.mutCall?] at hmatch
          | cons child restChildren =>
              simp only [List.map_cons, List.filterMap_cons, MutStep.mutCall?,
                List.cons.injEq] at hmatch
              rcases hmatch with ⟨hclaim, hmatchRest⟩
              have hcIn : (rows[child.rootIdx]).claim.tIn = base + (cur : F) := by
                rw [hclaim, hIn]
              have hchildSpec := hspec child List.mem_cons_self cur hcIn
              rcases hchildSpec with
                ⟨hAft, hnAft, hcOut, hcTicks, hcPw, hcPerm, hcNodesIdx, hcNodesPw, hcNodesRng⟩
              have hcOut' : c.tOut = base + ((child.walkTree cur).1 : F) := by
                rw [← hclaim, hcOut]
              have hrest' : ValidSteps (base + ((child.walkTree cur).1 : F)) rest finF := by
                rwa [← hcOut']
              have hrestSpec := ih restChildren (child.walkTree cur).1 hmatchRest
                (fun d hd => hspec d (List.mem_cons_of_mem _ hd)) hrest'
              rcases hrestSpec with
                ⟨hfin, hnfin, hfinF, hrTicks, hrPw, hrPerm, hrNodesIdx, hrNodesPw, hrNodesRng⟩
              have hAftPos : cur < (child.walkTree cur).1 := by
                cases child with
                | node cIdx cKids =>
                    have := (rows[cIdx]).ownTicks_pos
                    simp only [MutTree.totalOwnTicks_node] at hAft
                    omega
              simp only [walkStepsWith, walkNodesWith, List.map_cons, List.filter_cons,
                MutStep.isRamTick, Bool.false_eq_true, ↓reduceIte, List.sum_cons,
                List.filterMap_cons, MutStep.ramTimestamp?, List.flatMap_cons, hnAft]
              refine ⟨by omega, hnfin, hfinF, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro p hp
                rcases List.mem_append.mp hp with hp | hp
                · have ⟨hlo, hhi, hval⟩ := hcTicks p hp
                  exact ⟨by omega, by omega, hval⟩
                · have ⟨hlo, hhi, hval⟩ := hrTicks p hp
                  exact ⟨by omega, hhi, hval⟩
              · rw [List.map_append, List.pairwise_append]
                refine ⟨hcPw, hrPw, fun a ha b hb => ?_⟩
                obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
                obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hb
                have ⟨_, haHi, _⟩ := hcTicks pa hpa
                have ⟨hbLo, _, _⟩ := hrTicks pb hpb
                omega
              · rw [List.map_append]
                have h1 := hcPerm.append hrPerm
                have h2 :
                    List.Perm
                      ((child.indices.flatMap fun i => (rows[i]).ramTicks) ++
                        (rest.filterMap MutStep.ramTimestamp? ++
                          restChildren.flatMap fun d =>
                            d.indices.flatMap fun i => (rows[i]).ramTicks))
                      (rest.filterMap MutStep.ramTimestamp? ++
                        ((child.indices.flatMap fun i => (rows[i]).ramTicks) ++
                          restChildren.flatMap fun d =>
                            d.indices.flatMap fun i => (rows[i]).ramTicks)) := by
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.perm_append_comm.append_right _
                exact h1.trans h2
              · rw [List.map_append, hcNodesIdx, hrNodesIdx]
              · rw [List.map_append, List.pairwise_append]
                refine ⟨hcNodesPw, hrNodesPw, fun a ha b hb => ?_⟩
                obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp ha
                obtain ⟨xb, hxb, rfl⟩ := List.mem_map.mp hb
                have ⟨_, haLt, haHi, _, _⟩ := hcNodesRng xa hxa
                have ⟨hbLo, _, _, _, _⟩ := hrNodesRng xb hxb
                omega
              · intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · have ⟨hlo, hlt, hhi, hxIn, hxOut⟩ := hcNodesRng x hx
                  exact ⟨hlo, hlt, by omega, hxIn, hxOut⟩
                · have ⟨hlo, hlt, hhi, hxIn, hxOut⟩ := hrNodesRng x hx
                  exact ⟨by omega, hlt, hhi, hxIn, hxOut⟩

private theorem treeWalkSpec_of_wellFormed {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)}
    (htiming : ∀ r ∈ rows, r.ValidTiming) (base : F)
    (t : MutTree rows) (hwf : t.WellFormed) :
    TreeWalkSpec base t := by
  match t with
  | .node idx children =>
      rw [MutTree.wellFormed_node] at hwf
      rcases hwf with ⟨hmatch, hchildrenWf⟩
      have hchildrenSpec : ∀ c ∈ children, TreeWalkSpec base c :=
        fun c hc => treeWalkSpec_of_wellFormed htiming base c (hchildrenWf c hc)
      intro start hstart
      simp only [MutTree.rootIdx] at hstart
      have ht : ValidSteps ((rows[idx]).claim.tIn + 1) (rows[idx]).steps (rows[idx]).claim.tOut :=
        htiming (rows[idx]) (List.getElem_mem idx.isLt)
      have hsteps : ValidSteps (base + ((start + 1 : Nat) : F))
          (rows[idx]).steps (rows[idx]).claim.tOut := by
        have hstart' : (rows[idx]).claim.tIn + 1 = base + ((start + 1 : Nat) : F) := by
          rw [hstart]
          push_cast
          ring
        rwa [← hstart']
      have hstepSpec := walkSteps_spec base (rows[idx]).steps children (start + 1)
        (rows[idx]).claim.tOut hmatch hchildrenSpec hsteps
      rcases hstepSpec with
        ⟨hfin, hnfin, hfinF, hticks, hpw, hperm, hnodesIdx, hnodesPw, hnodesRng⟩
      simp only [MutTree.walkTree_node, MutTree.walkNodes_node, MutTree.rootIdx,
        MutTree.totalOwnTicks_node, MutTree.indices_node, List.flatMap_cons,
        List.map_cons, ActiveMutRow.ownTicks]
      refine ⟨by omega, hnfin, hfinF, hticks, hpw, ?_, ?_, ?_, ?_⟩
      · simpa only [ActiveMutRow.ramTicks, List.flatMap_assoc] using hperm
      · exact congrArg (idx :: ·) hnodesIdx
      · rw [List.pairwise_cons]
        refine ⟨?_, hnodesPw⟩
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have ⟨hlo, _, _, _, _⟩ := hnodesRng x hx
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨le_rfl, ?_, ?_, hstart, ?_⟩
          · dsimp only
            omega
          · dsimp only
            omega
          · dsimp only
            rw [hnfin]
            exact hfinF
        · have ⟨hlo, hlt, hhi, hxIn, hxOut⟩ := hnodesRng x hx'
          exact ⟨by omega, hlt, hhi, hxIn, hxOut⟩
termination_by t

/-- Under exact balance, valid timing, and the characteristic bound, all active
rows have pairwise distinct entry timestamps `tIn`, hence pairwise distinct
`CallClaim`s. -/
theorem row_tIn_injective {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hbal : MutCallBalanced rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0) :
    Function.Injective (fun i : Fin rows.length => (rows[i]).claim.tIn) := by
  obtain ⟨t, hwf, hrootClaim, hpermIdx⟩ := rooted_tree_complete hbal htiming hchar
  have hbase : (rows[t.rootIdx]).claim.tIn = root.tIn + ((0 : Nat) : F) := by
    rw [hrootClaim]
    simp
  have hspec := treeWalkSpec_of_wellFormed htiming root.tIn t hwf 0 hbase
  rcases hspec with ⟨hfin, _, _, _, _, _, hnodesIdx, hnodesPw, hnodesRng⟩
  have htot : t.totalOwnTicks = (rows.map (·.ownTicks)).sum := by
    rw [t.totalOwnTicks_eq_indices_sum, (hpermIdx.map _).sum_eq, map_getElem_finRange_comp]
  set ns := (t.walkNodes 0).2
  intro i j hij
  by_contra hne
  have hiMem : i ∈ ns.map (fun x => x.2.2) := by
    rw [hnodesIdx]
    exact hpermIdx.mem_iff.mpr (List.mem_finRange i)
  have hjMem : j ∈ ns.map (fun x => x.2.2) := by
    rw [hnodesIdx]
    exact hpermIdx.mem_iff.mpr (List.mem_finRange j)
  obtain ⟨pi, hpi, hpiEq⟩ := List.mem_iff_getElem.mp hiMem
  obtain ⟨pj, hpj, hpjEq⟩ := List.mem_iff_getElem.mp hjMem
  simp only [List.length_map, List.getElem_map] at hpi hpj hpiEq hpjEq
  have hpne : pi ≠ pj := by
    intro hpeq
    subst hpeq
    exact hne (hpiEq.symm.trans hpjEq)
  have hltDiff : ∀ (p q : Nat) (hp : p < ns.length) (hq : q < ns.length),
      p < q → (rows[ns[p].2.2]).claim.tIn ≠ (rows[ns[q].2.2]).claim.tIn := by
    intro p q hp hq hpq heq
    have hlt : ns[p].1 < ns[q].1 := by
      have hpw := (List.pairwise_iff_getElem.mp hnodesPw) p q
        (by simpa using hp) (by simpa using hq) hpq
      simpa using hpw
    have hpx := hnodesRng ns[p] (List.getElem_mem hp)
    have hqx := hnodesRng ns[q] (List.getElem_mem hq)
    rcases hpx with ⟨_, _, _, hpIn, _⟩
    rcases hqx with ⟨_, hqLt, hqHi, hqIn, _⟩
    rw [hpIn, hqIn] at heq
    have hcastEq : (ns[p].1 : F) = (ns[q].1 : F) := add_left_cancel heq
    have hzero : ((ns[q].1 - ns[p].1 : Nat) : F) = 0 := by
      rw [Nat.cast_sub hlt.le, hcastEq, sub_self]
    exact hchar (ns[q].1 - ns[p].1) (by omega) (by omega) hzero
  have hpiVal : (rows[ns[pi].2.2]).claim.tIn = (rows[i]).claim.tIn :=
    congrArg (fun k : Fin rows.length => (rows[k]).claim.tIn) hpiEq
  have hpjVal : (rows[ns[pj].2.2]).claim.tIn = (rows[j]).claim.tIn :=
    congrArg (fun k : Fin rows.length => (rows[k]).claim.tIn) hpjEq
  rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
  · exact hltDiff pi pj hpi hpj hlt (hpiVal.trans (hij.trans hpjVal.symm))
  · exact hltDiff pj pi hpj hpi hgt (hpjVal.trans (hij.symm.trans hpiVal.symm))

theorem row_claim_injective {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hbal : MutCallBalanced rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0) :
    Function.Injective (fun i : Fin rows.length => (rows[i]).claim) := by
  intro i j h
  exact row_tIn_injective hbal htiming hchar (congrArg CallClaim.tIn h)

/-- Existence and uniqueness of the claim-preserving bijection pairing every
demand site (`root` or `(caller, pos)`) with its unique active row index. -/
theorem exists_unique_matching {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hbal : MutCallBalanced rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0) :
    ∃! matchIdx : DemandSite rows ≃ Fin rows.length,
      ∀ s : DemandSite rows, (rows[matchIdx s]).claim = s.claim root := by
  obtain ⟨m⟩ := exists_matching_of_balanced hbal
  refine ⟨m.equiv, m.claim_eq, fun e he => ?_⟩
  ext s
  exact congrArg Fin.val
    (row_claim_injective hbal htiming hchar ((he s).trans (m.claim_eq s).symm))

private theorem wellFormed_eq_of_claim_inj {Msg F : Type}
    {rows : List (ActiveMutRow Msg F)}
    (hinj : Function.Injective (fun i : Fin rows.length => (rows[i]).claim))
    {t₁ t₂ : MutTree rows} (hwf₁ : t₁.WellFormed) (hwf₂ : t₂.WellFormed)
    (hroot : (rows[t₁.rootIdx]).claim = (rows[t₂.rootIdx]).claim) :
    t₁ = t₂ := by
  match t₁, t₂ with
  | .node i₁ cs₁, .node i₂ cs₂ =>
      have hi : i₁ = i₂ := hinj hroot
      subst hi
      rw [MutTree.wellFormed_node] at hwf₁ hwf₂
      rcases hwf₁ with ⟨hm₁, hc₁⟩
      rcases hwf₂ with ⟨hm₂, hc₂⟩
      have hmap : cs₁.map (fun c => (rows[c.rootIdx]).claim) =
          cs₂.map (fun c => (rows[c.rootIdx]).claim) := hm₁.trans hm₂.symm
      congr 1
      have hlen : cs₁.length = cs₂.length := by
        simpa using congrArg List.length hmap
      apply List.ext_getElem hlen
      intro k hk₁ hk₂
      have hkClaim : (rows[cs₁[k].rootIdx]).claim = (rows[cs₂[k].rootIdx]).claim := by
        have := congrArg (fun l => l[k]?) hmap
        simpa [hk₁, hk₂] using this
      exact wellFormed_eq_of_claim_inj hinj
        (hc₁ cs₁[k] (List.getElem_mem hk₁))
        (hc₂ cs₂[k] (List.getElem_mem hk₂)) hkClaim
termination_by sizeOf t₁
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hk₁)
  simp_wf
  omega

/-- Uniqueness of the complete rooted execution tree: there is a unique
well-formed `MutTree` rooted at `root`, and it visits every row index
exactly once. -/
theorem rooted_tree_unique {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    (hbal : MutCallBalanced rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0) :
    ∃! t : MutTree rows,
      t.WellFormed ∧
      (rows[t.rootIdx]).claim = root ∧
      t.indices.Perm (List.finRange rows.length) := by
  obtain ⟨t, hwf, hroot, hperm⟩ := rooted_tree_complete hbal htiming hchar
  refine ⟨t, ⟨hwf, hroot, hperm⟩, fun t' ⟨hwf', hroot', _⟩ => ?_⟩
  exact wellFormed_eq_of_claim_inj (row_claim_injective hbal htiming hchar)
    hwf' hwf (hroot'.trans hroot.symm)

/-- Natural-number timestamp soundness for any well-formed complete execution
tree with `root.tIn = 0`:
1. Every active row `rows[i]` has exact natural interval `[a, b)` with
   `a < b ≤ totalOwnTicks`, `tIn = (a : F)`, and `tOut = (b : F)`.
2. Every RAM tick `(tNat, ts)` in `treeRamTimestamps t 0` satisfies
   `ts = (tNat : F)` and `1 ≤ tNat < totalOwnTicks`.
3. `treeRamTimestamps t 0` accounts for every `ramTick` across all active rows
   (exact permutation of field timestamps).
4. The natural timestamps in `treeRamTimestamps t 0` are strictly increasing
   (`List.Pairwise (· < ·)`), hence globally unique (`List.Nodup`), and the
   field-valued RAM timestamps across all active rows are globally `Nodup`. -/
theorem tree_nat_timestamps {Msg F : Type} [Field F]
    {rows : List (ActiveMutRow Msg F)} {root : CallClaim Msg F}
    {t : MutTree rows}
    (hwf : t.WellFormed)
    (hrootClaim : (rows[t.rootIdx]).claim = root)
    (hpermIdx : t.indices.Perm (List.finRange rows.length))
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hchar : ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum → (k : F) ≠ 0)
    (hrootZero : root.tIn = 0) :
    let total := (rows.map (·.ownTicks)).sum
    let ticks := treeRamTimestamps t 0
    (∀ i : Fin rows.length, ∃ a b : Nat,
      (rows[i]).claim.tIn = (a : F) ∧
      (rows[i]).claim.tOut = (b : F) ∧
      a < b ∧ b ≤ total) ∧
    (∀ p ∈ ticks, p.2 = (p.1 : F) ∧ 1 ≤ p.1 ∧ p.1 < total) ∧
    (ticks.map Prod.snd).Perm (rows.flatMap (·.ramTicks)) ∧
    (ticks.map Prod.fst).Pairwise (· < ·) ∧
    (ticks.map Prod.fst).Nodup ∧
    (ticks.map Prod.snd).Nodup ∧
    (rows.flatMap (·.ramTicks)).Nodup := by
  have hstart : (rows[t.rootIdx]).claim.tIn = (0 : F) + ((0 : Nat) : F) := by
    rw [hrootClaim, hrootZero]
    simp
  have hspec := treeWalkSpec_of_wellFormed htiming (0 : F) t hwf 0 hstart
  rcases hspec with ⟨hfin, _, _, hticks, hpw, hpermTicks, hnodesIdx, _, hnodesRng⟩
  have htot : t.totalOwnTicks = (rows.map (·.ownTicks)).sum := by
    rw [t.totalOwnTicks_eq_indices_sum, (hpermIdx.map _).sum_eq, map_getElem_finRange_comp]
  have hfinTot : (t.walkTree 0).1 = (rows.map (·.ownTicks)).sum := by
    omega
  have hticksClean : ∀ p ∈ treeRamTimestamps t 0,
      p.2 = (p.1 : F) ∧ 1 ≤ p.1 ∧ p.1 < (rows.map (·.ownTicks)).sum := by
    intro p hp
    have ⟨hlo, hhi, hval⟩ := hticks p hp
    exact ⟨by simpa using hval, hlo, by omega⟩
  have hpermAll : ((treeRamTimestamps t 0).map Prod.snd).Perm (rows.flatMap (·.ramTicks)) := by
    have hflat : (t.indices.flatMap fun i => (rows[i]).ramTicks).Perm
        ((List.finRange rows.length).flatMap fun i => (rows[i]).ramTicks) :=
      perm_flatMap (fun i => (rows[i]).ramTicks) hpermIdx
    have hfinFlat : ((List.finRange rows.length).flatMap fun i => (rows[i]).ramTicks) =
        rows.flatMap (·.ramTicks) := by
      rw [← List.flatMap_map (g := fun r : ActiveMutRow Msg F => r.ramTicks)
        (f := fun i : Fin rows.length => rows[i]), map_getElem_finRange]
    exact hpermTicks.trans (hfinFlat ▸ hflat)
  have hnodupNat : ((treeRamTimestamps t 0).map Prod.fst).Nodup :=
    hpw.imp (fun {a b} h => Nat.ne_of_lt h)
  have hnodupField : ((treeRamTimestamps t 0).map Prod.snd).Nodup := by
    rw [List.pairwise_iff_getElem] at hpw
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hltNe : ∀ (p q : Fin (treeRamTimestamps t 0).length), p.val < q.val →
        ((treeRamTimestamps t 0)[p]).2 ≠ ((treeRamTimestamps t 0)[q]).2 := by
      intro p q hpq heq
      have hlt : ((treeRamTimestamps t 0)[p]).1 < ((treeRamTimestamps t 0)[q]).1 := by
        have hlt' := hpw p.val q.val
          (by simpa [treeRamTimestamps] using p.isLt)
          (by simpa [treeRamTimestamps] using q.isLt) hpq
        simp only [List.getElem_map] at hlt'
        exact hlt'
      have hpSpec := hticksClean (treeRamTimestamps t 0)[p] (List.getElem_mem p.isLt)
      have hqSpec := hticksClean (treeRamTimestamps t 0)[q] (List.getElem_mem q.isLt)
      rw [hpSpec.1, hqSpec.1] at heq
      have hzero : ((((treeRamTimestamps t 0)[q]).1 - ((treeRamTimestamps t 0)[p]).1 : Nat) : F) =
          0 := by
        rw [Nat.cast_sub hlt.le, heq, sub_self]
      exact hchar _ (by omega) (by omega) hzero
    have hij' : ((treeRamTimestamps t 0)[i.val]'(by simpa using i.isLt)).2 =
        ((treeRamTimestamps t 0)[j.val]'(by simpa using j.isLt)).2 := by
      simpa using hij
    have hvne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hvne with hlt | hgt
    · exact hltNe ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩ hlt hij'
    · exact hltNe ⟨j.val, by simpa using j.isLt⟩ ⟨i.val, by simpa using i.isLt⟩ hgt hij'.symm
  refine ⟨?_, hticksClean, hpermAll, hpw, hnodupNat, hnodupField, hpermAll.nodup_iff.mp hnodupField⟩
  intro i
  have hiMem : i ∈ (t.walkNodes 0).2.map (fun x => x.2.2) := by
    rw [hnodesIdx]
    exact hpermIdx.mem_iff.mpr (List.mem_finRange i)
  obtain ⟨⟨a, b, idx⟩, hxMem, rfl⟩ := List.mem_map.mp hiMem
  have ⟨_, hlt, hhi, hIn, hOut⟩ := hnodesRng (a, b, idx) hxMem
  dsimp only at hlt hhi hIn hOut
  exact ⟨a, b, by simpa using hIn, by simpa using hOut, hlt, by omega⟩

/-! ## 6. Goldilocks Specialization -/

/-- Sum of `ownTicks` is bounded by `2^44` when `rows.length ≤ 2^39` and each
row consumes at most `32` own ticks. -/
theorem sum_ownTicks_le_of_bound {Msg F : Type}
    {rows : List (ActiveMutRow Msg F)}
    (hlen : rows.length ≤ 2 ^ 39)
    (hown : ∀ r ∈ rows, r.ownTicks ≤ 32) :
    (rows.map (·.ownTicks)).sum ≤ 2 ^ 44 := by
  have hsum : (rows.map (·.ownTicks)).sum ≤ rows.length * 32 := by
    clear hlen
    induction rows with
    | nil => simp
    | cons r rest ih =>
        have hr := hown r List.mem_cons_self
        have hrest := ih (fun x hx => hown x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
  calc (rows.map (·.ownTicks)).sum ≤ rows.length * 32 := hsum
    _ ≤ 2 ^ 39 * 32 := Nat.mul_le_mul_right 32 hlen
    _ = 2 ^ 44 := by norm_num

/-- Characteristic bound over Goldilocks (`p = 2^64 - 2^32 + 1`): no positive
integer up to `(rows.map (·.ownTicks)).sum ≤ 2^44` vanishes in `Goldilocks.F`. -/
theorem goldilocks_char_bound {Msg : Type}
    {rows : List (ActiveMutRow Msg Aiur.Library.U32.Goldilocks.F)}
    (hlen : rows.length ≤ 2 ^ 39)
    (hown : ∀ r ∈ rows, r.ownTicks ≤ 32) :
    ∀ k : Nat, 0 < k → k ≤ (rows.map (·.ownTicks)).sum →
      (k : Aiur.Library.U32.Goldilocks.F) ≠ 0 := by
  intro k hkpos hkle
  have h44 : k ≤ 2 ^ 44 := hkle.trans (sum_ownTicks_le_of_bound hlen hown)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hge := Nat.le_of_dvd hkpos hdvd
  unfold Aiur.Library.U32.Goldilocks.modulus at hge
  norm_num at h44
  omega

/-- End-to-end Goldilocks telescoping corollary: for `F := Goldilocks.F` with
`rows.length ≤ 2^39` and `∀ r ∈ rows, r.ownTicks ≤ 32` (`T_max ≤ 2^44`), exact
balance, valid timing, and `root.tIn = 0` yield a unique well-formed complete
execution tree with natural node intervals bounded by `2^44` and strictly
increasing, globally unique natural and field RAM timestamps. -/
theorem goldilocks_telescoping_bound {Msg : Type}
    {rows : List (ActiveMutRow Msg Aiur.Library.U32.Goldilocks.F)}
    {root : CallClaim Msg Aiur.Library.U32.Goldilocks.F}
    (hbal : MutCallBalanced rows root)
    (htiming : ∀ r ∈ rows, r.ValidTiming)
    (hlen : rows.length ≤ 2 ^ 39)
    (hown : ∀ r ∈ rows, r.ownTicks ≤ 32)
    (hrootZero : root.tIn = 0) :
    (rows.map (·.ownTicks)).sum ≤ 2 ^ 44 ∧
    ∃! t : MutTree rows,
      t.WellFormed ∧
      (rows[t.rootIdx]).claim = root ∧
      t.indices.Perm (List.finRange rows.length) ∧
      (∀ i : Fin rows.length, ∃ a b : Nat,
        (rows[i]).claim.tIn = (a : Aiur.Library.U32.Goldilocks.F) ∧
        (rows[i]).claim.tOut = (b : Aiur.Library.U32.Goldilocks.F) ∧
        a < b ∧ b ≤ (rows.map (·.ownTicks)).sum) ∧
      (∀ p ∈ treeRamTimestamps t 0,
        p.2 = (p.1 : Aiur.Library.U32.Goldilocks.F) ∧
        1 ≤ p.1 ∧ p.1 < (rows.map (·.ownTicks)).sum) ∧
      ((treeRamTimestamps t 0).map Prod.snd).Perm (rows.flatMap (·.ramTicks)) ∧
      ((treeRamTimestamps t 0).map Prod.fst).Pairwise (· < ·) ∧
      ((treeRamTimestamps t 0).map Prod.fst).Nodup ∧
      ((treeRamTimestamps t 0).map Prod.snd).Nodup ∧
      (rows.flatMap (·.ramTicks)).Nodup := by
  have hchar := goldilocks_char_bound hlen hown
  refine ⟨sum_ownTicks_le_of_bound hlen hown, ?_⟩
  obtain ⟨t, ⟨hwf, hroot, hperm⟩, huniq⟩ := rooted_tree_unique hbal htiming hchar
  have hnat := tree_nat_timestamps hwf hroot hperm htiming hchar hrootZero
  refine ⟨t, ⟨hwf, hroot, hperm, hnat⟩, fun t' ht' => ?_⟩
  exact huniq t' ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩

/-- Non-vacuity witness: a concrete 2-row interleaved Goldilocks trace where
the root executes a RAM tick, calls a child row that executes a RAM tick, and
then executes a second RAM tick, instantiating `mutCallBalanced_of_field_ledger`,
`exists_unique_matching`, `rooted_tree_unique`, `tree_nat_timestamps`, and
`goldilocks_telescoping_bound`. -/
theorem goldilocks_telescoping_nonvacuity :
    ∃ (rows : List (ActiveMutRow Nat Aiur.Library.U32.Goldilocks.F))
      (root : CallClaim Nat Aiur.Library.U32.Goldilocks.F),
      provideLedger rows - demandLedger rows root = 0 ∧
      MutCallBalanced rows root ∧
      (∀ r ∈ rows, r.ValidTiming) ∧
      rows.length ≤ 2 ^ 39 ∧
      (∀ r ∈ rows, r.ownTicks ≤ 32) ∧
      root.tIn = 0 ∧
      (∃! t : MutTree rows,
        t.WellFormed ∧
        (rows[t.rootIdx]).claim = root ∧
        t.indices.Perm (List.finRange rows.length) ∧
        (treeRamTimestamps t 0).map Prod.fst = [1, 3, 4]) := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let childClaim : CallClaim Nat GF := ⟨1, 2, 4⟩
  let rootClaim : CallClaim Nat GF := ⟨0, 0, 5⟩
  let rootRow : ActiveMutRow Nat GF :=
    ⟨rootClaim, [.ramTick 1, .mutCall childClaim, .ramTick 4]⟩
  let childRow : ActiveMutRow Nat GF :=
    ⟨childClaim, [.ramTick 3]⟩
  let rows : List (ActiveMutRow Nat GF) := [rootRow, childRow]
  have hrootMut : rootRow.mutCalls = [childClaim] := rfl
  have hchildMut : childRow.mutCalls = [] := rfl
  have hzero : provideLedger rows - demandLedger rows rootClaim = 0 := by
    rw [sub_eq_zero]
    simp [provideLedger, demandLedger, listLedger, rows, rootRow, childRow, hrootMut, hchildMut]
  have hbal : MutCallBalanced rows rootClaim :=
    mutCallBalanced_of_field_ledger (p := Aiur.Library.U32.Goldilocks.modulus)
      hzero (by unfold Aiur.Library.U32.Goldilocks.modulus; simp [rows])
      (by
        unfold Aiur.Library.U32.Goldilocks.modulus
        simp [rows, hrootMut, hchildMut])
  have htiming : ∀ r ∈ rows, r.ValidTiming := by
    intro r hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by norm_num [rootRow, rootClaim], by norm_num [rootRow, rootClaim, childClaim],
        by norm_num [childClaim], by norm_num [rootRow, rootClaim, ValidSteps]⟩
    · refine ⟨by norm_num [childRow, childClaim], by norm_num [childRow, childClaim, ValidSteps]⟩
  have hlen : rows.length ≤ 2 ^ 39 := by simp [rows]
  have hown : ∀ r ∈ rows, r.ownTicks ≤ 32 := by
    intro r hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · change 3 ≤ 32; omega
    · change 2 ≤ 32; omega
  have hrootZero : rootClaim.tIn = 0 := rfl
  have hgb := goldilocks_telescoping_bound hbal htiming hlen hown hrootZero
  obtain ⟨_, t, ⟨hwf, hrt, hperm, _⟩, huniq⟩ := hgb
  let t0 : MutTree rows := .node ⟨0, by simp [rows]⟩ [.node ⟨1, by simp [rows]⟩ []]
  have ht0Wf : t0.WellFormed := by
    simp [t0, MutTree.wellFormed_node, MutTree.rootIdx, rows, rootRow, childRow,
      hrootMut, hchildMut]
  have ht0Root : (rows[t0.rootIdx]).claim = rootClaim := rfl
  have ht0Perm : t0.indices.Perm (List.finRange rows.length) := by
    simp [t0, MutTree.indices_node, rows, List.finRange]
  have htt0 : t0 = t := huniq t0 ⟨ht0Wf, ht0Root, ht0Perm,
    tree_nat_timestamps ht0Wf ht0Root ht0Perm htiming (goldilocks_char_bound hlen hown) hrootZero⟩
  refine ⟨rows, rootClaim, hzero, hbal, htiming, hlen, hown, hrootZero, t0,
    ⟨ht0Wf, ht0Root, ht0Perm, ?_⟩, ?_⟩
  · simp [t0, treeRamTimestamps, MutTree.walkTree_node, walkStepsWith, rows, rootRow, childRow]
  · intro t' ⟨hwf', hrt', hperm', _⟩
    have ht'Eq : t' = t := huniq t' ⟨hwf', hrt', hperm',
      tree_nat_timestamps hwf' hrt' hperm' htiming (goldilocks_char_bound hlen hown) hrootZero⟩
    exact ht'Eq.trans htt0.symm

end Aiur.Mutable.Circuit.Telescoping
