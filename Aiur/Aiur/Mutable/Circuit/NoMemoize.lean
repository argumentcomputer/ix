import Aiur.Library.U32.Goldilocks
import Aiur.Mutable.Circuit.OfflineRam
import Aiur.Mutable.Circuit.Telescoping
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option backward.do.legacy false

/-!
# Cycle-Free Pure Derivation under Global `no_memoize`

Soundness of pure-chip LogUp call accounting under global `no_memoize`, where
every active pure row provides its claim with fixed unit multiplicity (`1`, with
no free multiplicity column) and sends each subcall with multiplicity `1`.
Because every pure row consumes one unit of supply for its own claim, a cycle of
pure rows cannot self-support any externally demanded root — no `Depth` pass and
no timestamps are needed on pure chips, even for arbitrarily recursive pure
functions and even when the trace contains detached ghost cycles.

Main results:

1. `nat_balance_of_field_balance`: lifts pointwise field-valued LogUp balance
   `provideLedger rows m = demandLedger rows roots isMap m` on non-map messages
   to exact `Nat` count equality under `OfflineRam.SmallCast`.
2. `noMemoize_pureTree_of_natBalance`: if every non-map message's pure-row
   supply is at least its total non-map demand from `roots` and all row
   subcalls, then every demanded root has a finite acyclic `PureTree`
   derivation (proved by strong induction on `rows.length`).
3. `noMemoize_pureTree_of_fieldLedger`: composes `nat_balance_of_field_balance`
   and `noMemoize_pureTree_of_natBalance` over any field `F` with `SmallCast`.
4. `noMemoize_pureTree_goldilocks`: concrete Goldilocks specialization
   (`rows.length ≤ 2^39`, `roots.length ≤ 2^39`, `r.subcalls.length ≤ 2^16`)
   with no characteristic hypothesis.
5. `noMemoize_pureTree_goldilocks_nonvacuity`: concrete recursive Goldilocks
   witness (`fib(3)` with a map claim `fib(0)`, duplicated unit-multiplicity
   `fib(1)` rows, and a detached ghost self-loop `fib(99) → [fib(99)]`).
-/

namespace Aiur.Mutable.Circuit.NoMemoize

/-! ## 1. Pure Rows and Finite Acyclic Derivation Trees -/

/-- An active pure-chip row providing `claim` with fixed multiplicity `1`
(global `no_memoize`) and issuing each message in `subcalls` with multiplicity
`1`. -/
structure PureRow (Msg : Type) where
  claim : Msg
  subcalls : List Msg
  deriving DecidableEq, Repr

/-- Finite acyclic derivation tree for a pure claim `m`, justified either by an
external precommitted map/table (`IsMap m`) or by an active pure row `r ∈ rows`
whose subcalls all admit finite acyclic derivation trees. -/
inductive PureTree {Msg : Type} (IsMap : Msg → Prop) (rows : List (PureRow Msg)) :
    Msg → Prop where
  | map {m : Msg} (hm : IsMap m) : PureTree IsMap rows m
  | row {r : PureRow Msg} (hmem : r ∈ rows)
      (children : ∀ c ∈ r.subcalls, PureTree IsMap rows c) :
      PureTree IsMap rows r.claim

theorem PureTree.mono {Msg : Type} {IsMap : Msg → Prop}
    {rows₁ rows₂ : List (PureRow Msg)} (hsub : ∀ r ∈ rows₁, r ∈ rows₂)
    {m : Msg} (ht : PureTree IsMap rows₁ m) :
    PureTree IsMap rows₂ m := by
  induction ht with
  | map hm => exact .map hm
  | row hmem _ ih => exact .row (hsub _ hmem) ih

theorem PureTree.imp_map {Msg : Type} {IsMap₁ IsMap₂ : Msg → Prop}
    {rows : List (PureRow Msg)} (himp : ∀ m, IsMap₁ m → IsMap₂ m)
    {m : Msg} (ht : PureTree IsMap₁ rows m) :
    PureTree IsMap₂ rows m := by
  induction ht with
  | map hm => exact .map (himp _ hm)
  | row hmem _ ih => exact .row hmem ih

/-! ## 2. Pure-Chip LogUp Ledgers and Field-to-Nat Bridge -/

/-- Field-valued LogUp provide ledger: each active pure row supplies `r.claim`
with fixed multiplicity `1`. -/
noncomputable def provideLedger {Msg F : Type} [AddCommMonoid F] [One F]
    (rows : List (PureRow Msg)) : Msg →₀ F :=
  Telescoping.listLedger (rows.map (·.claim))

/-- Field-valued LogUp demand ledger: sums unit point masses over all non-map
messages (`isMap c = false`) in `roots ++ rows.flatMap (·.subcalls)`. -/
noncomputable def demandLedger {Msg F : Type} [AddCommMonoid F] [One F]
    (rows : List (PureRow Msg)) (roots : List Msg) (isMap : Msg → Bool) : Msg →₀ F :=
  Telescoping.listLedger ((roots ++ rows.flatMap (·.subcalls)).filter (fun c => !isMap c))

theorem provideLedger_eq_sum {Msg F : Type} [AddCommMonoid F] [One F]
    (rows : List (PureRow Msg)) :
    provideLedger (F := F) rows =
      (rows.map fun r => Finsupp.single r.claim (1 : F)).sum := by
  simp [provideLedger, Telescoping.listLedger, List.map_map, Function.comp_def]

private theorem count_map_eq_countP {α β : Type} [DecidableEq β]
    (xs : List α) (f : α → β) (b : β) :
    (xs.map f).count b = xs.countP (fun x => f x == b) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, ih]

private theorem count_filter_eq_countP {α : Type} [DecidableEq α]
    (xs : List α) (p : α → Bool) (a : α) :
    (xs.filter p).count a = xs.countP (fun c => p c && c == a) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases hp : p x with
    | false =>
      simp [ih]
    | true =>
      simp only [↓reduceIte, Bool.true_and, List.count_cons, ih]

theorem provideLedger_apply {Msg F : Type} [DecidableEq Msg] [AddCommMonoidWithOne F]
    (rows : List (PureRow Msg)) (m : Msg) :
    provideLedger (F := F) rows m = (rows.countP (·.claim == m) : F) := by
  rw [provideLedger, Telescoping.listLedger_apply, count_map_eq_countP]

theorem demandLedger_apply {Msg F : Type} [DecidableEq Msg] [AddCommMonoidWithOne F]
    (rows : List (PureRow Msg)) (roots : List Msg) (isMap : Msg → Bool) (m : Msg) :
    demandLedger (F := F) rows roots isMap m =
      ((roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) : F) := by
  rw [demandLedger, Telescoping.listLedger_apply, count_filter_eq_countP]

/-- Lift field-valued LogUp balance on non-map messages to exact `Nat` count
equality under `OfflineRam.SmallCast`. -/
theorem nat_balance_of_field_balance {Msg F : Type} [DecidableEq Msg] [Field F]
    {isMap : Msg → Bool} {rows : List (PureRow Msg)} {roots : List Msg}
    (hSmall : OfflineRam.SmallCast F
      (max rows.length (roots.length + (rows.flatMap (·.subcalls)).length) + 1))
    (hbal : ∀ m : Msg, isMap m = false →
      provideLedger (F := F) rows m = demandLedger (F := F) rows roots isMap m) :
    ∀ m : Msg, isMap m = false →
      rows.countP (·.claim == m) =
        (roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) := by
  intro m hm
  have hEq : (rows.countP (·.claim == m) : F) =
      ((roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) : F) := by
    simpa [provideLedger_apply, demandLedger_apply] using hbal m hm
  have hSup : rows.countP (·.claim == m) <
      max rows.length (roots.length + (rows.flatMap (·.subcalls)).length) + 1 := by
    have hle : rows.countP (·.claim == m) ≤ rows.length := List.countP_le_length
    omega
  have hDem : (roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) <
      max rows.length (roots.length + (rows.flatMap (·.subcalls)).length) + 1 := by
    have hle : (roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) ≤
        (roots ++ rows.flatMap (·.subcalls)).length := List.countP_le_length
    rw [List.length_append] at hle
    omega
  exact OfflineRam.smallCast_inj hSmall hSup hDem hEq

/-- Global ledger difference version of `nat_balance_of_field_balance`. -/
theorem nat_balance_of_field_ledger_zero {Msg F : Type} [DecidableEq Msg] [Field F]
    {isMap : Msg → Bool} {rows : List (PureRow Msg)} {roots : List Msg}
    (hSmall : OfflineRam.SmallCast F
      (max rows.length (roots.length + (rows.flatMap (·.subcalls)).length) + 1))
    (hzero : provideLedger (F := F) rows - demandLedger (F := F) rows roots isMap = 0) :
    ∀ m : Msg, isMap m = false →
      rows.countP (·.claim == m) =
        (roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) := by
  refine nat_balance_of_field_balance hSmall fun m _ => ?_
  have heq : provideLedger (F := F) rows = demandLedger (F := F) rows roots isMap :=
    sub_eq_zero.mp hzero
  exact congrArg (fun f => f m) heq

/-! ## 3. Cycle-Free Pure Derivation Theorem (No Depth, No Timestamps) -/

/-- **Cycle-Free Pure Derivation Theorem under Global `no_memoize`.**

Given any finite list of unit-multiplicity pure rows `rows` and demanded roots
`roots` such that for every non-map message `m` its pure-row supply is at least
its total non-map demand from `roots` and all row subcalls, every demanded root
admits a finite acyclic `PureTree` derivation — even for arbitrarily recursive
pure functions and even when `rows` contains detached self-looping ghost rows. -/
theorem noMemoize_pureTree_of_natBalance {Msg : Type} [DecidableEq Msg]
    {isMap : Msg → Bool} {rows : List (PureRow Msg)} {roots : List Msg}
    (hbal : ∀ m : Msg, isMap m = false →
      (roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) ≤
        rows.countP (·.claim == m)) :
    ∀ m ∈ roots, PureTree (fun x => isMap x = true) rows m := by
  suffices h : ∀ n : Nat, ∀ (rows : List (PureRow Msg)) (roots : List Msg),
      rows.length = n →
      (∀ m : Msg, isMap m = false →
        (roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) ≤
          rows.countP (·.claim == m)) →
      ∀ m ∈ roots, PureTree (fun x => isMap x = true) rows m from
    h rows.length rows roots rfl hbal
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro rows roots hlen hbal m hmMem
    cases hMap : isMap m with
    | true => exact .map hMap
    | false =>
      have hDemPos : 0 < (roots ++ rows.flatMap (·.subcalls)).countP
          (fun c => !isMap c && c == m) := by
        rw [List.countP_pos_iff]
        exact ⟨m, List.mem_append_left _ hmMem, by simp [hMap]⟩
      have hSupPos : 0 < rows.countP (·.claim == m) :=
        Nat.lt_of_lt_of_le hDemPos (hbal m hMap)
      obtain ⟨r, hrMem, hrClaim⟩ := List.countP_pos_iff.mp hSupPos
      have hrEq : r.claim = m := beq_iff_eq.mp hrClaim
      obtain ⟨l₁, l₂, hrowsEq⟩ := List.append_of_mem hrMem
      obtain ⟨u₁, u₂, hrootsEq⟩ := List.append_of_mem hmMem
      let rows' : List (PureRow Msg) := l₁ ++ l₂
      let roots' : List Msg := r.subcalls ++ (u₁ ++ u₂)
      have hlen' : rows'.length < n := by
        rw [← hlen, hrowsEq]
        simp [rows']
      have hbal' : ∀ k : Msg, isMap k = false →
          (roots' ++ rows'.flatMap (·.subcalls)).countP (fun c => !isMap c && c == k) ≤
            rows'.countP (·.claim == k) := by
        intro k hk
        let q : Msg → Bool := fun c => !isMap c && c == k
        have hOld := hbal k hk
        have hSupSplit : rows.countP (·.claim == k) =
            rows'.countP (·.claim == k) + (if (m == k) then 1 else 0) := by
          rw [hrowsEq]
          simp [rows', List.countP_append, List.countP_cons, hrEq]
          omega
        have hFlatSplit : (rows.flatMap (·.subcalls)).countP q =
            (r.subcalls).countP q + (rows'.flatMap (·.subcalls)).countP q := by
          rw [hrowsEq]
          simp [rows', List.flatMap_append, List.flatMap_cons, List.countP_append]
          omega
        have hRootsSplit : roots.countP q =
            (u₁ ++ u₂).countP q + (if (m == k) then 1 else 0) := by
          rw [hrootsEq]
          simp [q, hMap, List.countP_append, List.countP_cons]
          omega
        have hDemOld : (roots ++ rows.flatMap (·.subcalls)).countP q =
            (roots' ++ rows'.flatMap (·.subcalls)).countP q + (if (m == k) then 1 else 0) := by
          rw [List.countP_append, hRootsSplit, hFlatSplit]
          simp only [roots', List.countP_append]
          omega
        change (roots' ++ rows'.flatMap (·.subcalls)).countP q ≤ rows'.countP (·.claim == k)
        change (roots ++ rows.flatMap (·.subcalls)).countP q ≤ rows.countP (·.claim == k) at hOld
        omega
      have hSub : ∀ x ∈ rows', x ∈ rows := by
        intro x hx
        rw [hrowsEq]
        rcases List.mem_append.mp hx with hx₁ | hx₂
        · exact List.mem_append_left _ hx₁
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx₂)
      have hChildren : ∀ c ∈ r.subcalls, PureTree (fun x => isMap x = true) rows c := by
        intro c hc
        have hcRoot : c ∈ roots' := List.mem_append_left _ hc
        have hTree' := ih rows'.length hlen' rows' roots' rfl hbal' c hcRoot
        exact hTree'.mono hSub
      rw [← hrEq]
      exact .row hrMem hChildren

/-- End-to-end pure derivation soundness from field-valued LogUp balance under
`OfflineRam.SmallCast`. -/
theorem noMemoize_pureTree_of_fieldLedger {Msg F : Type} [DecidableEq Msg] [Field F]
    {isMap : Msg → Bool} {rows : List (PureRow Msg)} {roots : List Msg}
    (hSmall : OfflineRam.SmallCast F
      (max rows.length (roots.length + (rows.flatMap (·.subcalls)).length) + 1))
    (hbal : ∀ m : Msg, isMap m = false →
      provideLedger (F := F) rows m = demandLedger (F := F) rows roots isMap m) :
    ∀ m ∈ roots, PureTree (fun x => isMap x = true) rows m := by
  have hNat := nat_balance_of_field_balance hSmall hbal
  exact noMemoize_pureTree_of_natBalance fun m hm => (hNat m hm).ge

/-- Global ledger-difference wrapper for `noMemoize_pureTree_of_fieldLedger`. -/
theorem noMemoize_pureTree_of_fieldLedger_zero {Msg F : Type} [DecidableEq Msg] [Field F]
    {isMap : Msg → Bool} {rows : List (PureRow Msg)} {roots : List Msg}
    (hSmall : OfflineRam.SmallCast F
      (max rows.length (roots.length + (rows.flatMap (·.subcalls)).length) + 1))
    (hzero : provideLedger (F := F) rows - demandLedger (F := F) rows roots isMap = 0) :
    ∀ m ∈ roots, PureTree (fun x => isMap x = true) rows m := by
  refine noMemoize_pureTree_of_fieldLedger hSmall fun m _ => ?_
  have heq : provideLedger (F := F) rows = demandLedger (F := F) rows roots isMap :=
    sub_eq_zero.mp hzero
  exact congrArg (fun f => f m) heq

/-! ## 4. Goldilocks Specialization and Non-Vacuity Witness -/

private theorem flatMap_length_le_mul {α β : Type} {xs : List α} {f : α → List β} {B : Nat}
    (hf : ∀ x ∈ xs, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hf x List.mem_cons_self
    have hrest := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have hmul : (rest.length + 1) * B = rest.length * B + B := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Concrete Goldilocks pure derivation soundness when total rows and total
demands are below `2^63` (discharging `SmallCast` with no characteristic
hypothesis). -/
theorem noMemoize_pureTree_goldilocks_of_bound {Msg : Type} [DecidableEq Msg]
    {isMap : Msg → Bool} {rows : List (PureRow Msg)} {roots : List Msg}
    (hRows : rows.length < 2 ^ 63)
    (hDemands : roots.length + (rows.flatMap (·.subcalls)).length < 2 ^ 63)
    (hbal : ∀ m : Msg, isMap m = false →
      provideLedger (F := Aiur.Library.U32.Goldilocks.F) rows m =
        demandLedger (F := Aiur.Library.U32.Goldilocks.F) rows roots isMap m) :
    ∀ m ∈ roots, PureTree (fun x => isMap x = true) rows m := by
  have hMod : max rows.length (roots.length + (rows.flatMap (·.subcalls)).length) + 1 ≤
      Aiur.Library.U32.Goldilocks.modulus := by
    have h63 : 2 ^ 63 ≤ Aiur.Library.U32.Goldilocks.modulus := by
      norm_num [Aiur.Library.U32.Goldilocks.modulus]
    omega
  exact noMemoize_pureTree_of_fieldLedger
    (OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus hMod) hbal

/-- Concrete Goldilocks pure derivation soundness under standard trace bounds:
`rows.length ≤ 2^39`, `roots.length ≤ 2^39`, and `r.subcalls.length ≤ 2^16`
for every active pure row (`totalDemands ≤ 2^39 + 2^55 < 2^63 < p`). -/
theorem noMemoize_pureTree_goldilocks {Msg : Type} [DecidableEq Msg]
    {isMap : Msg → Bool} {rows : List (PureRow Msg)} {roots : List Msg}
    (hRows : rows.length ≤ 2 ^ 39)
    (hRoots : roots.length ≤ 2 ^ 39)
    (hSubcalls : ∀ r ∈ rows, r.subcalls.length ≤ 2 ^ 16)
    (hbal : ∀ m : Msg, isMap m = false →
      provideLedger (F := Aiur.Library.U32.Goldilocks.F) rows m =
        demandLedger (F := Aiur.Library.U32.Goldilocks.F) rows roots isMap m) :
    ∀ m ∈ roots, PureTree (fun x => isMap x = true) rows m := by
  have hFlat : (rows.flatMap (·.subcalls)).length ≤ rows.length * 2 ^ 16 :=
    flatMap_length_le_mul hSubcalls
  have hMul : rows.length * 2 ^ 16 ≤ 2 ^ 39 * 2 ^ 16 :=
    Nat.mul_le_mul_right (2 ^ 16) hRows
  have hBound1 : rows.length < 2 ^ 63 := by omega
  have hBound2 : roots.length + (rows.flatMap (·.subcalls)).length < 2 ^ 63 := by
    have hPow : 2 ^ 39 + 2 ^ 39 * 2 ^ 16 < 2 ^ 63 := by norm_num
    omega
  exact noMemoize_pureTree_goldilocks_of_bound hBound1 hBound2 hbal

/-- Non-vacuity witness: a concrete recursive Goldilocks trace computing
`fib(3) → [fib(2), fib(1)]`, `fib(2) → [fib(1), fib(0)]` (where `fib(0)` is a
map claim and `fib(1)` is served by two unit-multiplicity rows) together with a
detached ghost self-loop `fib(99) → [fib(99)]`, instantiating
`noMemoize_pureTree_goldilocks` to derive `PureTree` for `fib(3)`. -/
theorem noMemoize_pureTree_goldilocks_nonvacuity :
    ∃ (isMap : Nat → Bool) (rows : List (PureRow Nat)) (roots : List Nat),
      (⟨99, [99]⟩ : PureRow Nat) ∈ rows ∧
      3 ∈ roots ∧
      rows.length ≤ 2 ^ 39 ∧
      roots.length ≤ 2 ^ 39 ∧
      (∀ r ∈ rows, r.subcalls.length ≤ 2 ^ 16) ∧
      provideLedger (F := Aiur.Library.U32.Goldilocks.F) rows -
        demandLedger (F := Aiur.Library.U32.Goldilocks.F) rows roots isMap = 0 ∧
      PureTree (fun x => isMap x = true) rows 3 := by
  let GF := Aiur.Library.U32.Goldilocks.F
  let isMap : Nat → Bool := fun n => n == 0
  let r3 : PureRow Nat := ⟨3, [2, 1]⟩
  let r2 : PureRow Nat := ⟨2, [1, 0]⟩
  let r1a : PureRow Nat := ⟨1, []⟩
  let r1b : PureRow Nat := ⟨1, []⟩
  let rGhost : PureRow Nat := ⟨99, [99]⟩
  let rows : List (PureRow Nat) := [r3, r2, r1a, r1b, rGhost]
  let roots : List Nat := [3]
  have hRows : rows.length ≤ 2 ^ 39 := by simp [rows]
  have hRoots : roots.length ≤ 2 ^ 39 := by simp [roots]
  have hSubcalls : ∀ r ∈ rows, r.subcalls.length ≤ 2 ^ 16 := by
    intro r hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [r3, r2, r1a, r1b, rGhost]
  have hZero : provideLedger (F := GF) rows - demandLedger (F := GF) rows roots isMap = 0 := by
    rw [sub_eq_zero]
    ext m
    rw [provideLedger_apply, demandLedger_apply]
    have hCount : rows.countP (·.claim == m) =
        (roots ++ rows.flatMap (·.subcalls)).countP (fun c => !isMap c && c == m) := by
      simp only [rows, roots, r3, r2, r1a, r1b, rGhost, isMap,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.countP_cons, List.countP_nil]
      by_cases h3 : 3 = m
      · subst h3; decide
      · by_cases h2 : 2 = m
        · subst h2; decide
        · by_cases h1 : 1 = m
          · subst h1; decide
          · by_cases h99 : 99 = m
            · subst h99; decide
            · simp [beq_false_of_ne h3, beq_false_of_ne h2, beq_false_of_ne h1,
                beq_false_of_ne h99]
    rw [hCount]
  have hBal : ∀ m : Nat, isMap m = false →
      provideLedger (F := GF) rows m = demandLedger (F := GF) rows roots isMap m := by
    intro m _
    have hEq := sub_eq_zero.mp hZero
    exact congrArg (fun f => f m) hEq
  have hTree : PureTree (fun x => isMap x = true) rows 3 :=
    noMemoize_pureTree_goldilocks hRows hRoots hSubcalls hBal 3 (by simp [roots])
  exact ⟨isMap, rows, roots, by simp [rows, rGhost], by simp [roots],
    hRows, hRoots, hSubcalls, hZero, hTree⟩

end Aiur.Mutable.Circuit.NoMemoize
