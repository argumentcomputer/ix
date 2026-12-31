import Ix.Cert.Aggr.V7ReceiptExtraction

/-! # Checked traversal of the v7 receipt query list

The walk spends one unit of traversal credit per occurrence, including
identical requests in different slots. It rejects a missing or different
answer, an exhausted budget at a request and any unvisited children at
the depth limit. Nodes with no queries may still have children.

This accounts for the query list declared by the caller. Relating that
list to the work of a particular extractor remains a separate obligation.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child.ReceiptTree

open Ix.Cert.Aggr.RelativizedQrom

variable {X Y : Type*} {N : Type}

/-- Reachability in the child lists selected by a fixed database. -/
inductive Reached (childrenOf : N → List N) (root : N) : N → Prop where
  | root : Reached childrenOf root root
  | child {p c : N} : Reached childrenOf root p → c ∈ childrenOf p → Reached childrenOf root c

private theorem map_member {T : Type} {f : N → Option T} {xs : List N} {ys : List T} {y : T}
    (mapped : mapMOption f xs = some ys) (mem : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp only [mapMOption, Option.some.injEq] at mapped
    subst ys
    cases mem
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [mapMOption, hx] at mapped
    | some z =>
      cases hr : mapMOption f xs with
      | none => simp [mapMOption, hx, hr] at mapped
      | some zs =>
        simp only [mapMOption, hx, hr, Option.some.injEq] at mapped
        subst ys
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨i, hi, hit⟩ := ih hr tail
          exact ⟨i, List.mem_cons_of_mem _ hi, hit⟩

/-- Only reads reachable from this root contribute witnesses. The result
also holds for truncated extractions, where it says nothing about nodes
beyond the cutoff. -/
theorem valid_of_reached {T : Type}
    {read : (X → Option Y) → N → Option T} {next : (X → Option Y) → N → List N}
    {db : X → Option Y} {n : N} {d : Nat} {rose : ExtractedTree T} {valid : T → Prop}
    (found : extractFromDbGen read next db n d = some rose)
    (localOk : ∀ m, Reached (next db) n m → ∀ w, read db m = some w → valid w) :
    rose.AllValid valid := by
  suffices ∀ (j : Nat) (m : N) (t : ExtractedTree T), Reached (next db) n m →
      extractFromDbGen read next db m j = some t → t.AllValid valid from
    this d n rose .root found
  intro j
  induction j with
  | zero =>
    intro m t path hit
    cases hw : read db m with
    | none => simp [extractFromDbGen, hw] at hit
    | some w =>
      simp only [extractFromDbGen, hw, Option.map_some, Option.some.injEq] at hit
      subst t
      rw [ExtractedTree.AllValid]
      exact ⟨localOk m path w hw, fun _ h => by cases h⟩
  | succ j ih =>
    intro m t path hit
    cases hw : read db m with
    | none => simp [extractFromDbGen, hw] at hit
    | some w =>
      cases hm : mapMOption (fun c => extractFromDbGen read next db c j) (next db m) with
      | none => simp [extractFromDbGen, hw, hm] at hit
      | some ts =>
        simp only [extractFromDbGen, hw, hm, Option.some.injEq] at hit
        subst t
        rw [ExtractedTree.AllValid]
        refine ⟨localOk m path w hw, ?_⟩
        intro sub hsub
        obtain ⟨c, hc, hc'⟩ := map_member hm hsub
        exact ih c sub (.child path hc) hc'

/- The accumulator stores the trace in reverse order and the unused
traversal credit. A failed step stops the fold. -/
private abbrev Acc (X Y : Type*) := List (X × Y) × Nat

private def visitAll {α : Type*} (step : α → Acc X Y → Option (Acc X Y))
    (xs : List α) (start : Acc X Y) : Option (Acc X Y) :=
  xs.foldlM (fun s x => step x s) start

/-- Specification of a segment, relative to any starting credit and
previously recorded prefix. -/
private def Scans (step : Acc X Y → Option (Acc X Y)) (qs : List (X × Y)) (ok : Prop) : Prop :=
  ∀ start finish, step start = some finish ↔ ok ∧
    finish.1 = qs.reverse ++ start.1 ∧ qs.length + finish.2 = start.2

private theorem Scans.append {f g : Acc X Y → Option (Acc X Y)}
    {xs ys : List (X × Y)} {P Q : Prop} (first : Scans f xs P) (second : Scans g ys Q) :
    Scans (fun s => (f s).bind g) (xs ++ ys) (P ∧ Q) := by
  intro start finish
  rw [Option.bind_eq_some_iff, List.reverse_append, List.append_assoc, List.length_append]
  constructor
  · rintro ⟨mid, left, right⟩
    obtain ⟨hp, before, cost⟩ := (first _ _).mp left
    obtain ⟨hq, after, cost'⟩ := (second _ _).mp right
    exact ⟨⟨hp, hq⟩, by rw [after, before], by omega⟩
  · rintro ⟨⟨hp, hq⟩, log, cost⟩
    refine ⟨(xs.reverse ++ start.1, ys.length + finish.2),
      (first _ _).mpr ⟨hp, rfl, ?_⟩, (second _ _).mpr ⟨hq, log, rfl⟩⟩
    exact (Nat.add_assoc _ _ _).symm.trans cost

private theorem scans_all {α : Type*} {step : α → Acc X Y → Option (Acc X Y)}
    {entries : α → List (X × Y)} {P : α → Prop}
    (each : ∀ x, Scans (step x) (entries x) (P x)) (xs : List α) :
    Scans (visitAll step xs) (xs.flatMap entries) (∀ x ∈ xs, P x) := by
  induction xs with
  | nil =>
    rintro ⟨seen, credit⟩ ⟨log, left⟩
    simp [visitAll, eq_comm]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.forall_mem_cons]
    exact (each x).append ih

variable [DecidableEq Y]

private def charge (db : X → Option Y) (p : X × Y) : Acc X Y → Option (Acc X Y)
  | (_, 0) => none
  | (seen, credit + 1) =>
    if db p.1 = some p.2 then some (p :: seen, credit) else none

private theorem charge_spec (db : X → Option Y) (p : X × Y) :
    Scans (charge db p) [p] (db p.1 = some p.2) := by
  rintro ⟨seen, _ | credit⟩ ⟨log, left⟩
  · simp [charge]
  · by_cases h : db p.1 = some p.2 <;> simp [charge, h, Nat.add_comm, eq_comm]

private theorem scans_queries (db : X → Option Y) (qs : List (X × Y)) :
    Scans (visitAll (charge db) qs) qs (∀ p ∈ qs, db p.1 = some p.2) := by
  simpa using scans_all (entries := fun p => [p]) (charge_spec db) qs

private def visit (next : (X → Option Y) → N → List N) (queries : N → List (X × Y))
    (db : X → Option Y) : Nat → N → Acc X Y → Option (Acc X Y)
  | 0, n, s =>
    if (next db n).isEmpty then visitAll (charge db) (queries n) s else none
  | d + 1, n, s =>
    (visitAll (charge db) (queries n) s).bind fun mid =>
      visitAll (visit next queries db d) (next db n) mid

private theorem visit_spec (next : (X → Option Y) → N → List N) (queries : N → List (X × Y))
    (db : X → Option Y) (d : Nat) (n : N) :
    Scans (visit next queries db d n) (treeQueryList next queries db n d)
      (TreePreimagesInDbGen next queries db n d ∧ Full (next db) n d) := by
  induction d generalizing n with
  | zero =>
    intro start finish
    cases h : next db n with
    | nil =>
      simpa [visit, h, treeQueryList, TreePreimagesInDbGen, Full] using
        scans_queries db (queries n) start finish
    | cons c cs => simp [visit, h, Full]
  | succ d ih =>
    intro start finish
    rw [visit, treeQueryList, TreePreimagesInDbGen, Full]
    simpa only [forall_and, and_assoc] using
      (scans_queries db (queries n)).append (scans_all ih (next db n)) start finish

/-- Visit the declared requests in preorder. Return their ordered list and
the exact unspent traversal credit. The verifier credit is separate. -/
def walk (next : (X → Option Y) → N → List N) (queries : N → List (X × Y))
    (budget : V7VerifierQueryBudget) (db : X → Option Y) (n : N) (d : Nat) :
    Option (List (X × Y) × Nat) :=
  (visit next queries db d n ([], budget.nvTreeResolve)).map fun s => (s.1.reverse, s.2)

/-- Successful traversal preserves both the list order and the exact
number of occurrences. Conversely every full, accounted tree succeeds
with these outputs. -/
theorem walk_eq_some_iff (next : (X → Option Y) → N → List N) (queries : N → List (X × Y))
    (budget : V7VerifierQueryBudget) (db : X → Option Y) (n : N) (d : Nat)
    {qs : List (X × Y)} {credit : Nat} :
    walk next queries budget db n d = some (qs, credit) ↔
      DynamicTreeResolveAccounted next queries budget db n d ∧ Full (next db) n d ∧
      qs = treeQueryList next queries db n d ∧ qs.length + credit = budget.nvTreeResolve := by
  rw [walk, Option.map_eq_some_iff]
  constructor
  · rintro ⟨state, done, eq⟩
    obtain ⟨⟨recorded, full⟩, log, cost⟩ := (visit_spec next queries db d n _ _).mp done
    simp only [List.append_nil] at log
    simp only [log, List.reverse_reverse, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨⟨Nat.le.intro cost, recorded⟩, full, rfl, cost⟩
  · rintro ⟨⟨_, recorded⟩, full, rfl, cost⟩
    refine ⟨((treeQueryList next queries db n d).reverse, credit),
      (visit_spec next queries db d n _ _).mpr ⟨⟨recorded, full⟩, ?_, cost⟩, ?_⟩
    · exact (List.append_nil _).symm
    · simp only [List.reverse_reverse]

/-- A single successful run decides both required traversal premises. -/
theorem walk_iff (next : (X → Option Y) → N → List N) (queries : N → List (X × Y))
    (budget : V7VerifierQueryBudget) (db : X → Option Y) (n : N) (d : Nat) :
    (walk next queries budget db n d).isSome = true ↔
      DynamicTreeResolveAccounted next queries budget db n d ∧ Full (next db) n d := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨qs, credit⟩, pass⟩
    obtain ⟨ok, full, _⟩ := (walk_eq_some_iff next queries budget db n d).mp pass
    exact ⟨ok, full⟩
  · rintro ⟨ok, full⟩
    exact ⟨(treeQueryList next queries db n d,
        budget.nvTreeResolve - treeQueryCount next queries db n d),
      (walk_eq_some_iff next queries budget db n d).mpr ⟨ok, full, rfl, Nat.add_sub_of_le ok.1⟩⟩

/-- The residual event can be tested with the same walk. -/
theorem walk_eq_none_iff (next : (X → Option Y) → N → List N) (queries : N → List (X × Y))
    (budget : V7VerifierQueryBudget) (db : X → Option Y) (n : N) (d : Nat) :
    walk next queries budget db n d = none ↔
      ¬ (DynamicTreeResolveAccounted next queries budget db n d ∧ Full (next db) n d) := by
  rw [← walk_iff next queries budget db n d]
  cases walk next queries budget db n d <;> simp

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.valid_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valid_of_reached

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_eq_some_iff

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.walk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_iff

/-- info: 'Ix.Cert.Aggr.V7Child.ReceiptTree.walk_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms walk_eq_none_iff

/- The second child has no local requests but still has two children.
Node 1 occurs three times and node 3 repeats a request in its own list. -/
section

private def branches (db : Bool → Option Bool) : Nat → List Nat
  | 0 => if db false = some true then [1, 2, 1] else []
  | 2 => [1, 3]
  | _ => []

private def requests : Nat → List (Bool × Bool)
  | 0 => [(false, true)]
  | 1 => [(true, false)]
  | 3 => [(false, true), (false, true)]
  | _ => []

private def replies (x : Bool) := some (!x)

example : walk branches requests ⟨0, 8⟩ replies 0 2 =
    some ([(false, true), (true, false), (true, false),
      (false, true), (false, true), (true, false)], 2) := rfl

example : walk branches requests ⟨0, 6⟩ replies 0 3 =
    some ([(false, true), (true, false), (true, false),
      (false, true), (false, true), (true, false)], 0) := rfl

example : walk branches requests ⟨7, 5⟩ replies 0 2 = none := rfl
example : walk branches requests ⟨0, 6⟩ replies 0 1 = none := rfl
example : walk branches requests ⟨0, 6⟩ (fun x => if x then none else some true) 0 2 = none := rfl
example : walk branches requests ⟨0, 6⟩ (fun _ => some true) 0 2 = none := rfl
example : walk branches requests ⟨0, 0⟩ replies 4 0 = some ([], 0) := rfl
example : walk branches requests ⟨0, 0⟩ replies 2 0 = none := rfl

end

end Ix.Cert.Aggr.V7Child.ReceiptTree
