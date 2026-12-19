import Aiur.AST
import Std.Data.HashMap

namespace Aiur

/-- Check duplicates in groups with the same key. The key need not be injective:
full row equality is still checked within each group. This needs only decidable
equality, even when the field has no order or hash function. -/
def nodupByKey [DecidableEq α] [DecidableEq β] (key : α → β) : List α → Bool
  | [] => true
  | row :: rows =>
      let groups := rows.partition (fun value => decide (key value = key row))
      decide (row :: groups.1).Nodup && nodupByKey key groups.2
termination_by rows => rows.length
decreasing_by
  simp only [List.partition_eq_filter_filter]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem nodupByKey_eq [DecidableEq α] [DecidableEq β] (key : α → β) (rows : List α) :
    nodupByKey key rows = decide rows.Nodup := by
  cases rows with
  | nil => simp [nodupByKey]
  | cons row rows =>
      let p := fun value => decide (key value = key row)
      have separate : ∀ a ∈ row :: rows.filter p, ∀ b ∈ rows.filter (fun x => !p x), a ≠ b := by
        intro a ha b hb same
        subst b
        have no : key a ≠ key row := by simpa [p] using (List.mem_filter.mp hb).2
        rcases List.mem_cons.mp ha with rfl | ha
        · exact no rfl
        · exact no (by simpa [p] using (List.mem_filter.mp ha).2)
      have perm := (List.filter_append_perm p rows).cons row
      have equiv : (row :: rows).Nodup ↔
          (row :: rows.filter p).Nodup ∧ (rows.filter (fun x => !p x)).Nodup := by
        rw [← perm.nodup_iff]
        rw [← List.cons_append, List.nodup_append]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, separate⟩⟩
      simp only [nodupByKey, List.partition_eq_filter_filter]
      rw [nodupByKey_eq key]
      simp only [equiv, Bool.decide_and]
      rfl
termination_by rows.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The first argument partitions Cartesian-product input tables into small
groups. It is only an optimization key; every complete row is compared. -/
def tableRowKey : Constant α → Constant α
  | .tuple (first :: _) => first
  | value => value

def tableRowsNodup [DecidableEq α] (rows : List (Constant α)) : Bool :=
  match rows with
  | .tuple [_] :: _ => decide rows.Nodup
  | _ => nodupByKey tableRowKey rows

@[simp] theorem tableRowsNodup_eq [DecidableEq α] (rows : List (Constant α)) :
    tableRowsNodup rows = decide rows.Nodup :=
  by unfold tableRowsNodup; split <;> simp [nodupByKey_eq]

private def nodupTasks [DecidableEq α] : List α → List (Task Bool)
  | [] => []
  | row :: rows => (Task.spawn fun _ => decide (row ∉ rows)) :: nodupTasks rows

private def parallelNodup [DecidableEq α] (rows : List α) : Bool :=
  (nodupTasks rows).all fun result => result.get

private theorem parallelNodup_eq [DecidableEq α] (rows : List α) :
    parallelNodup rows = decide rows.Nodup := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      change (decide (row ∉ rows) && parallelNodup rows) = decide (row :: rows).Nodup
      rw [ih]
      simp only [List.nodup_cons, Bool.decide_and]

private def scalarRow (value : α) : Constant α := .tuple [.field value]

/-- The round-trip check permits scalar comparison without sharing nested
row objects between workers. Non-scalar rows retain the general check. -/
private def scalarRowsNodup [DecidableEq α] (rows : List (Constant α))
    (values : List α) : Bool :=
  if rows = values.map scalarRow then parallelNodup values else decide rows.Nodup

private theorem scalarRowsNodup_eq [DecidableEq α] (rows : List (Constant α))
    (values : List α) : scalarRowsNodup rows values = decide rows.Nodup := by
  unfold scalarRowsNodup
  split
  next h =>
    rw [parallelNodup_eq, h]
    simp [List.Nodup, List.pairwise_map, scalarRow]
  · rfl

/-- Large unary tables share immutable scalar suffixes between independent
membership checks. Small tables avoid task-allocation overhead. -/
private def tableRowsNodupParallel [DecidableEq α] (rows : List (Constant α)) : Bool :=
  match rows with
  | .tuple [_] :: _ =>
      if rows.length ≤ 1024 then decide rows.Nodup else
      scalarRowsNodup rows (rows.filterMap fun | .tuple [.field value] => some value | _ => none)
  | _ => nodupByKey tableRowKey rows

private theorem tableRowsNodupParallel_eq [DecidableEq α] (rows : List (Constant α)) :
    tableRowsNodupParallel rows = decide rows.Nodup := by
  unfold tableRowsNodupParallel
  split
  · split
    · rfl
    · exact scalarRowsNodup_eq _ _
  · exact nodupByKey_eq _ _

@[csimp] theorem tableRowsNodup_eq_parallel :
    @tableRowsNodup = @tableRowsNodupParallel := by
  funext α inst rows
  rw [tableRowsNodup_eq, tableRowsNodupParallel_eq]

/-- Hash key extracted from a table row via a field-to-`Nat` encoder.
Collisions are harmless because exact equality is checked within each bucket. -/
def tableRowHashKey (key : α → Nat) : Constant α → Nat
  | .field v => key v
  | .tuple [] => 0
  | .tuple [a] => tableRowHashKey key a
  | .tuple (a :: b :: _) => tableRowHashKey key a * 65537 + tableRowHashKey key b
  | .construct _ ctor _ => ctor.length
  | .ptr _ addr => nomatch addr

private def nodupByHashAux [DecidableEq β] (key : β → Nat)
    (seen : Std.HashMap Nat (List β)) : List β → Bool
  | [] => true
  | x :: xs =>
      let h := key x
      let bucket := (seen[h]?).getD []
      if decide (x ∈ bucket) then false
      else nodupByHashAux key (seen.insert h (x :: bucket)) xs

private def nodupFrom [DecidableEq β] (seen : List β) : List β → Bool
  | [] => true
  | x :: xs => decide (x ∉ seen) && nodupFrom (x :: seen) xs

private theorem nodupFrom_eq [DecidableEq β] (seen xs : List β) :
    nodupFrom seen xs = decide (xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen) := by
  induction xs generalizing seen with
  | nil => simp [nodupFrom]
  | cons x xs ih =>
      unfold nodupFrom
      rw [ih (x :: seen)]
      by_cases hx : x ∈ seen
      · simp [hx]
      · simp only [hx, not_false_eq_true, decide_true, Bool.true_and, List.nodup_cons,
          List.mem_cons, forall_eq_or_imp, not_or]
        congr 1
        exact propext
          ⟨fun ⟨hnd, h⟩ => ⟨⟨fun hxm => (h x hxm).1 rfl, hnd⟩, trivial, fun y hy => (h y hy).2⟩,
           fun ⟨⟨hxns, hnd⟩, _, h⟩ => ⟨hnd, fun y hy => ⟨fun hxy => hxns (hxy ▸ hy), h y hy⟩⟩⟩

private theorem nodupByHashAux_eq [DecidableEq β] (key : β → Nat)
    (seen : Std.HashMap Nat (List β)) (seenList : List β) (xs : List β)
    (hinv : ∀ y, y ∈ (seen[key y]?).getD [] ↔ y ∈ seenList) :
    nodupByHashAux key seen xs = nodupFrom seenList xs := by
  induction xs generalizing seen seenList with
  | nil => rfl
  | cons x xs ih =>
      unfold nodupByHashAux nodupFrom
      dsimp only
      have hx : decide (x ∈ (seen[key x]?).getD []) = decide (x ∈ seenList) :=
        decide_eq_decide.mpr (hinv x)
      rw [hx]
      by_cases hmem : x ∈ seenList
      · simp [hmem]
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, not_false_eq_true,
          decide_true, Bool.true_and]
        apply ih (seen.insert (key x) (x :: (seen[key x]?).getD [])) (x :: seenList)
        intro y
        rw [Std.HashMap.getElem?_insert]
        by_cases hk : key x = key y
        · have hkbeq : (key x == key y) = true := beq_iff_eq.mpr hk
          simp only [hkbeq, ↓reduceIte, Option.getD_some, List.mem_cons]
          rw [hk, hinv y]
        · have hkbeq : (key x == key y) = false := beq_false_of_ne hk
          have hne : y ≠ x := fun hxy => hk (congrArg key hxy.symm)
          simp only [hkbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hne, false_or]
          exact hinv y

/-- `O(N)` table-row duplicate check using a `Std.HashMap` keyed by `tableRowHashKey key`.
Exact full equality is checked inside each hash bucket, so `key` need not be injective. -/
def tableRowsNodupByKey [DecidableEq α] (key : α → Nat) (rows : List (Constant α)) : Bool :=
  nodupByHashAux (tableRowHashKey key) (Std.HashMap.emptyWithCapacity rows.length) rows

@[simp] theorem tableRowsNodupByKey_eq [DecidableEq α] (key : α → Nat) (rows : List (Constant α)) :
    tableRowsNodupByKey key rows = decide rows.Nodup := by
  unfold tableRowsNodupByKey
  rw [nodupByHashAux_eq (tableRowHashKey key) _ [] rows (by
    intro y; simp [Std.HashMap.getElem?_emptyWithCapacity])]
  rw [nodupFrom_eq]
  simp

end Aiur
