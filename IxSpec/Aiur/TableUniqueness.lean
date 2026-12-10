import Aiur.AST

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

/-- The first argument partitions Cartesian-product input tables into small
groups. It is only an optimization key; every complete row is compared. -/
def tableRowKey : Constant α → Constant α
  | .tuple (first :: _) => first
  | value => value

def tableRowsNodup [DecidableEq α] (rows : List (Constant α)) : Bool :=
  match rows with
  | .tuple [_] :: _ => decide rows.Nodup
  | _ => nodupByKey tableRowKey rows

private def nodupTasks [DecidableEq α] : List α → List (Task Bool)
  | [] => []
  | row :: rows => (Task.spawn fun _ => decide (row ∉ rows)) :: nodupTasks rows

private def parallelNodup [DecidableEq α] (rows : List α) : Bool :=
  (nodupTasks rows).all fun result => result.get

private def scalarRow (value : α) : Constant α := .tuple [.field value]

/-- The round-trip check permits scalar comparison without sharing nested
row objects between workers. Non-scalar rows retain the general check. -/
private def scalarRowsNodup [DecidableEq α] (rows : List (Constant α))
    (values : List α) : Bool :=
  if rows = values.map scalarRow then parallelNodup values else decide rows.Nodup

/-- Large unary tables share immutable scalar suffixes between independent
membership checks. Small tables avoid task-allocation overhead. -/
private def tableRowsNodupParallel [DecidableEq α] (rows : List (Constant α)) : Bool :=
  match rows with
  | .tuple [_] :: _ =>
      if rows.length ≤ 1024 then decide rows.Nodup else
      scalarRowsNodup rows (rows.filterMap fun | .tuple [.field value] => some value | _ => none)
  | _ => nodupByKey tableRowKey rows

end Aiur
