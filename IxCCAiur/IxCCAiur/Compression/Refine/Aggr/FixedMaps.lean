import IxCCAiur.Compression.Refine.Aggr.FixedBatchCalls
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines

/-! # Static maps of the prepared fixed key

Check rows once using the same core tables that the source semantics
queries. A map call cannot be shadowed by a source function. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedMaps
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey
open private Refine.Outer.fh_obs_constant_inv Refine.Outer.constantExpr_hasControl
  Refine.Outer.constant_toValue_tuple Refine.Outer.constant_toValue_field
  from IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines

variable {s : Source F} {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}
  {name : String} {i : Nat}

private theorem map_inv {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hfn : s.program.sourceFunction? name = none)
    (ob : ObsFn s.world name args h r h' cs) :
    ∃ row : Aiur.Constant F,
      lookupMap s.tables name args = .ok row ∧
      r = row.toValue ∧ h' = h := by
  cases ob with
  | intro hprep d =>
    simp only [Source.world, sourceWorld, hfn, bind, Except.bind, pure, Except.pure] at hprep
    cases hl : lookupMap s.tables name args with
    | error _ => simp [hl] at hprep
    | ok row =>
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      obtain ⟨rfl, rfl⟩ := Refine.Outer.fh_obs_constant_inv s.world row d
      exact ⟨row, rfl, rfl, rfl⟩
  | returned hprep d =>
    simp only [Source.world, sourceWorld, hfn, bind, Except.bind, pure, Except.pure] at hprep
    cases hl : lookupMap s.tables name args with
    | error _ => simp [hl] at hprep
    | ok row =>
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact (d.hasControl (Refine.Outer.constantExpr_hasControl row)).elim

def rowOk {α : Type} (xs : Array α) (repr : α → SourceValue F)
    (row : Aiur.Constant F × Aiur.Constant F) : Bool :=
  match row.1 with
  | .tuple [.field idx] =>
    match xs[idx.val]? with
    | some x => decide (row.2.toValue = repr x)
    | none => false
  | _ => false

def checkMap {α : Type} (s : Source F) (name : String) (xs : Array α)
    (repr : α → SourceValue F) : Bool :=
  (s.program.sourceFunction? name).isNone && match s.tables.findMap? name with
  | none => false
  | some m =>
    let rows := s.tables.mapRows m
    rows.length == xs.size && rows.all (rowOk xs repr)

theorem read {α : Type} {xs : Array α} {repr : α → SourceValue F}
    (checked : checkMap s name xs repr = true) (canon : Canon i)
    (ob : ObsFn s.world name [natV i] h out t cs) :
    t = h ∧ ∃ x, xs[i]? = some x ∧ out = repr x := by
  obtain ⟨nf, hm⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨row, look, rfl, rfl⟩ := map_inv (Option.isNone_iff_eq_none.mp nf) ob
  obtain ⟨m, key, found, _, _, const, mem, _⟩ := Aiur.lookupMap_spec look
  have hk : key = .tuple [.field (i : F)] := by
    have cv : (Constant.toValue (Value.tuple [Value.field (i : F)] : Aiur.Constant F) :
        SourceValue F).toConstant? = some (.tuple [.field (i : F)]) :=
      Aiur.Constant.toConstant_toValue _
    simp only [Refine.Outer.constant_toValue_tuple, Refine.Outer.constant_toValue_field, List.map] at cv
    rw [cv] at const
    exact (Option.some.inj const).symm
  subst key
  rw [found] at hm
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hm).2 _ mem
  simp only [rowOk, ZMod.val_natCast, Nat.mod_eq_of_lt canon] at ok
  cases hx : xs[i]? with
  | none => simp [hx] at ok
  | some x =>
    simp [hx] at ok
    exact ⟨rfl, x, rfl, ok⟩

def circuitV (row : Array Nat) : SourceValue F := .tuple (row.toList.map natV)

def lookupV (lk : LookupSpan) : SourceValue F :=
  .tuple [natV lk.multiplicity, natV lk.argBase, natV lk.argCount]

def circuitOk (row : Array Nat) : Bool :=
  row.size == 13 && decide (row.getD 0 0 < 2 ^ 32) && decide (row.getD 5 0 < 2 ^ 32) &&
    decide (row.getD 6 0 < 2 ^ 32)

def lookupOk (lk : LookupSpan) : Bool :=
  decide (lk.argBase < 2 ^ 32) && decide (lk.argCount < 2 ^ 32)

/-- Check the three numeric maps, including the lengths and offsets used
to scan the memory-segment lookups. -/
def check (s : Source F) (tbl : FlatIxvmTables) : Bool :=
  decide (tbl.circuits.size < p) &&
  tbl.circuits.all circuitOk && tbl.lookups.all lookupOk && tbl.ids.all (fun i => decide (i < 2 ^ 32)) &&
  checkMap s "FixedIxvmKey::key_circuit" tbl.circuits circuitV &&
  checkMap s "FixedIxvmKey::key_lookup" tbl.lookups lookupV &&
  checkMap s "FixedIxvmKey::key_id" tbl.ids natV

variable {tbl : FlatIxvmTables}

theorem count (ok : check s tbl = true) : Canon tbl.circuits.size := by
  simp only [check, Bool.and_eq_true] at ok
  unfold Canon
  exact of_decide_eq_true ok.1.1.1.1.1.1

theorem bounds {row : Array Nat} (ok : check s tbl = true) (hi : tbl.circuits[i]? = some row) :
    row.size = 13 ∧ row.getD 0 0 < 2 ^ 32 ∧ row.getD 5 0 < 2 ^ 32 ∧ row.getD 6 0 < 2 ^ 32 := by
  simp only [check, Bool.and_eq_true] at ok
  have h := Array.all_eq_true'.mp ok.1.1.1.1.1.2 _ (Array.mem_of_getElem? hi)
  simpa only [circuitOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using h

theorem circuit (ok : check s tbl = true) (hi : i < tbl.circuits.size)
    (ob : ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h out t cs) :
    ∃ row, tbl.circuits[i]? = some row ∧ row.size = 13 ∧ out = .tuple (row.toList.map natV) := by
  have m := ok
  simp only [check, Bool.and_eq_true] at m
  obtain ⟨_, row, eq, val⟩ := read m.1.1.2 (lt_trans hi (count ok)) ob
  exact ⟨row, eq, (bounds ok eq).1, val⟩

theorem lookup (ok : check s tbl = true) (canon : Canon i)
    (ob : ObsFn s.world "FixedIxvmKey::key_lookup" [natV i] h out t cs) :
    ∃ lk, tbl.lookups[i]? = some lk ∧ lk.argBase < 2 ^ 32 ∧ lk.argCount < 2 ^ 32 ∧
      out = lookupV lk := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨_, lk, eq, val⟩ := read ok.1.2 canon ob
  have good := Array.all_eq_true'.mp ok.1.1.1.1.2 _ (Array.mem_of_getElem? eq)
  simp only [lookupOk, Bool.and_eq_true, decide_eq_true_eq] at good
  exact ⟨lk, eq, good.1, good.2, val⟩

theorem index (ok : check s tbl = true) (canon : Canon i)
    (ob : ObsFn s.world "FixedIxvmKey::key_id" [natV i] h out t cs) :
    ∃ n, tbl.ids[i]? = some n ∧ n < 2 ^ 32 ∧ out = natV n := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨_, n, eq, val⟩ := read ok.2 canon ob
  have good := Array.all_eq_true'.mp ok.1.1.1.2 _ (Array.mem_of_getElem? eq)
  exact ⟨n, eq, of_decide_eq_true good, val⟩

end Refine.Aggr.FixedMaps
