import IxCK.Kernel.Verify.BlockFastGate
import IxCK.Kernel.Audit.Axioms

/-! # Assembling raw family declarations in physical member order -/

namespace IxVM_A.Ordinary.Declared

open Ix.Kernel Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

abbrev CVal := ConstantVal .anon
abbrev Ctor := CVal × Nat × Nat
abbrev Rec := CVal × Nat × Nat × List (RecRule .anon)

structure FieldRow where
  key : Key .anon
  raw : CtorRecord .anon

structure Member where
  key : Key .anon
  raw : IndRecord
  type : Expr .anon
  ctors : List FieldRow

structure Eliminator where
  key : Key .anon
  raw : RecRecord
  params : List LevelParam
  type : Expr .anon
  rules : List (RecRule .anon)
  levels : raw.lvls = params.length
  arity : raw.ruleFields = rules.map (·.nfields)

def FieldRow.cv (c : FieldRow) : CVal :=
  ⟨c.key, List.range c.raw.lvls, c.raw.type⟩

def FieldRow.split (c : FieldRow) : Ctor := (c.cv, c.raw.params, c.raw.fields)

def Member.cv (m : Member) : CVal :=
  ⟨m.key, List.range m.raw.lvls, m.type⟩

def Member.shape (m : Member) : MemberShape .anon :=
  ⟨m.cv, m.raw.indices, m.ctors.map fun c => (c.cv, c.raw.fields)⟩

def Eliminator.split (r : Eliminator) : Rec :=
  let pre := r.raw.params + r.raw.motives + r.raw.minors
  (⟨r.key, r.params, r.type⟩, pre + r.raw.indices, pre, r.rules)

def ctors (ms : List Member) : List Ctor :=
  (ms.flatMap Member.ctors).map FieldRow.split

def records (ms : List Member) (rs : List Eliminator) : BlockRecords .anon :=
  ⟨ms.map Member.raw, ms.map fun m => m.ctors.map FieldRow.raw, rs.map Eliminator.raw⟩

def block (ms : List Member) (rs : List Eliminator) : List (ConstantInfo .anon) :=
  (ms.map fun m => .indInfo m.cv {}) ++
  ((ctors ms).map fun c => .ctorInfo c.1 c.2.1 c.2.2) ++
  (rs.map fun r => .recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2)

private theorem splitRec (rs : List Eliminator) :
    blockSplitRecs (rs.map fun r => .recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2) =
      some (rs.map Eliminator.split) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, blockSplitRecs, ih, Option.map_some]

private theorem splitCtor (cs : List Ctor) (rs : List Eliminator) :
    blockSplitCtors ((cs.map fun c => .ctorInfo c.1 c.2.1 c.2.2) ++
      rs.map fun r => .recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2) =
      some (cs, rs.map Eliminator.split) := by
  induction cs with
  | nil =>
    rw [List.map_nil, List.nil_append]
    have eq := splitRec rs
    cases rs with
    | nil => rfl
    | cons r rs => rw [List.map_cons] at eq ⊢; rw [blockSplitCtors, eq] <;> simp
  | cons c cs ih => simp only [List.map_cons, List.cons_append, blockSplitCtors, ih, Option.map_some]

private theorem splitAll (ts : List Member) (cs : List Ctor) (rs : List Eliminator) :
    blockSplit ((ts.map fun m => .indInfo m.cv {}) ++
      ((cs.map fun c => .ctorInfo c.1 c.2.1 c.2.2) ++
      rs.map fun r => .recInfo r.split.1 r.split.2.1 r.split.2.2.1 r.split.2.2.2)) =
      some (ts.map Member.cv, cs, rs.map Eliminator.split) := by
  induction ts with
  | nil =>
    rw [List.map_nil, List.nil_append]
    have eq := splitCtor cs rs
    cases cs with
    | nil =>
      rw [List.map_nil, List.nil_append] at eq ⊢
      cases rs with
      | nil => rfl
      | cons r rs => rw [List.map_cons] at eq ⊢; rw [blockSplit, eq] <;> simp
    | cons c cs =>
      rw [List.map_cons, List.cons_append] at eq ⊢
      rw [blockSplit, eq] <;> simp
  | cons m ms ih =>
    simp only [List.map_cons, List.cons_append, blockSplit, ih, Option.map_some]

theorem split (ms : List Member) (rs : List Eliminator) :
    blockSplit (block ms rs) = some (ms.map Member.cv, ctors ms, rs.map Eliminator.split) := by
  rw [block, List.append_assoc]
  exact splitAll ..

private theorem paired {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) :
    (xs.map f).zip (xs.map g) = xs.map fun x => (f x, g x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem flatRows (ms : List Member) :
    (ms.map fun m => m.ctors.map FieldRow.raw).flatten = (ms.flatMap Member.ctors).map FieldRow.raw := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append, ih]

theorem tied (ms : List Member) (rs : List Eliminator) :
    gateRecordsTiedFO (records ms rs) (ms.map Member.shape) (ctors ms) (rs.map Eliminator.split) = true := by
  rw [BlockFast.gateRecordsTiedFO_eq]
  simp only [records, ctors, gateRecordsTied, flatRows, paired, List.length_map,
    beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, List.all_map, List.all_eq_true,
    Function.comp_apply]
  simp [Member.shape, Member.cv, FieldRow.split, FieldRow.cv, Eliminator.split, paired,
    Eliminator.levels, Eliminator.arity]

end IxVM_A.Ordinary.Declared

#guard_kernel_axioms IxVM_A.Ordinary.Declared.tied [propext, Classical.choice, Quot.sound]
