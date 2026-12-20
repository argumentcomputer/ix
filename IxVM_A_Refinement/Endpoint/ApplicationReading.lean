import Ix.IxVM_A.Consistency.ReadsKeys
import IxCK.Kernel.Ixon.ReaderSpec
import IxCK.Kernel.Rules.Annot
import IxCK.Kernel.Audit.Axioms

/-! # Exact theorem statements built from applications, sorts and references

A reference reads as a constant at its dependency key, with levels
from the record’s universe table. These trees have no binder or
projection metadata that an annotation pass could change. -/

set_option autoImplicit false

namespace IxVM.Refinement.ApplicationReading

open Ix.Kernel Ix.Kernel.Reader

/-- The syntax alone imposes no bounds on the indices. Successful
conversion supplies the lookups in `Reads`. -/
inductive Shape : Ixon.Expr → Prop where
  | ref (idx : UInt64) (us : Array UInt64) : Shape (.ref idx us)
  | sort (i : UInt64) : Shape (.sort i)
  | app {f a : Ixon.Expr} (hf : Shape f) (ha : Shape a) : Shape (.app f a)

inductive Reads (t : RoleTable) (c : Ixon.Constant) : Ixon.Expr → Expr .anon → Prop where
  | ref {idx : UInt64} {us : Array UInt64} {dep : _root_.Address} {ls : List Level}
      (h : c.refs[idx.toNat]? = some dep)
      (levels : us.toList.mapM (fun i => (c.univs[i.toNat]?).map (convUniv id)) = some ls) :
      Reads t c (.ref idx us) (.const (IxVM.Consistency.keyOf t dep) ls)
  | sort {i : UInt64} {u : Level}
      (level : (c.univs[i.toNat]?).map (convUniv id) = some u) :
      Reads t c (.sort i) (.sort u)
  | app {f a : Ixon.Expr} {kf ka : Expr .anon}
      (hf : Reads t c f kf) (ha : Reads t c a ka) :
      Reads t c (.app f a) (.app kf ka)

variable {t : RoleTable} {c : Ixon.Constant} {e : Ixon.Expr} {stmt stored : Expr .anon}

private theorem level_read {ecx : ECx .anon}
    (table : ecx.univs = c.univs.map (convUniv id)) {i : UInt64} {u : Level}
    (level : (c.univs[i.toNat]?).map (convUniv id) = some u) :
    ecx.level i = .ok u := by
  simp only [ECx.level, table, Array.getElem?_map, level]
  rfl

private theorem levels_read {ecx : ECx .anon}
    (table : ecx.univs = c.univs.map (convUniv id)) {is : List UInt64} {ls : List Level}
    (levels : is.mapM (fun i => (c.univs[i.toNat]?).map (convUniv id)) = some ls) :
    is.mapM ecx.level = .ok ls := by
  induction is generalizing ls with
  | nil => cases levels; rfl
  | cons i rest ih =>
    simp only [List.mapM_cons, bind, Option.bind, pure] at levels
    cases hi : (c.univs[i.toNat]?).map (convUniv id) with
    | none => rw [hi] at levels; cases levels
    | some u =>
      rw [hi] at levels
      cases ht : rest.mapM (fun j => (c.univs[j.toNat]?).map (convUniv id)) with
      | none => rw [ht] at levels; cases levels
      | some us =>
        rw [ht] at levels
        cases levels
        simp [List.mapM_cons, level_read table hi, ih ht, bind, Except.bind, pure, Except.pure]

/-- The expression reader needs no sharing entries, literal blobs or
self-reference keys to convert these trees. -/
theorem Reads.read (h : Reads t c e stmt) (checked : t.check = .ok ())
    (blob : _root_.Address → Option ByteArray)
    (self : Nat → Option (ReadM (CName .anon))) :
    (IxVM.Consistency.exprReader t blob c id self).read e = .ok stmt := by
  let mr := IxVM.Consistency.exprReader t blob c id self
  have table : mr.ecx.univs = c.univs.map (convUniv id) := by
    simp only [mr, IxVM.Consistency.exprReader, MemberReader.mk']
    rfl
  change mr.read e = .ok stmt
  induction h with
  | @ref idx us dep ls found levels =>
    have key : mr.ecx.keyAt idx = .ok (IxVM.Consistency.keyOf t dep) := by
      simp only [mr, IxVM.Consistency.exprReader, ECx.keyAt,
        MemberReader.mk'_ecx_src, MemberReader.mk'_ecx_cx, found]
      exact IxVM.Consistency.readCtx_keyAt checked blob _
    have levelList : mr.ecx.levels us = .ok ls := levels_read table levels
    simp [MemberReader.read, convExpr, key, levelList, bind, Except.bind, pure, Except.pure]
  | sort level =>
    simp [MemberReader.read, convExpr, level_read table level, bind, Except.bind, pure, Except.pure]
  | app _ _ hf ha =>
    unfold MemberReader.read at hf ha ⊢
    simp only [convExpr, hf, ha, bind, Except.bind, pure, Except.pure]

private theorem level_inv {ecx : ECx .anon}
    (table : ecx.univs = c.univs.map (convUniv id)) {i : UInt64} {u : Level}
    (read : ecx.level i = .ok u) :
    (c.univs[i.toNat]?).map (convUniv id) = some u := by
  simp only [ECx.level, table, Array.getElem?_map] at read
  split at read
  · cases read; assumption
  · cases read

private theorem levels_inv {ecx : ECx .anon}
    (table : ecx.univs = c.univs.map (convUniv id)) {is : List UInt64} {ls : List Level}
    (read : is.mapM ecx.level = .ok ls) :
    is.mapM (fun i => (c.univs[i.toNat]?).map (convUniv id)) = some ls := by
  induction is generalizing ls with
  | nil => cases read; rfl
  | cons i rest ih =>
    rw [List.mapM_cons] at read ⊢
    cases hi : ecx.level i with
    | error => rw [hi] at read; cases read
    | ok u =>
      rw [hi] at read
      cases ht : rest.mapM ecx.level with
      | error => rw [ht] at read; cases read
      | ok us =>
        rw [ht] at read
        cases read
        rw [level_inv table hi, ih ht]
        rfl

theorem Shape.read (h : Shape e) (checked : t.check = .ok ())
    {blob : _root_.Address → Option ByteArray}
    {self : Nat → Option (ReadM (CName .anon))}
    (read : (IxVM.Consistency.exprReader t blob c id self).read e = .ok stmt) :
    Reads t c e stmt := by
  let mr := IxVM.Consistency.exprReader t blob c id self
  have table : mr.ecx.univs = c.univs.map (convUniv id) := by
    simp only [mr, IxVM.Consistency.exprReader, MemberReader.mk']
    rfl
  change convExpr mr.ecx mr.tbl e = .ok stmt at read
  induction h generalizing stmt with
  | ref idx us =>
    rw [convExpr] at read
    cases dep : c.refs[idx.toNat]? with
    | none =>
      simp only [mr, IxVM.Consistency.exprReader, ECx.keyAt, MemberReader.mk'_ecx_src, dep] at read
      cases read
    | some a =>
      have key : mr.ecx.keyAt idx = .ok (IxVM.Consistency.keyOf t a) := by
        simp only [mr, IxVM.Consistency.exprReader, ECx.keyAt,
          MemberReader.mk'_ecx_src, MemberReader.mk'_ecx_cx, dep]
        exact IxVM.Consistency.readCtx_keyAt checked blob _
      rw [key] at read
      cases ls : mr.ecx.levels us with
      | error => rw [ls] at read; cases read
      | ok vs =>
        rw [ls] at read
        cases read
        exact .ref dep (levels_inv table ls)
  | sort i =>
    rw [convExpr] at read
    cases hi : mr.ecx.level i with
    | error => rw [hi] at read; cases read
    | ok u =>
      rw [hi] at read
      cases read
      exact .sort (level_inv table hi)
  | @app f a _ _ ihf iha =>
    rw [convExpr] at read
    cases hf : convExpr mr.ecx mr.tbl f with
    | error => rw [hf] at read; cases read
    | ok vf =>
      rw [hf] at read
      cases ha : convExpr mr.ecx mr.tbl a with
      | error => rw [ha] at read; cases read
      | ok va =>
        rw [ha] at read
        cases read
        exact .app (ihf hf) (iha ha)

private theorem declared_read {d : Ixon.Definition} {E : Ixon.Env} {a : _root_.Address}
    {cv : ConstantVal .anon} {body : Expr .anon}
    (held : IxVM.Consistency.recordOf E a = some c)
    (info : c.info = .defn d) (kind : d.kind = .thm)
    (read : IxVM.Consistency.Reads t E a (.thmInfo cv body)) :
    (IxVM.Consistency.exprReader t (fun x => E.blobs.get? x) c id
      (IxVM.Consistency.soloSelf t a)).read d.typ = .ok cv.type := by
  obtain ⟨record, found, reading⟩ := read
  obtain rfl := Option.some.inj (held.symm.trans found)
  rw [info] at reading
  obtain ⟨_, ty, _, declared, _, shape⟩ := reading
  simp only [IxVM.Consistency.DefnShape, kind] at shape
  cases shape
  exact declared

theorem Reads.statement {d : Ixon.Definition} {E : Ixon.Env} {a : _root_.Address}
    {cv : ConstantVal .anon} {body : Expr .anon}
    (h : Reads t c d.typ stmt) (checked : t.check = .ok ())
    (held : IxVM.Consistency.recordOf E a = some c)
    (info : c.info = .defn d) (kind : d.kind = .thm)
    (read : IxVM.Consistency.Reads t E a (.thmInfo cv body)) : cv.type = stmt := by
  exact Except.ok.inj ((declared_read held info kind read).symm.trans (h.read checked _ _))

theorem Shape.statement {d : Ixon.Definition} {E : Ixon.Env} {a : _root_.Address}
    {cv : ConstantVal .anon} {body : Expr .anon}
    (h : Shape d.typ) (checked : t.check = .ok ())
    (held : IxVM.Consistency.recordOf E a = some c)
    (info : c.info = .defn d) (kind : d.kind = .thm)
    (read : IxVM.Consistency.Reads t E a (.thmInfo cv body)) : Reads t c d.typ cv.type :=
  h.read checked (declared_read held info kind read)

theorem Reads.annot (h : Reads t c e stmt) (ann : Rules.Annot 0 stmt stored) :
    stored = stmt := by
  induction h generalizing stored with
  | ref _ _ | sort _ => cases ann; rfl
  | app _ _ hf ha =>
    cases ann with
    | app f a => rw [hf f, ha a]

theorem Reads.annotates (h : Reads t c e stmt) (ann : IxVM.Consistency.Annotates stored stmt) :
    stored = stmt := by
  induction h generalizing stored with
  | ref _ _ | sort _ => cases ann; rfl
  | app _ _ hf ha =>
    cases ann with
    | app f a => rw [hf f, ha a]

end IxVM.Refinement.ApplicationReading

#guard_kernel_axioms IxVM.Refinement.ApplicationReading.Reads.statement [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.ApplicationReading.Reads.annot [propext]
#guard_kernel_axioms IxVM.Refinement.ApplicationReading.Reads.annotates [propext]

#guard_kernel_axioms IxVM.Refinement.ApplicationReading.Shape.statement [propext, Classical.choice, Quot.sound]
