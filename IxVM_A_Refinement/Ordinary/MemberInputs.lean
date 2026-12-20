import IxVM_A_Refinement.Ordinary.Declared
import IxVM_A_Refinement.Ordinary.GateWalk

/-! # Recovering former and constructor declarations from the ordinary reader -/

namespace IxVM_A.Ordinary.Declared

open Aiur Aiur.Generic.SourceSemantics IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)
open Ix.Kernel Ix.Kernel.Inductives.Gate
open Ix.Kernel.Reader (indRecordOf)

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

def fieldRows (t : RoleTable) (b : _root_.Address) (i : Nat)
    (xs : List (CtorRecord .anon)) : List FieldRow :=
  xs.map fun x => ⟨keyOf t (ctorAddr b i x.cidx), x⟩

def fromRecord (t : RoleTable) (b : _root_.Address) (i : Nat) (ind : Ixon.Inductive)
    (ty : Expr .anon) (xs : List (CtorRecord .anon)) : Member :=
  ⟨keyOf t (memberAddr b i (.indc ind)), indRecordOf ind, ty, fieldRows t b i xs⟩

inductive DeclaredMembers (t : RoleTable) (env : Ixon.Env) (b : _root_.Address)
    (c : Ixon.Constant) (ms : Array Ixon.MutConst) :
    Nat → List Ixon.Inductive → List (List (CtorRecord .anon)) → List Member → Prop where
  | nil {i} : DeclaredMembers t env b c ms i [] [] []
  | cons {i} {ind : Ixon.Inductive} {inds ty xs rest members}
      (typeRead : (exprReader t (fun x => env.blobs.get? x) c id (blockSelf t b ms)).read ind.typ = .ok ty)
      (constructorReads : ind.ctors.toList.mapM (ctorWireAt t (fun x => env.blobs.get? x) b c ms) = some xs)
      (tail : DeclaredMembers t env b c ms (i + 1) inds rest members) :
      DeclaredMembers t env b c ms i (ind :: inds) (xs :: rest) (fromRecord t b i ind ty xs :: members)

variable {t : RoleTable} {env : Ixon.Env} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {b : ByteAddr} {inds : List Ixon.Inductive} {members : List Member}
    {rows : List (List (CtorRecord .anon))} {i : Nat}

theorem membersOfRows (formers : ∀ ind ∈ inds, NormalizedFormer t (fun x => env.blobs.get? x) b c ms ind)
    (read : (inds.mapM fun ind => ind.ctors.toList.mapM
      (ctorWireAt t (fun x => env.blobs.get? x) (ixAddr b) c ms)) = some rows) (offset : Nat) :
    ∃ data, DeclaredMembers t env (ixAddr b) c ms offset inds rows data := by
  induction inds generalizing offset rows with
  | nil =>
    cases read
    exact ⟨[], .nil⟩
  | cons ind inds ih =>
    obtain ⟨ty, _, decoded, _⟩ := formers ind List.mem_cons_self
    rw [List.mapM_cons] at read
    simp only [bind, Option.bind, pure] at read
    split at read <;> try contradiction
    rename_i xs first
    dsimp only at read
    split at read <;> try contradiction
    rename_i rest later
    cases read
    obtain ⟨others, done⟩ := ih (fun j hj => formers j (List.mem_cons_of_mem _ hj)) later (offset + 1)
    exact ⟨_, .cons decoded first done⟩

theorem DeclaredMembers.rawRows {owner : _root_.Address}
    (h : DeclaredMembers t env owner c ms i inds rows members) :
    members.map Member.raw = inds.map indRecordOf ∧
    members.map (fun m => m.ctors.map FieldRow.raw) = rows := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih =>
    simp [fromRecord, fieldRows, ih.1, ih.2, Function.comp_def]

theorem DeclaredMembers.atMember {owner : _root_.Address}
    (h : DeclaredMembers t env owner c ms i inds rows members) {j : Nat} {ind : Ixon.Inductive}
    (atJ : inds[j]? = some ind) :
    ∃ ty xs, members[j]? = some (fromRecord t owner (i + j) ind ty xs) ∧
      (exprReader t (fun x => env.blobs.get? x) c id (blockSelf t owner ms)).read ind.typ = .ok ty ∧
      ind.ctors.toList.mapM (ctorWireAt t (fun x => env.blobs.get? x) owner c ms) = some xs := by
  induction h generalizing j with
  | nil => simp at atJ
  | @cons i x inds ty xs rest members first ctors tail ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atJ
      subst ind
      exact ⟨ty, xs, rfl, first, ctors⟩
    | succ j =>
      obtain ⟨ty, fields, selected, typ, body⟩ := ih (j := j) atJ
      rw [show i + (j+1) = i + 1 + j by omega]
      exact ⟨ty, fields, selected, typ, body⟩

end IxVM_A.Ordinary.Declared
