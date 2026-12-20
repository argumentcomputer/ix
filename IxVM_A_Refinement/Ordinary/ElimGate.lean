import IxVM_A_Refinement.Ordinary.ElimSpine
import IxVM_A_Refinement.Ordinary.PrimaryGate
import IxCK.Kernel.Inductives.Gate.Elim

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel W ixAddr)
open IxVM.Refinement.Decl (RawTmExact)
open Ix.Kernel.Inductives.Gate (elimLevel kTarget)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

private theorem rawOfRead {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {b : ByteAddr} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {ind : Ixon.Inductive} {blobs : List (_root_.Address × ByteArray)}
    {h : Heap F} {p : SV} {declared : KExpr}
    (ht : t.check = .ok ()) (cover : BlobCoverage calls blob)
    (hnl : ind.lvls.toNat < 4294967296) (hashed : Ingress.HashedPairs calls blobs)
    (raw : Ingress.RawConvExpr c.refs.toList (Ingress.blockRecurAddrs (ixAddr b) ms.toList)
      c.univs.toList c.sharing.toList blobs h 4294967295 ind.typ p)
    (read : (exprReader t blob c id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok declared)
    (bound : declared.looseBVarsBounded 0 = true)
    (defined : declared.allLevelParamsDefined (List.range ind.lvls.toNat) = true) :
    ∃ r ty, RawTmExact (Core.keyOf t) 0 ghost0 h 0 r ty p ∧ r.eraseMeta = declared.eraseMeta := by
  have covered : ∀ x bs, (x, bs) ∈ blobs → blob x = some bs := by
    intro x bs mem
    obtain ⟨hash, address⟩ := hashed (x, bs) mem
    have eq := cover bs hash
    rwa [address] at eq
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) c
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)).read ind.typ =
      .ok declared := by
    rw [Assembly.recParam_range]
    exact read
  obtain ⟨ctx, tbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) c
    (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [ctx, tbl, ← List.take_length (l := c.sharing.toList)] at typed
  obtain ⟨r, ty, _, represented, _, trace⟩ :=
    raw.toRawTmExactTrace (κ := Core.keyOf t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hnl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed bound defined
  have faithful := represented 0 ghost0
  rw [posOf_range_eq, posOf_range_eq] at faithful
  obtain ⟨plan, planRep⟩ := binderPlan faithful
  exact ⟨r, ty, faithful, Ingress.applyRawBinderTrace_eraseMeta declared (trace plan planRep [])⟩

def LargeOK (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray)
    (b : ByteAddr) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (first : Ixon.Inductive)
    (delta classes : Nat) : Prop :=
  ∃ declared u, (exprReader t blob c id (blockSelf t (ixAddr b) ms)).read first.typ = .ok declared ∧
    EndsAt (first.params.toNat + first.indices.toNat) declared u ∧
    (delta == 1) = u.isNeverZero ∧
    ∀ (ctor : KExpr) (sorts : List KLevel),
      elimLevel (delta == 1) u classes first.ctors.size first.params.toNat ctor sorts = .ok ∧
      kTarget u classes first.ctors.size first.params.toNat ctor = false

theorem elimination {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {b : ByteAddr} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {ind : Ixon.Inductive} {rc block np nl : SV} {delta classes : Nat}
    (ht : t.check = .ok ()) (cover : BlobCoverage calls blob) (bounded : Bounded calls)
    (large : 1 < classes) (bit : delta ≤ 1)
    (first : CheckedOriginal calls b rc block np nl c ms 0 ind)
    (elim : ElimRead calls b c ms ind (.field (delta : F))) :
    LargeOK t blob b c ms ind delta classes := by
  obtain ⟨declared, _, _, _, read, bound, defined, _⟩ := first.former ht cover bounded
  obtain ⟨_, rfl, rfl, hnl, hp, hi, _, _, _, _, _, _, _, _, _, _, _,
    hash, raw, add, ext, ⟨_, tele⟩, _⟩ := first
  obtain ⟨_, _, rep, erased⟩ := rawOfRead ht cover hnl hash raw read bound defined
  rw [Decl.evalBinOp_add_nat _ _ add] at tele
  obtain ⟨u, endAt⟩ := endOfFormer _ (by omega) (rep.mono ext) tele
  have declaredEnd : EndsAt (ind.params.toNat + ind.indices.toNat) declared u :=
    EndsAt.restore (erased ▸ endAt.erase)
  obtain ⟨_, _, _, _, _, _, _, _, _, pairs, term, ⟨_, level⟩, updated, ⟨_, tested⟩⟩ := elim
  obtain ⟨_, _, repr, same⟩ := rawOfRead ht cover hnl pairs term read bound defined
  have levelRep := endOfSort _ (by omega) (EndsAt.restore (same.symm ▸ declaredEnd.erase)) repr level
  have test := (KernelLevels.levelIsNotZero_refines (levelRep.mono updated) tested.erase).1
  have choice : (delta == 1) = u.isNeverZero := by
    have casesBit : delta = 0 ∨ delta = 1 := by omega
    rcases casesBit with rfl | rfl <;> cases z : u.isNeverZero <;> simp [z] at test ⊢
  refine ⟨declared, u, read, declaredEnd, choice, ?_⟩
  intro ctor sorts
  have multiple : classes ≠ 1 := by omega
  cases z : u.isNeverZero <;>
    simp [elimLevel, Ix.Kernel.Inductives.Gate.elimOnlyAtZero, kTarget, z, choice, large, multiple]

end IxVM_A.Ordinary
