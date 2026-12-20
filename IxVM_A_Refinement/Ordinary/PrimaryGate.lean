import IxVM_A_Refinement.Ordinary.ConstructorGate

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr ixAddr)
open Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

/-- The annotated former read from this member is a telescope of precisely
the declared parameter and index count, ending in a sort. -/
def Former (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray)
    (b : ByteAddr) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive) : Prop :=
  ∃ declared ty bs s,
    (exprReader t blob c id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok declared ∧
    declared.looseBVarsBounded 0 = true ∧
    declared.allLevelParamsDefined (List.range ind.lvls.toNat) = true ∧
    Annotates ty declared ∧
    ty.stripPis (ind.params.toNat + ind.indices.toNat) = some (bs, .sort s) ∧
    bs.length = ind.params.toNat + ind.indices.toNat

theorem CheckedOriginal.former {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {b : ByteAddr} {rc block np nl : SV}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    (checked : CheckedOriginal calls b rc block np nl c ms k ind)
    (ht : t.check = .ok ()) (cover : BlobCoverage calls blob) (hbd : Bounded calls) :
    Former t blob b c ms ind := by
  obtain ⟨_, rfl, rfl, hnl, hp, hi, _, m, ty, n, teleStart, teleEnd, blobs, _, _, _, _,
    hashed, raw, add, ext, ⟨_, tele⟩, ⟨_, _, ⟨_, validate⟩, child⟩, _⟩ := checked
  have covered : ∀ x bs, (x, bs) ∈ blobs → blob x = some bs := by
    intro x bs mem
    obtain ⟨hash, address⟩ := hashed (x, bs) mem
    have eq := cover bs hash
    rwa [address] at eq
  obtain ⟨declared, read⟩ := LoadedReads.exprReader_read_ok ht raw
    (LoadedReads.blockSelf_ok t (ixAddr b) ms) covered
  obtain ⟨_, bound, defined⟩ := Assembly.validate_expr_well_scoped_spec hbd hnl raw
    (ext.trans tele.heap_extends) read validate child
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) c
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)).read ind.typ =
      .ok declared := by
    rw [Assembly.recParam_range]
    exact read
  obtain ⟨ctx, tbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) c
    (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [ctx, tbl, ← List.take_length (l := c.sharing.toList)] at typed
  obtain ⟨term, ann, represented, _⟩ :=
    raw.toTmExactTrace (κ := Core.keyOf t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hnl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed bound defined
  have faithful := represented 0 ghost0
  rw [posOf_range_eq] at faithful
  rw [Decl.evalBinOp_add_nat _ _ add] at tele
  obtain ⟨_, bs, s, ends, count⟩ := Decl.former_is_tele_one_bounded_spec
    (ind.params.toNat + ind.indices.toNat) (by omega) (faithful.mono ext) tele
  exact ⟨declared, term, bs, s, read, bound, defined, ann, ends, count⟩

def PrimaryRows (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray)
    (b : ByteAddr) (c : Ixon.Constant) (ms : Array Ixon.MutConst)
    (facts : BlockFacts) (ind : Ixon.Inductive) : Prop :=
  ind.isUnsafe = false ∧ facts.nP = ind.params.toNat ∧ facts.nLvls = ind.lvls.toNat ∧
  Former t blob b c ms ind ∧
  ∃ records, ind.ctors.toList.mapM (ctorWireAt t blob (ixAddr b) c ms) = some records ∧
    ctorPins facts 0 records = .ok ∧ ∀ rec ∈ records, CtorShape rec

theorem CheckedOriginal.primary {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {b : ByteAddr} {rc block np nl : SV}
    {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {k : Nat}
    {ind : Ixon.Inductive} {facts : BlockFacts}
    (checked : CheckedOriginal calls b rc block np nl c ms k ind)
    (ht : t.check = .ok ()) (cover : BlobCoverage calls blob) (hbd : Bounded calls)
    (unique : ¬ HashConflict calls) (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b) (read : Ixon.deConstantExact bytes = .ok c)
    (shape : c.info = .muts ms) (small : ms.size < 2 ^ 39)
    (slot : ms[k]? = some (.indc ind))
    (params : facts.nP = ind.params.toNat) (levels : facts.nLvls = ind.lvls.toNat) :
    PrimaryRows t blob b c ms facts ind := by
  have former := checked.former ht cover hbd
  obtain ⟨safe, rfl, rfl, hnl, hp, _, hc, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, base, child, constructors⟩ := checked
  have lt := (Array.getElem?_eq_some_iff.mp slot).1
  have traced : Traversal calls ind rc (.field (ind.indices.toNat : F)) block k 0 _ :=
    ⟨_, _, _, child, by simpa using constructors⟩
  obtain ⟨records, seen, passed⟩ :=
    constructorPinsFrom ht cover hbd unique hash owner read shape slot
      (by omega) hc hnl hp params levels ind.ctors.size 0 (by omega) base traced
  exact ⟨safe, params, levels, former, records, by simpa using seen, passed⟩

end IxVM_A.Ordinary
