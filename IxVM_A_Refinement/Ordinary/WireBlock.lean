import IxVM_A_Refinement.Ordinary.RecInputs

/-! # Declaration and record agreement on the circuit's two ordinary blocks -/

namespace IxVM_A.Ordinary.Declared

open Aiur Aiur.Generic.SourceSemantics IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)
open Ix.Kernel Ix.Kernel.Inductives.Gate
open Ix.Kernel.Reader (recRecordOf recParam recLps)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3700000

def universeParams (first : Ixon.Inductive) (delta : Nat) :=
  recLps (delta == 1) (List.range first.lvls.toNat)

def ReadsBlock (calls : List (Call F)) (t : RoleTable) (env : Ixon.Env)
    (a b : ByteAddr) (ptr : SV) (data : List Member) (es : List Eliminator) : Prop :=
  ∃ (source : Ixon.Constant) (members : Array Ixon.MutConst) (first : Ixon.Inductive)
      (inds : List Ixon.Inductive) (c : Ixon.Constant) (rs : Array Ixon.MutConst)
      (delta : Nat) (flat : SV) (entries : List SV) (last : Heap F) (rows : List (List (CtorRecord .anon))),
    recordOf env (ixAddr a) = some source ∧ source.info = .muts members ∧
    members[0]? = some (.indc first) ∧ members.toList = inds.map .indc ∧
    recordOf env (ixAddr b) = some c ∧ c.info = .muts rs ∧ 1 < rs.size ∧
    (∀ m ∈ rs.toList, ∃ r, m = .recr r) ∧ delta ≤ 1 ∧
    Generated calls a ptr flat (.field (delta : F)) entries last ∧
    OriginalPrefix calls a last members.size entries ∧ entries.length = rs.size ∧
    RecursorsPinned calls flat delta first rs ∧
    (∀ ind ∈ inds, NormalizedFormer t (fun x => env.blobs.get? x) a source members ind) ∧
    DeclaredMembers t env (ixAddr a) source members 0 inds rows data ∧
    AtSlots (RecInput calls t env b c rs (universeParams first delta) entries last) rs.toList es ∧
    (∀ row ∈ rows, StableFields first.params.toNat row) ∧
    let facts := wireFacts first inds (classShapesAt rs.toList) delta
    classShapes facts rows = classShapesAt rs.toList ∧
    records data es = ⟨inds.map Reader.indRecordOf, rows, recordRows rs.toList⟩ ∧
    recordPins facts (records data es).inds (records data es).ctors (records data es).recs = .ok

def BlockAt (calls : List (Call F)) (t : RoleTable) (env : Ixon.Env)
    (a b : ByteAddr) (ptr : SV) : Prop :=
  ∃ data es, ReadsBlock calls t env a b ptr data es ∧
    blockSplit (block data es) = some (data.map Member.cv, ctors data, es.map Eliminator.split) ∧
    gateRecordsTiedFO (records data es) (data.map Member.shape) (ctors data) (es.map Eliminator.split) = true

theorem blockAt {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr loc : SV} {last : Heap F}
    (ok : t.check = .ok ()) (store : LoadedReads.RunStore calls env)
    (gate : StoredGate calls t env a b ptr)
    (family : CheckedRecord calls ptr loc b a last) :
    BlockAt calls t env a b ptr := by
  obtain ⟨source, members, first, inds, c, rs, delta, flat, entries, after,
    owner, kind, firstAt, order, recAt, shape, many, only, bit, generated, original,
    length, selected, pins, formers, rows, read, stable, classes, good⟩ := gate
  obtain ⟨bytes, c', rs', _, _, _, _, _, _, _, _, _, _, hashed, address, exactBytes,
    shape', _, _, _, _, slots, _⟩ := family
  have same := store.record_eq (store.recordOf_eq_recordAt _ ▸ recAt) hashed address exactBytes
  subst c'
  have sameRows := Ixon.ConstantInfo.muts.inj (shape'.symm.trans shape)
  subst rs'
  obtain ⟨data, input⟩ := membersOfRows formers read 0
  have levelCount : (universeParams first delta).length = first.lvls.toNat + delta := by
    have binary : delta = 0 ∨ delta = 1 := by omega
    rcases binary with rfl | rfl <;> simp [universeParams, recLps]
  have choose : ∀ j r, rs.toList[j]? = some (.recr r) →
      ∃ e, e.raw = recRecordOf r ∧
        RecInput calls t env b c rs (universeParams first delta) entries after j r e := by
    intro j r atJ
    rw [Array.getElem?_toList] at atJ
    have levels := (pins.1 j r atJ).2.2.2.2.1
    obtain ⟨e, chosen⟩ :=
      eliminate ok store (levels.trans levelCount.symm) (selected j r atJ) (slots j r atJ)
    exact ⟨e, chosen.2.1, chosen⟩
  obtain ⟨es, output⟩ := collect only choose
  have exactRows : records data es =
      ⟨inds.map Reader.indRecordOf, rows, recordRows rs.toList⟩ := by
    rw [records, input.rawRows.1, input.rawRows.2, output.1]
  refine ⟨data, es, ?_, split data es, tied data es⟩
  refine ⟨source, members, first, inds, c, rs, delta, flat, entries, after, rows,
    owner, kind, firstAt, order, recAt, shape, many, only, bit, generated, original,
    length, pins, formers, input, output, stable, classes, exactRows, ?_⟩
  rw [exactRows]
  exact good

end IxVM_A.Ordinary.Declared

#guard_kernel_axioms IxVM_A.Ordinary.Declared.blockAt [propext, Classical.choice, Quot.sound]
