import IxVM_A_Refinement.Ordinary.PrimaryGate

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)
open Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

private theorem originalsMap :
    ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ ind, m = .indc ind) →
      ∃ inds : List Ixon.Inductive, xs = inds.map .indc
  | [], _ => ⟨[], rfl⟩
  | m :: xs, all => by
    obtain ⟨ind, rfl⟩ := all m (List.mem_cons_self)
    obtain ⟨inds, same⟩ := originalsMap xs (fun e h => all e (List.mem_cons_of_mem (.indc ind) h))
    exact ⟨ind :: inds, by rw [same]; rfl⟩

private theorem gather {t : Ix.Kernel.RoleTable} {blob : _root_.Address → Option ByteArray}
    {b : ByteAddr} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {facts : BlockFacts} :
    ∀ inds : List Ixon.Inductive, (∀ ind ∈ inds, PrimaryRows t blob b c ms facts ind) →
      indPins facts (inds.map Ix.Kernel.Reader.indRecordOf) (inds.map fun i => i.indices.toNat) = .ok ∧
      ∃ records, (inds.mapM fun i => i.ctors.toList.mapM (ctorWireAt t blob (ixAddr b) c ms)) =
        some records ∧ records.length = inds.length ∧ ctorsPins facts records = .ok ∧
      ∀ row ∈ records, ∀ rec ∈ row, CtorShape rec
  | [], _ => ⟨rfl, [], rfl, rfl, rfl, by simp⟩
  | ind :: rest, all => by
    obtain ⟨safe, params, levels, _, row, read, ok, head⟩ := all ind (List.mem_cons_self)
    obtain ⟨tail, rows, loaded, size, pass, remaining⟩ :=
      gather rest (fun i h => all i (List.mem_cons_of_mem ind h))
    refine ⟨?_, row :: rows, ?_, by simp [size], ?_, ?_⟩
    · simp only [List.map_cons, indPins, Ix.Kernel.Reader.indRecordOf, safe, params, levels,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, tail]
    · simp [List.mapM_cons, read, loaded]
    · rw [ctorsPins, ok, pass]
      rfl
    · intro entry member
      rcases List.mem_cons.mp member with rfl | hit
      · exact head
      · exact remaining entry hit

/-- The primary block's two G1 checks, with the order and index counts
fixed by the recorded members and their checked telescopes. -/
def PrimaryPins (calls : List (Call F)) (b : ByteAddr) : Prop :=
  ∃ (bytes : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst)
      (first : Ixon.Inductive) (inds : List Ixon.Inductive),
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧
    ms.toList = inds.map .indc ∧ ms[0]? = some (.indc first) ∧
    ∀ (t : Ix.Kernel.RoleTable) (blob : _root_.Address → Option ByteArray) (facts : BlockFacts),
      t.check = .ok () → BlobCoverage calls blob →
      facts.nP = first.params.toNat → facts.nLvls = first.lvls.toNat →
      (∀ ind ∈ inds, Former t blob b c ms ind) ∧
      indPins facts (inds.map Ix.Kernel.Reader.indRecordOf) (inds.map fun i => i.indices.toNat) = .ok ∧
      ∃ records, (inds.mapM fun i => i.ctors.toList.mapM (ctorWireAt t blob (ixAddr b) c ms)) =
        some records ∧ records.length = inds.length ∧ ctorsPins facts records = .ok ∧
      ∀ row ∈ records, ∀ rec ∈ row, CtorShape rec

theorem CheckedOriginals.primary {calls : List (Call F)} {b : ByteAddr} {block : SV}
    (bounded : Bounded calls) (unique : ¬ HashConflict calls) (checked : CheckedOriginals calls b block) :
    PrimaryPins calls b := by
  obtain ⟨bytes, c, ms, clean, np, nl, hash, owner, decoded, shape, nonempty, small, only, every⟩ :=
    checked
  obtain ⟨inds, order⟩ := originalsMap _ only
  have atZero := Array.getElem?_eq_getElem nonempty
  obtain ⟨first, eq⟩ := only ms[0] (Array.mem_toList_iff.mpr (Array.getElem_mem nonempty))
  rw [eq] at atZero
  obtain ⟨_, params, levels, hn, hp, _⟩ := every 0 first atZero
  refine ⟨bytes, c, ms, first, inds, hash, owner, decoded, shape, order, atZero, ?_⟩
  intro t blob facts ht cover hparams hlevels
  have rows : ∀ ind ∈ inds, PrimaryRows t blob b c ms facts ind := by
    intro ind member
    have mem : Ixon.MutConst.indc ind ∈ ms.toList := by
      rw [order]
      exact List.mem_map_of_mem member
    obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at atI
    have entry := every i ind atI
    obtain ⟨_, p, l, hl, hnp, _⟩ := every i ind atI
    exact entry.primary ht cover bounded unique hash owner decoded shape small atI
      (hparams.trans (Ingress.natCast_inj_56 hp hnp (Value.field.inj (params.symm.trans p))))
      (hlevels.trans (Ingress.natCast_inj_56 (by omega) (by omega) (Value.field.inj (levels.symm.trans l))))
  exact ⟨fun ind mem => (rows ind mem).2.2.2.1, gather inds rows⟩

def PrimaryChecks (calls : List (Call F)) (d : Digest) : Prop :=
  CheckedBlocks calls d ∧
  (HashConflict calls ∨ (∃ blob, BlobCoverage calls blob) ∧
    ∀ rc block h b, AddressRef h b block →
      (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
      PrimaryPins calls b)

theorem primaryChecks_source : SourceSoundBounded PrimaryChecks := by
  intro d value heap calls observed bound
  have facts := checkedBlocks_source d value heap calls observed bound
  refine ⟨facts, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro unique
  refine ⟨coverage unique, ?_⟩
  intro rc block h b base member
  exact CheckedOriginals.primary bound unique (facts.2.resolve_left unique rc block h b base member)

theorem primaryChecks_circuit : CircuitSound PrimaryChecks :=
  circuitSound_of_bounded circuitToSource primaryChecks_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.primaryChecks_circuit [propext, Classical.choice, Quot.sound]
