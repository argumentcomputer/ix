import IxVM_A_Refinement.Ordinary.FamilyPins
import IxVM_A_Refinement.Ordinary.CanonicalMinor

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 100000

/-- All rows of the physical recursor block are in generated class
order. The comparison uses the total number of generated minor domains
and each target's authenticated index count and constructor arities. -/
def RecursorsPinned (calls : List (Call F)) (flat : SV) (delta : Nat)
    (first : Ixon.Inductive) (ms : Array Ixon.MutConst) : Prop :=
  (∀ (i : Nat) (r : Ixon.Recursor), ms[i]? = some (.recr r) →
    r.isUnsafe = false ∧ r.k = false ∧ r.motives.toNat = ms.size ∧
    r.params.toNat = first.params.toNat ∧ r.lvls.toNat = first.lvls.toNat + delta ∧
    r.minors.toNat = (ms.toList.map ruleCount).sum ∧ RuleArity calls flat i r) ∧
  (classShapesAt ms.toList).length = ms.size ∧
  totalCtors (classShapesAt ms.toList) = (ms.toList.map ruleCount).sum ∧
  ∀ facts : BlockFacts,
    facts.nP = first.params.toNat → facts.nLvls = first.lvls.toNat →
    (if facts.large then 1 else 0) = delta → facts.k = false →
    recPins facts (classShapesAt ms.toList).length (totalCtors (classShapesAt ms.toList))
      (recordRows ms.toList) (classShapesAt ms.toList) = .ok

def Aligned (calls : List (Call F)) (a : ByteAddr) (block flat off : SV)
    (ms : Array Ixon.MutConst) : Prop :=
  ∃ entries endHeap, Generated calls a block flat off entries endHeap ∧ entries.length = ms.size ∧
    ∀ (i : Nat) (r : Ixon.Recursor), ms[i]? = some (.recr r) →
      ∃ item, entries[i]? = some item ∧ TargetShape calls endHeap item r

def Selection (calls : List (Call F)) (block : SV) (h : Heap F)
    (a b : ByteAddr) (locator : SV) (mid : Heap F) : Prop :=
  ∃ (bytes : ByteArray)
      (c : Ixon.Constant) (ms : Array Ixon.MutConst) (flat : SV) (delta : Nat)
      (input : ByteArray) (source : Ixon.Constant) (members : Array Ixon.MutConst)
      (first : Ixon.Inductive),
      AddressRef h a block ∧ PrimaryPins calls a ∧ delta ≤ 1 ∧
      Hashed calls input ∧ _root_.Address.blake3Pure input = Core.ixAddr a ∧
      Ixon.deConstantExact input = .ok source ∧ source.info = .muts members ∧
      members[0]? = some (.indc first) ∧
      ElimRead calls a source members first (.field (delta : F)) ∧
      Observed "KernelModeled::family_locator" [block] h locator mid ∧ AddressRef mid b locator ∧
      Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
      Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ 1 < ms.size ∧
      (∀ m ∈ ms.toList, ∃ r, m = .recr r) ∧
      (∃ start after, Observed "KernelModeled::reconstruct_flat" [block, .field (delta : F)] start flat after) ∧
      Aligned calls a block flat (.field (delta : F)) ms ∧ RecursorsPinned calls flat delta first ms

theorem CheckedRecord.selection {calls : List (Call F)} {block locator : SV} {h mid after : Heap F}
    {a b : ByteAddr} (bound : Bounded calls) (unique : ¬ HashConflict calls)
    (hint : Observed "KernelModeled::family_locator" [block] h locator mid)
    (ref : AddressRef mid b locator) (base : AddressRef h a block)
    (pins : PrimaryPins calls a) (rec : CheckedRecord calls block locator b a after) :
    Selection calls block h a b locator mid := by
  obtain ⟨bytes, c, ms, clean, originals, flat, own, family, np, bnl, off, start, entries,
    hash, address, exactRead, shape, large, _, only, entrySize, checked, reconstructed, counts,
    _, generated⟩ := rec
  obtain ⟨input, source, members, first, hashed, key, read, table, zero, levels, params,
    lsmall, psmall, bit, evidence⟩ := counts
  obtain ⟨delta, small, offset⟩ : ∃ delta : Nat, delta ≤ 1 ∧ off = .field (delta : F) := by
    rcases bit with rfl | rfl
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩
  have aligned : Aligned calls a block flat off ms := by
    refine ⟨entries, after, generated, entrySize, ?_⟩
    intro i r atI
    obtain ⟨item, hit, _, target⟩ := (CheckedSibling.targetAndArity bound unique (checked i r atI)).2
    exact ⟨item, hit, target⟩
  have actual := evidence (fun x y hx hy equal => Classical.byContradiction fun ne =>
    unique ⟨x, y, hx, hy, ne, equal⟩)
  rw [offset] at reconstructed aligned actual
  refine ⟨bytes, c, ms, flat, delta, input, source, members, first,
    base, pins, small, hashed, key, read, table, zero, actual, hint, ref, hash, address, exactRead, shape,
    large, only, reconstructed, aligned, ?_⟩
  have matched := targets (calls := calls) (endHeap := after) entries ms.toList
    (by simpa using entrySize) only (by
      intro i r hit
      rw [Array.getElem?_toList] at hit
      obtain ⟨item, atI, size, _⟩ := (CheckedSibling.targetAndArity bound unique (checked i r hit)).2
      exact ⟨item, atI, size⟩)
  have every : ∀ (i : Nat) (r : Ixon.Recursor), ms[i]? = some (.recr r) →
      r.isUnsafe = false ∧ r.k = false ∧ r.motives.toNat = ms.size ∧
      r.params.toNat = first.params.toNat ∧ r.lvls.toNat = first.lvls.toNat + delta ∧
      r.minors.toNat = (ms.toList.map ruleCount).sum ∧ RuleArity calls flat i r := by
    intro i r atI
    have row := checked i r atI
    obtain ⟨npEq, levelEq⟩ := row.counts params levels offset small lsmall psmall
    exact ⟨row.1, row.2.1, row.2.2.1, npEq, levelEq, row.minors bound unique matched,
      (CheckedSibling.targetAndArity bound unique row).1⟩
  obtain ⟨len, sum⟩ := totals ms.toList only
  have sizeSlots : (classShapesAt ms.toList).length = ms.size := len.trans Array.length_toList
  refine ⟨every, sizeSlots, sum, ?_⟩
  intro facts p l largeElim noK
  rw [sizeSlots, sum]
  apply recGate _ only
  intro r hit
  obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp hit
  rw [Array.getElem?_toList] at atI
  obtain ⟨safe, k, nm, paramsEq, levelEq, count, _⟩ := every i r atI
  exact ⟨safe, by rw [l, largeElim]; exact levelEq, paramsEq.trans p.symm, nm, count, k.trans noK.symm⟩

def RecordChecks (calls : List (Call F)) (d : Digest) : Prop :=
  RuleChecks calls d ∧
  (HashConflict calls ∨ ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ a b locator mid, Selection calls block h a b locator mid)

theorem recordChecks_source : SourceSoundBounded RecordChecks := by
  intro d value heap calls observed bound
  have rules := ruleChecks_source d value heap calls observed bound
  have primary := rules.1
  refine ⟨rules, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro unique rc block h member
  obtain ⟨locator, mid, after, b, a, hint, ref, base, rec⟩ :=
    primary.1.1.2.resolve_left unique rc block h member
  have pins := primary.2.resolve_left unique |>.2 rc block h a base member
  exact ⟨a, b, locator, mid, CheckedRecord.selection bound unique hint ref base pins rec⟩

theorem recordChecks_circuit : CircuitSound RecordChecks :=
  circuitSound_of_bounded circuitToSource recordChecks_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.recordChecks_circuit [propext, Classical.choice, Quot.sound]
