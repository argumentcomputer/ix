import IxVM_A_Refinement.Ordinary.OrdinaryCircuit
import IxVM_A_Refinement.Ingress.Decode

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue projectValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Refinement.Obs IxVM.Refinement.Ingress

set_option autoImplicit false
set_option maxHeartbeats 3100000

/-- Every address proposed by the reverse index is a full ordinary
record, decoded without remainder. Its actual contents are pinned to
the hashed bytes and to the loader's return value. -/
def ExactLocator (calls : List (Call F)) (locator : SV) (atHint : Heap F) : Prop :=
  ∃ (raw : SV) (bytes : List UInt8) (c : Ixon.Constant) (input record rest : SV) (m after : Heap F)
      (sub : List (Call F)),
    loadValue atHint locator = .ok raw ∧ bytes.length < 4294967296 ∧
    Hashed calls ⟨bytes.toArray⟩ ∧
    (∀ i, (hi : i < 32) → projectValue raw i = .ok (bv (Blake3.Pure.digest bytes)[i])) ∧
    Ixon.deConstantExact ⟨bytes.toArray⟩ = .ok c ∧
    c.info.maxLvls < Ixon.maxLevelCount ∧ ConstantTablesValid c ∧
    Stream m bytes input ∧
    ObsFn W "IxonDeserialize::get_constant" [input] m (.tuple [record, rest]) after sub ∧
    RepConstant after c record ∧
    loadValue after rest = .ok (.construct Names.«Lists::Node<Field>» "Nil" [])

theorem Authenticated.decode {calls : List (Call F)} {locator : SV} {h : Heap F}
    (a : Authenticated calls locator h) : ExactLocator calls locator h := by
  obtain ⟨raw, bytes, inp, record, rest, m, after, sub, load, small, hash, pinned,
    stream, decoded, exhausted⟩ := a
  have init : Aiur.Library.Bytes.RepByteStream byteStreamEnum m (bytes.drop 0) inp := by
    simpa [IxVM.Refinement.Ingress.Stream, byteStreamEnum] using stream
  obtain ⟨_, c, n, cVal, restPtr, ok, eq, max, _, _, _, tables, rep, tail⟩ :=
    get_constant_spec init decoded
  simp only [Nat.zero_add] at ok tail
  simp only [Aiur.Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨_, _⟩ := eq
  subst cVal restPtr
  have span := Ixon.Verify.ConstantBounds.getConstant_bound
    { idx := 0, bytes := ⟨bytes.toArray⟩ } { idx := n, bytes := ⟨bytes.toArray⟩ } c
    (Nat.zero_le _) ok
  have final : n = (⟨bytes.toArray⟩ : ByteArray).size := by
    have left : bytes.length ≤ n := List.drop_eq_nil_iff.mp (repList_nil_of_load tail exhausted)
    have right : n ≤ bytes.length := by simpa [ByteArray.size] using span.within
    simpa [ByteArray.size] using Nat.le_antisymm right left
  have exactRead : Ixon.deConstantExact ⟨bytes.toArray⟩ = .ok c := by
    unfold Ixon.deConstantExact Ixon.runGetExact EStateM.run
    rw [ok]
    simp [final]
  exact ⟨_, _, _, _, _, _, _, _, _, load, small, hash, pinned, exactRead,
    max, tables, stream, decoded, rep, exhausted⟩

def CheckedLocators (calls : List (Call F)) (d : Digest) : Prop :=
  OrdinaryFamilies calls d ∧
  ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid after, Observed "KernelModeled::family_locator" [block] h locator mid ∧
      ExactLocator calls locator mid ∧ CheckedFamily rc block locator mid after

theorem checkedLocators_source : IxVM.Consistency.SourceSoundBounded CheckedLocators := by
  intro d value heap calls observed bound
  have checked := ordinaryFamilies_source d value heap calls observed bound
  refine ⟨checked, fun rc block h mem => ?_⟩
  obtain ⟨_, _, _, hint, auth, family⟩ := checked.2.2 rc block h mem
  exact ⟨_, _, _, hint, auth.decode, family⟩

theorem checkedLocators_circuit : CircuitSound CheckedLocators :=
  IxVM.Consistency.circuitSound_of_bounded IxVM.Consistency.circuitToSource checkedLocators_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.checkedLocators_circuit [propext, Classical.choice, Quot.sound]
