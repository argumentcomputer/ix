import Ix.Cert.Aggr.V7QuadRows

/-! Ordered row correspondence for two-child v7 controllers. The entry trace
must contain exactly two decoder calls. Their order, including multiplicity,
identifies their slots even when the two children have the same kind. -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)

private def readDecoder (c : Call F) : Option (List F) :=
  match c.args with
  | [_, claim, _, _, _] => decoderWords c.heap claim
  | _ => none

/-- Read the two actual canonical rows, left first. Do not search for
matching digests in an unordered collection of calls. -/
def pairRows (calls : Calls) : Option (List F × List F) :=
  match calls.filter (fun c => c.name == decoder) with
  | [a, b] => Option.map₂ Prod.mk (readDecoder a) (readDecoder b)
  | _ => none

private theorem pairRows_exact {a b : Call F} {calls : Calls} {left right : List F}
    (rows : pairRows calls = some (left, right)) (order : [a, b].Sublist calls)
    (ha : a.name = decoder) (hb : b.name = decoder) :
    readDecoder a = some left ∧ readDecoder b = some right := by
  have picked := order.filter (fun c => c.name == decoder)
  simp only [List.filter_cons, ha, hb, beq_self_eq_true, ↓reduceIte, List.filter_nil] at picked
  unfold pairRows at rows
  split at rows
  · rename_i x y h
    rw [h] at picked
    obtain ⟨rfl, rfl, _⟩ := List.cons.inj (picked.eq_of_length rfl)
    cases la : readDecoder a <;> cases rb : readDecoder b <;>
      simp [Option.map₂, la, rb] at rows
    exact ⟨congrArg some rows.1, congrArg some rows.2⟩
  · contradiction

/-- All evidence is for the same invocation of the numbered slot. Both the
decoder read and the claim's full-width interpretation refer to `words`. -/
def SlotRow (s : Checked) (slot kind : F) (vmAddr selfAddr : Val) (vi ai : Nat)
    (allowed : Digest16) (h : Heap F) (d : Val) (h' : Heap F) (words : List F) : Prop :=
  ∃ rows claim out,
    ChildVerification s kind vmAddr selfAddr h rows h' slot ∧
    SoleRow h' rows claim ∧ decoderWords h' claim = some words ∧
    ChildClaim kind vi ai allowed out words ∧ d = digestValue out ∧
    ∀ i, (out i).val < 2^32

variable {s : Checked} {vmAddr selfAddr : Val} {vi ai : Nat} {allowed : Digest16}

private theorem slotDecoder {kind slot : F} {h h' : Heap F} {d : Val} {cs : Calls}
    (child : ObsFn (W s) dispatch [.field kind, .field slot, vmAddr, selfAddr,
        natV vi, natV ai, digestValue allowed] h d h' cs) :
    ∃ c ∈ cs, c.name = decoder ∧
      ∀ words, readDecoder c = some words → SlotRow s slot kind vmAddr selfAddr vi ai allowed h d h' words := by
  obtain ⟨rows, claim, mid, _, verified, one, checked, called, _⟩ := observedChild child
  refine ⟨_, called, rfl, ?_⟩
  intro words read
  change decoderWords mid claim = some words at read
  obtain ⟨rep, small⟩ := decoderWords_sound read
  obtain ⟨rfl, out, eq, fits, typed⟩ := checkedChildOfLength rep small checked
  exact ⟨rows, claim, out, verified, one, read, typed, eq, fits⟩

/-- Recover the slot correspondence from the order of the two actual
invocations in the controller's call tree. -/
theorem pairSlotRows {leftKind rightKind : F} {h m h' : Heap F} {d e : Val}
    {left right : List F} {cs₀ cs₁ calls : Calls}
    (rows : pairRows calls = some (left, right))
    (sub : (cs₀ ++ cs₁).Sublist calls)
    (child₀ : ObsFn (W s) dispatch [.field leftKind, .field 0, vmAddr, selfAddr,
      natV vi, natV ai, digestValue allowed] h d m cs₀)
    (child₁ : ObsFn (W s) dispatch [.field rightKind, .field 1, vmAddr, selfAddr,
      natV vi, natV ai, digestValue allowed] m e h' cs₁) :
    SlotRow s 0 leftKind vmAddr selfAddr vi ai allowed h d m left ∧
    SlotRow s 1 rightKind vmAddr selfAddr vi ai allowed m e h' right := by
  obtain ⟨a, mem₀, ha, bind₀⟩ := slotDecoder child₀
  obtain ⟨b, mem₁, hb, bind₁⟩ := slotDecoder child₁
  have order : [a, b].Sublist calls :=
    ((List.singleton_sublist.mpr mem₀).append (List.singleton_sublist.mpr mem₁)).trans sub
  obtain ⟨la, rb⟩ := pairRows_exact rows order ha hb
  exact ⟨bind₀ left la, bind₁ right rb⟩

end Ix.Cert.Aggr.V7Child
