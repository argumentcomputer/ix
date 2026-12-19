import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers
import IxCC.Cfg.Rc.Proof.Physical.FusedLexical

/-! The history needed at a non-tail return. Physical slots may be recycled,
while old logical location mappings remain available for stale registers.
This relation composes across arbitrarily many allocations in a callee. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

variable {nc : Bool}
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Rt.Rc.Procs

structure HeapHistory (oldSize : Nat) (oldAddresses : AddressMap)
    (newSize : Nat) (newAddresses : AddressMap) : Prop where
  growth : oldSize ≤ newSize
  retained : ∀ location, location < oldSize → newAddresses location = oldAddresses location

theorem HeapHistory.refl (size : Nat) (addresses : AddressMap) :
    HeapHistory size addresses size addresses := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem HeapHistory.trans {size₀ size₁ size₂ : Nat} {addresses₀ addresses₁ addresses₂ : AddressMap}
    (first : HeapHistory size₀ addresses₀ size₁ addresses₁)
    (second : HeapHistory size₁ addresses₁ size₂ addresses₂) :
    HeapHistory size₀ addresses₀ size₂ addresses₂ := by
  refine ⟨Nat.le_trans first.growth second.growth, ?_⟩
  intro location before
  exact (second.retained location (Nat.lt_of_lt_of_le before first.growth)).trans
    (first.retained location before)

theorem HeapHistory.allocate (H : Own.Heap nc) (body : Own.Body)
    (addresses : AddressMap) (address : Lir.Word) :
    HeapHistory H.size addresses (H.alloc .rc body).2.size
      (Native.placeFresh addresses H.size address) := by
  refine ⟨?_, ?_⟩
  · simp [Own.Heap.alloc, Own.Heap.size]
  · intro location before
    simp [Native.placeFresh, Nat.ne_of_lt before]

theorem HeapHistory.value {oldSize newSize : Nat} {oldAddresses newAddresses : AddressMap}
    (history : HeapHistory oldSize oldAddresses newSize newAddresses)
    {value : Own.RVal} (bounded : Own.Plain.Bounded oldSize value) :
    valueWord newAddresses value = valueWord oldAddresses value := by
  cases value with
  | loc location => exact history.retained location bounded
  | lit literal => cases literal <;> rfl
  | ctor0 ctor => rfl
  | erased => rfl

theorem HeapHistory.words {oldSize newSize bound : Nat} {oldAddresses newAddresses : AddressMap}
    (history : HeapHistory oldSize oldAddresses newSize newAddresses)
    {D : Nat → Prop} {source : Own.Env} {target : Lir.Env}
    (registers : FusedWords oldAddresses D bound source target)
    (bounded : Own.Plain.EnvBounded oldSize source) :
    FusedWords newAddresses D bound source target := by
  refine ⟨registers.dom, ?_⟩
  intro x value lookup live
  obtain ⟨word, represented, physical⟩ := registers.word lookup live
  exact ⟨word, (history.value (bounded x value lookup)).trans represented, physical⟩

end IxCC.Cfg.Rc.Native.Spec
