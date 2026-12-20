import IxVM_A_Refinement.Ordinary.Authentication
import IxVM_A.Obs.Blake3

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue projectValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement.Obs IxVM.Refinement.Ingress

set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem locator_shape {block loc raw : SV} {h m : Heap F} {cs : List (Call F)}
    (hint : ObsFn W "KernelModeled::family_locator" [block] h loc m cs)
    (loaded : loadValue m loc = .ok raw) :
    ∃ xs : List SV, raw = .tuple xs ∧ xs.length = 32 := by
  match «KernelModeled::family_locator».obs hint with
  | .run (he_dylovizb := out) (hm_tddypvcm := stored) (ev_bmhvypxf := convert) .. =>
    rw [out, stored] at loaded
    have same := Except.ok.inj (loaded.symm.trans (loadValue_snoc _ _))
    match «Blake3::address_from_fields».obs convert with
    | .run (he819 := vector) .. => exact ⟨_, same.trans vector, rfl⟩

theorem locator_digest {block loc raw : SV} {h m : Heap F} {cs : List (Call F)}
    (hint : ObsFn W "KernelModeled::family_locator" [block] h loc m cs)
    (loaded : loadValue m loc = .ok raw)
    {d : Vector UInt8 32} (pins : ∀ i, (hi : i < 32) → projectValue raw i = .ok (bv d[i])) :
    loadValue m loc = .ok (digestV d) := by
  obtain ⟨xs, rfl, count⟩ := locator_shape hint loaded
  rw [loaded, digestV]
  congr 2
  apply List.ext_getElem
  · simp [count]
  intro i hi hj
  have inRange := count ▸ hi
  have same := (pins i inRange).trans (proj_digestV d i inRange).symm
  rw [digestV, proj_getElem _ _ hi, proj_getElem _ _ hj] at same
  exact Except.ok.inj same

end IxVM_A.Ordinary
