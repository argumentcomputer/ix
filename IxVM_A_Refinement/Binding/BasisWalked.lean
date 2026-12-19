import IxVM_A_Refinement.Binding.FoldFamily
import IxVM_A_Refinement.Binding.RunPredicate
import IxVM_A_Refinement.Binding.StoreLevelsBasis

/-! # Walked and stored record coverage at the six basis groups

The binding fold starts below group 6 at the store `Rs 6`, which has the entries of the 24
committed basis rows, and at the environment of the kernel's pins (`bndOver_basis_at`):

* `walkedStored_basis`: every basis row that is no block is at the key of a pinned basis role,
  which the environment of the pins stores, and the walked roles of the basis groups are basis
  roles.
* `recordsStored_basis`: the same for every non-block row, checked or not.
* `basisOverW_of_run`, `basisOverW_bindingRun`: the basis hypothesis `BasisOverW` for every run
  whose table pins the prelude and whose store after the basis groups has the basis rows' entries.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Binding

open IxVM.Consistency
open IxVM.Refinement.Typing
open IxVM.Refinement.TableInhabit (basisEnv basisRoleOrder)
open IxVM.Refinement.StoreInhabit (basisStore basisRows)
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)

/-- **The walked records stored at the basis** (module docstring), at every store with the basis
rows' entries. -/
theorem walkedStored_basis {ρ : BRun} {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    (ht : t.check = .ok ()) (hpre : PreludePinned t)
    (hc : ∀ a, basisStore.consts.get? a = R.consts.get? a) :
    WalkedStored ρ t (· < 6) R basisEnv := by
  refine ⟨fun x c n hx hnb hlog hlogB hchk => ?_, fun r x hw hgr ha => ?_⟩
  · rw [← recordOf_storeCongr hc] at hx
    have hF : (StoreInhabit.isMutsInfo c.info || StoreInhabit.isBasisKey (keyOf ctab x)) = true :=
      List.all_eq_true.mp StoreInhabit.keys_pinned (x, c) (StoreInhabit.store_record_inv hx)
    have hnm : StoreInhabit.isMutsInfo c.info = false := by
      cases hi : c.info with
      | muts ms => exact absurd hi (hnb ms)
      | defn _ => rfl
      | axio _ => rfl
      | quot _ => rfl
      | recr _ => rfl
      | dPrj _ => rfl
      | iPrj _ => rfl
      | cPrj _ => rfl
      | rPrj _ => rfl
    rw [hnm, Bool.false_or] at hF
    obtain ⟨r, hrole, hkey⟩ := StoreInhabit.isBasisKey_role hF
    obtain ⟨ci, hfind, -⟩ := StoreInhabit.basisEnv_find hrole
    rw [(keyOf_basis' ht hpre hrole).mpr hkey]
    exact Option.isSome_iff_exists.mpr ⟨ci, hfind⟩
  · have hkey : keyOf t x = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf (wf_of_check ht) ha
    obtain ⟨ci, hfind, -⟩ :=
      StoreInhabit.basisEnv_find (StoreInhabit.groupRole_basis hgr (role_mem_roleGroup r))
    rw [hkey]
    exact Option.isSome_iff_exists.mpr ⟨ci, hfind⟩

/-- **The non-block records stored at the basis.** -/
theorem recordsStored_basis {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    (ht : t.check = .ok ()) (hpre : PreludePinned t)
    (hc : ∀ a, basisStore.consts.get? a = R.consts.get? a) :
    RecordsStored t R basisEnv := by
  intro x c hx hnb
  rw [← recordOf_storeCongr hc] at hx
  have hF : (StoreInhabit.isMutsInfo c.info || StoreInhabit.isBasisKey (keyOf ctab x)) = true :=
    List.all_eq_true.mp StoreInhabit.keys_pinned (x, c) (StoreInhabit.store_record_inv hx)
  have hnm : StoreInhabit.isMutsInfo c.info = false := by
    cases hi : c.info with
    | muts ms => exact absurd hi (hnb ms)
    | defn _ => rfl
    | axio _ => rfl
    | quot _ => rfl
    | recr _ => rfl
    | dPrj _ => rfl
    | iPrj _ => rfl
    | cPrj _ => rfl
    | rPrj _ => rfl
  rw [hnm, Bool.false_or] at hF
  obtain ⟨r, hrole, hkey⟩ := StoreInhabit.isBasisKey_role hF
  obtain ⟨ci, hfind, -⟩ := StoreInhabit.basisEnv_find hrole
  rw [(keyOf_basis' ht hpre hrole).mpr hkey]
  exact Option.isSome_iff_exists.mpr ⟨ci, hfind⟩

/-- **The basis hypothesis** for every run whose table pins the prelude and whose store after the
basis groups has the basis rows' entries. -/
theorem basisOverW_of_run (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    {Run : Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop}
    (hrun : ∀ t ρ Rs, Run t ρ Rs → PreludePinned t ∧
      (∀ a, (Rs 6).consts.get? a = basisStore.consts.get? a) ∧
      ∀ a, (Rs 6).blobs.get? a = basisStore.blobs.get? a) :
    BasisOverW.{u} L Run := by
  intro t ρ Rs hr hall ht
  obtain ⟨hpre, hc, hb⟩ := hrun t ρ Rs hr
  have hc' : ∀ a, basisStore.consts.get? a = (Rs 6).consts.get? a := fun a => (hc a).symm
  have hb' : ∀ a, basisStore.blobs.get? a = (Rs 6).blobs.get? a := fun a => (hb a).symm
  exact ⟨basisEnv, bndOver_storeCongr hc' hb' (bndOver_basis_at L ht hpre hall),
    walkedStored_basis ht hpre hc', recordsStored_basis ht hpre hc',
    (storeLevelsParams_basis t).of_storeCongr hc'⟩

/-- **The basis hypothesis for a binding run.** -/
theorem basisOverW_bindingRun (L : Ix.Kernel.Env .anon → NativeFam .anon → Prop)
    (calls : List (Call F)) : BasisOverW.{u} L (BindingRun calls) :=
  basisOverW_of_run L fun _ _ _ h => ⟨h.preludePinned, h.basisConsts, h.basisBlobs⟩

end IxVM.Refinement.Binding
