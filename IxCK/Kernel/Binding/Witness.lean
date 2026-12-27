import IxCK.Kernel.Verify.Cached.SilentRef
import IxCK.Kernel.Binding.Witness.Defs
import IxCK.Kernel.Binding.Witness.Chunks1a
import IxCK.Kernel.Binding.Witness.Chunks1b
import IxCK.Kernel.Binding.Witness.Chunks2a
import IxCK.Kernel.Binding.Witness.Chunks2b
import IxCK.Kernel.Binding.Witness.Chunks2c
import IxCK.Kernel.Binding.Witness.Chunks2d
import IxCK.Kernel.Binding.Witness.Chunks3
import IxCK.Kernel.Binding.Witness.Chunks4a
import IxCK.Kernel.Binding.Witness.Chunks4b
import IxCK.Kernel.Binding.Witness.Chunks5
import IxCK.Kernel.Binding.Witness.Chunks6
import IxCK.Kernel.Binding.Witness.PostChecks
import IxCK.Kernel.Binding.Witness.Eqns1
import IxCK.Kernel.Binding.Witness.Eqns2
import IxCK.Kernel.Binding.Witness.Eqns3

/-! # Synthetic 108-role witness for `IxCK.Kernel.Binding`

Assembles the independent chunked kernel checks (`Chunks1`..`Chunks6`,
`PostChecks`, `Eqns1`..`Eqns3`) over the synthetic 108-role environment
defined in `IxCK.Kernel.Binding.Witness.Defs` into `synthDecls_accepted`,
`synthEnv_has_model`, `synthEnv_consistent`, and `binding_108_witness`. -/

namespace Ix.Kernel.Binding

open Ix.Kernel (RoleTable Evidences Env Declaration)
open SetTheory

/-- The full 108-role synthetic stream is accepted by IxCK's certified `.verified` silent checker. -/
theorem synthDecls_accepted :
    Ix.Kernel.checkDeclsSilentAllPre .verified synthFuel true synthEvidences synthDecls = .ok synthEnv := by
  have h := checkDeclsSilentPreFrom_append_map chunk1a_ok chunk1b_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk2_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk3a_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk3b_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk4a_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk4b_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk5a_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk5b_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk5c_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk6a_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk6b_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk7_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk8_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk9a_ok
  have h := checkDeclsSilentPreFrom_append_map h chunk9b1_ok
  exact checkDeclsSilentPreFrom_append_map h chunk9b2_ok

/-- The synthetic 108-role environment has a set-theoretic model in every `SetTheory V`. -/
theorem synthEnv_has_model (V : Type w) [SetTheory V] :
    Nonempty (Ix.Kernel.Model V synthEnv) :=
  Ix.Kernel.checkDeclsSilentPre_model V synthDecls_accepted

/-- The synthetic 108-role environment is semantically consistent in every `SetTheory V`. -/
theorem synthEnv_consistent (V : Type w) [SetTheory V] :
    Ix.Kernel.Consistent synthEnv :=
  Ix.Kernel.consistent_of_model V (synthEnv_has_model V)

theorem synthEnv_wf : Ix.Kernel.EnvWF synthEnv :=
  envWFCheck_sound (Ix.Kernel.mkTrieOfEnv_agree synthEnv) synthEnv_wf_ok

theorem synthEnv_storeClosed : Ix.Kernel.StoreClosed synthEnv :=
  Ix.Kernel.StoreClosed.of_envWF synthEnv_wf

theorem synthEnv_baseKit : BaseKit synthEnv :=
  baseKit_of_check synthEnv_wf synthEnv_bk_ok

/-- All 77 role groups (all 108 roles) satisfy `Shapes (· < 77)` in `synthEnv`. -/
theorem synthEnv_shapes : Shapes (· < 77) synthEnv := by
  have hstr := synthEnv_strLitSupported
  unfold Ix.Kernel.strLitSupported at hstr
  simp only [Bool.and_eq_true, and_assoc] at hstr
  obtain ⟨_, hStrTy, hStrOfList, hListTy, hListNil, hListCons, hCharTy, hCharOfNat⟩ := hstr
  have hag := Ix.Kernel.mkTrieOfEnv_agree synthEnv
  exact
    { bool := fun _ => ⟨synthEnv_baseKit.boolPinned, synthEnv_baseKit.boolCtorsStored,
        synthEnv_baseKit.boolCtorsTyped⟩
      char := fun _ => hCharTy
      string := fun _ => hStrTy
      list := fun _ => ⟨hListTy, hListNil, hListCons⟩
      charOfNat := fun _ => hCharOfNat
      stringOfList := fun _ => hStrOfList
      iff := fun _ => iffPinned_of_check synthEnv_iff_ok
      nonempty := fun _ => nonemptyPinned_of_check synthEnv_ne_ok
      eqns := fun r h46 _ => by
        rcases eqns_batches_cover r h46 with h1 | h2 | h3
        · exact roleShape_of_check hag (List.all_eq_true.mp synthEnv_eqns1_ok r h1)
        · exact roleShape_of_check hag (List.all_eq_true.mp synthEnv_eqns2_ok r h2)
        · exact roleShape_of_check hag (List.all_eq_true.mp synthEnv_eqns3_ok r h3) }

/-- `synthEnv` witnesses `PrimEqnEnv` for all 18 equation-specified primitive operations. -/
theorem synthEnv_primEqnEnv : PrimEqnEnv synthEnv :=
  primEqnEnv_of_shapes synthEnv_baseKit synthEnv_strLitSupported synthEnv_shapes

/-! ### Headline 108-role `Binding` non-vacuity witness -/

/-- **Non-vacuity of the 108-role `Binding` specification**: there exist a canonical
108-role `RoleTable` (all 108 roles bound, wire-canonical, `check = .ok ()`) and a
kernel-accepted `IxCK` environment (`checkDeclsSilentAllPre`) that admits a
set-theoretic model in every `SetTheory V` and satisfies `BaseKit`, `strLitSupported`,
`Shapes (· < 77)`, and `PrimEqnEnv`. -/
theorem binding_108_witness (V : Type w) [SetTheory V] :
    ∃ (tbl : RoleTable) (ds : List (Declaration .anon)) (ev : Evidences .anon)
      (env : Env .anon) (F : Nat),
      tbl.bound.size = 108 ∧
      (∀ r : Role, (tbl.addressOf? r).isSome = true) ∧
      tbl.wireWF = true ∧
      RoleTable.ofBytes tbl.toBytes = some tbl ∧
      tbl.check = .ok () ∧
      Ix.Kernel.checkDeclsSilentAllPre .verified F true ev ds = .ok env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      BaseKit env ∧
      Ix.Kernel.strLitSupported env = true ∧
      Shapes (· < 77) env ∧
      PrimEqnEnv env :=
  ⟨synthRoleTable, synthDecls, synthEvidences, synthEnv, synthFuel,
   synthRoleTable_bound_size, synthRoleTable_allBound, synthRoleTable_wireWF,
   synthRoleTable_roundtrip, synthRoleTable_check, synthDecls_accepted,
   synthEnv_has_model V, synthEnv_consistent V, synthEnv_baseKit,
   synthEnv_strLitSupported, synthEnv_shapes, synthEnv_primEqnEnv⟩

/-! ## Axiom fences -/

/-- info: 'Ix.Kernel.Binding.binding_108_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Binding.binding_108_witness

/-- info: 'Ix.Kernel.Binding.synthEnv_has_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.Binding.synthEnv_has_model

end Ix.Kernel.Binding
