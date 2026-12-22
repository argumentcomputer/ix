import IxCK.Kernel.Verify.Rebase
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports

/-!
# Axiom and import audit for `IxCK` `fvar` rebasing and α-renaming invariance

Verifies:
1. Both `IxCK.Kernel.Checker.Rebase` and `IxCK.Kernel.Verify.Rebase` stay inside
   the kernel import allowlist (no Mathlib, no `Lean` outside the ruled
   elaboration-time importer, no `Admission`/`Audit` imports).
2. Every safe declaration across `IxCK.Kernel.Checker.Rebase` and
   `IxCK.Kernel.Verify.Rebase` depends only on the standard logical axioms
   `[propext, Classical.choice, Quot.sound]` (`#guard_module_axioms`).
3. Every public theorem of `IxCK.Kernel.Verify.Rebase` has its exact axiom set
   pinned via `#guard_msgs` `#print axioms`.
-/

namespace Ix.Kernel.RebaseAudit

private def rebaseImportAllowlist : Array Lean.Name :=
  #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]

private def rebaseElabImports : Ix.Kernel.Audit.ElaborationImports :=
  { importers := #[`IxCK.Kernel.BasisGen], allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }

private def rebaseImportDenylist : Array Lean.Name :=
  #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit]

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Checker.Rebase, `IxCK.Kernel.Verify.Rebase] rebaseImportAllowlist rebaseElabImports rebaseImportDenylist

#guard_module_axioms
  IxCK.Kernel.Checker.Rebase
  IxCK.Kernel.Verify.Rebase

/-! ## Syntactic, roundtrip, and scope-bound theorems -/

/-- info: 'Ix.Kernel.unrebaseFvars_rebaseFvars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.unrebaseFvars_rebaseFvars

/-- info: 'Ix.Kernel.rebaseFvars_unrebaseFvars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.rebaseFvars_unrebaseFvars

/-- info: 'Ix.Kernel.fvarRange_rebaseFvars_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.fvarRange_rebaseFvars_le

/-- info: 'Ix.Kernel.hasFvar_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.hasFvar_false_iff

/-- info: 'Ix.Kernel.WScoped_rebaseFvars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.WScoped_rebaseFvars

/-- info: 'Ix.Kernel.WScoped_unrebaseFvars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.WScoped_unrebaseFvars

/-- info: 'Ix.Kernel.unrebaseResult_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.unrebaseResult_eq

/-- info: 'Ix.Kernel.rebaseOne_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.rebaseOne_spec

/-- info: 'Ix.Kernel.rebasePair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.rebasePair_spec

/-! ## Closed-subterm `depth := 0` invariance (`CheckM`) -/

/-- info: 'Ix.Kernel.whnfCore_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfCore_closed_depth_zero

/-- info: 'Ix.Kernel.whnf_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnf_closed_depth_zero

/-- info: 'Ix.Kernel.inferTypeCore_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeCore_closed_depth_zero

/-- info: 'Ix.Kernel.inferTypeIO_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeIO_closed_depth_zero

/-- info: 'Ix.Kernel.isDefEqCore_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.isDefEqCore_closed_depth_zero

/-- info: 'Ix.Kernel.annotateCore_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.annotateCore_closed_depth_zero

/-! ## Open-term `unrebaseFvars` / `rebaseFvars` / `rebaseOne` / `rebasePair` (`CheckM`) -/

/-- info: 'Ix.Kernel.whnfCore_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfCore_unrebase

/-- info: 'Ix.Kernel.whnf_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnf_unrebase

/-- info: 'Ix.Kernel.inferTypeCore_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeCore_unrebase

/-- info: 'Ix.Kernel.inferTypeIO_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeIO_unrebase

/-- info: 'Ix.Kernel.isDefEqCore_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.isDefEqCore_unrebase

/-- info: 'Ix.Kernel.annotateCore_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.annotateCore_unrebase

/-- info: 'Ix.Kernel.whnfCore_rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfCore_rebase

/-- info: 'Ix.Kernel.whnf_rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnf_rebase

/-- info: 'Ix.Kernel.inferTypeCore_rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeCore_rebase

/-- info: 'Ix.Kernel.inferTypeIO_rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeIO_rebase

/-- info: 'Ix.Kernel.isDefEqCore_rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.isDefEqCore_rebase

/-- info: 'Ix.Kernel.annotateCore_rebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.annotateCore_rebase

/-- info: 'Ix.Kernel.whnfCore_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfCore_rebaseOne

/-- info: 'Ix.Kernel.whnf_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnf_rebaseOne

/-- info: 'Ix.Kernel.inferTypeCore_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeCore_rebaseOne

/-- info: 'Ix.Kernel.inferTypeIO_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeIO_rebaseOne

/-- info: 'Ix.Kernel.annotateCore_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.annotateCore_rebaseOne

/-- info: 'Ix.Kernel.isDefEqCore_rebasePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.isDefEqCore_rebasePair

/-! ## `SilentM` closed-subterm and open-term invariance theorems -/

/-- info: 'Ix.Kernel.whnfCoreSilent_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfCoreSilent_closed_depth_zero

/-- info: 'Ix.Kernel.whnfSilent_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfSilent_closed_depth_zero

/-- info: 'Ix.Kernel.inferTypeSilent_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeSilent_closed_depth_zero

/-- info: 'Ix.Kernel.inferIOSilent_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferIOSilent_closed_depth_zero

/-- info: 'Ix.Kernel.isDefEqSilent_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.isDefEqSilent_closed_depth_zero

/-- info: 'Ix.Kernel.annotateSilent_closed_depth_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.annotateSilent_closed_depth_zero

/-- info: 'Ix.Kernel.whnfCoreSilent_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfCoreSilent_unrebase

/-- info: 'Ix.Kernel.whnfSilent_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfSilent_unrebase

/-- info: 'Ix.Kernel.inferTypeSilent_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeSilent_unrebase

/-- info: 'Ix.Kernel.inferIOSilent_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferIOSilent_unrebase

/-- info: 'Ix.Kernel.isDefEqSilent_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.isDefEqSilent_unrebase

/-- info: 'Ix.Kernel.annotateSilent_unrebase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.annotateSilent_unrebase

/-- info: 'Ix.Kernel.whnfCoreSilent_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfCoreSilent_rebaseOne

/-- info: 'Ix.Kernel.whnfSilent_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.whnfSilent_rebaseOne

/-- info: 'Ix.Kernel.inferTypeSilent_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferTypeSilent_rebaseOne

/-- info: 'Ix.Kernel.inferIOSilent_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.inferIOSilent_rebaseOne

/-- info: 'Ix.Kernel.isDefEqSilent_rebasePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.isDefEqSilent_rebasePair

/-- info: 'Ix.Kernel.annotateSilent_rebaseOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Kernel.annotateSilent_rebaseOne

end Ix.Kernel.RebaseAudit
