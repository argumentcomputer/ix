import IxSpec.IxCK.Kernel
import IxSpec.IxCK.Admission
import IxSpec.IxCK.Tier
import IxSpec.IxCK.Resource

/-!
# IxCK — Main Theorems Index

This module re-exports all main theorem statements of the certified Ixon kernel
(`IxCK`), with `sorry` proof bodies and all exact underlying definitions
available for Go-to-Definition navigation:

1. [`IxSpec.IxCK.Admission`](IxCK/Admission.lean) — **Certified byte entry** (`Ix.Kernel.Admission.checkBytes`):
   * `checkBytes_has_model`, `checkBytes_has_model_values`, `checkBytes_model_values`
   * `checkBytes_no_proof_of_False`, `checkBytes_no_False_theorem`, `checkBytesWith_no_False_reference`
   * `checkBytes_authentic`, `checkBytes_binding`, `checkBytes_resources`
   * `checkBytes_reading`, `checkBytes_consts`, `checkBytes_refines_ref`
   * `checkBytesStrict_checkBytes`, `checkBytesStrict_strict`, `checkBytesStrict_has_model`, `checkBytesStrict_consts`
   * `checkBytesUnder_strict`, `checkBytesUnder_strict_of_nil`, `checkBytesUnder_has_model_of_nil`
   * Stage `iff`s: `preflight_ok_iff`, `uniqueKeys_ok_iff`, `authenticate_ok_iff`, `admitBinding_ok_iff`, `decodeRecords_ok_iff`, `decodeWithin_ok_iff`

2. [`IxSpec.IxCK.Kernel`](IxCK/Kernel.lean) — **Core declaration fold** (`Ix.Kernel.Cached.checkDecls`):
   * `model_exists`, `model_exists_cfg`, `checkDecls_consistent`
   * `no_proof_of_False_cached`, `no_False_theorem_accepted`
   * `checkDecls_model_defn_values`, `checkDecls_model_values`
   * `checkDecls_skels`, `checkDecls_installs`, `checkDecls_consts`
   * `checkDecls_refines_ref`, `AcceptsRef.unique`, `checkDecls_ok_iff_PB`
   * `model_exists_of_no_user_axioms`, `checkDecls_iff_userAxioms`

3. [`IxSpec.IxCK.Tier`](IxCK/Tier.lean) — **Typing tier** (`partial` / `unsafe` fence & typing):
   * `checkDecls_closed`, `checkTierC_typed`, `checkDecls_checkTierC`
   * `checkConstantsTiered_ok`, `checkBytesTiered_ok`, `checkBytesTiered_has_model`, `checkBytesTiered_typed`

4. [`IxSpec.IxCK.Resource`](IxCK/Resource.lean) — **Resource mode-checker soundness**:
   * `defaultOk`, `readsRespectErasure`, `checkSound`
-/
