import Ix.RoleBinding.ArtifactTheorems
import Ix.RoleBinding.ArtifactTieredTheorems
import Ix.RoleBinding.ArtifactOrderTheorems
import Ix.Ixon.Authenticated.Audit

/-! The Env-based entry imports the host's existing proved TagN inlining
rewrite. Its separate audit pins that exact rewrite; the old authenticated
entry audit and the inherited assumed substitutions are unchanged. -/
namespace Ix.RoleBinding.Artifact.Audit

def rulings : Ix.Kernel.Audit.RuntimeRulings :=
  { Ixon.Authenticated.Audit.rulings with
    csimpModules := Ixon.Authenticated.Audit.rulings.csimpModules.push `Ix.Ixon }

open Lean in
run_cmd do
  let env ← getEnv
  let entries := (Ix.Kernel.Audit.allCSimpEntries env).filter fun entry =>
    (Ix.Kernel.Audit.moduleOf env entry.thmName).any (fun name => (`Ix.Ixon).isPrefixOf name)
  unless entries.size == 1 && entries.all (fun entry =>
      entry.fromDeclName == ``Ixon.putTagN && entry.toDeclName == ``Ixon.putTagNI &&
        entry.thmName == ``Ixon.putTagN_eq_I) do
    throwError "artifact audit: the host csimp allowance is not exactly putTagN_eq_I"

/- The optional order selector and extracted materialization loop add six
compiled functions to each default closure; all changed symbols belong to
Artifact or its specializations. Explicit entries share these helpers and
replace only their entry/preparation wrappers. No runtime ruling changes. -/
-- Keeping the fallback's recursors off the input's blocks (`fallbackIndexed`, `indexedRecords`,
-- through `contextOf`) adds four compiled functions. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Declining an inductive read whose declarations repeat a name (`lowerInductive` over
-- `lowerInductiveDecls`) adds 11 compiled functions to each of the four closures, the entry's
-- (`IxCK/Kernel/Audit/Roots.lean`). Measured against a walk that stops at the guard; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- (`inputIndexed`) adds 32 compiled functions to each of the four closures, the reader's
-- (`IxCK/Kernel/Audit/Roots.lean`): the predicate and the derived equality of `Ixon.Constant`
-- that compares a record with the fallback's. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- The role-shape validation merge adds the entry's four compiled functions
-- (`IxCK/Kernel/Audit/Roots.lean`) to each closure, measured with the fallback-record
-- guard. Execution allowances are unchanged.
-- The expanded catalog adds 703 compiled functions (495 role and 208 key
-- helpers) and removes eight specializations from each artifact closure.
-- These entries use the supplied binding, so they gain no committed-fixture
-- helpers. All direct and reached implementation, extern, unsafe, csimp,
-- replacement and opaque entries were compared exactly and are unchanged.
-- The decisions' `of_decide_eq_*` dependencies (`Role.deps`) add 7 compiled functions
-- to each closure here (`IxCK/Kernel/Audit/Roots.lean`).
-- Specification version 5 (the compiler-trust roles) adds the entry's 49 to each
-- closure here, the conditional entries' included (`IxCK/Kernel/Audit/Roots.lean`).
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions to each closure
-- here, the entry's (`IxCK/Kernel/Audit/Roots.lean`).
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- The Ixon v5 binder-data section (its parser and the local canonical check that
-- `Admission.decodeRecords` runs on every record) adds 38 compiled functions to each closure
-- here, as for `Admission.checkBytes`. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records (`Constant.modesCanonical` and the mode readers) and the reader's canonical
-- natural-literal check (`ECx.natAt`) add 24 compiled functions to each closure and one inherited
-- extern, as for `Admission.checkBytes`.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions to each closure (`IxCK/Kernel/Audit/Roots.lean`). Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Normalized recursor analysis, the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`),
-- and `Ixon.Env.clearModels` add 48 compiled functions and one ruled csimp (28 to 29).
-- Factoring `Ixon.CheckOrder.postorder` out of `order` adds 1 compiled function; externs and rulings are unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` surfaces specialized kernel helpers, ruled overrides, and all 5 `Blake3.Rust` externs.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Strict admission (`Prepared.admitPins`: `admitPinnedRoles` over the committed default table,
-- decoded and checked; `admitLevels`), divide-and-conquer literal reading, and saturating Géran
-- bounds add 63 compiled functions and one inherited extern.
-- Tail-recursive `getTagN0ValuesFast` (`getTagN0Values_eq_fast` `@[csimp]`) adds 1 compiled function
-- and 1 ruled csimp (`42 -> 43`).
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 30 compiled functions, 1 inherited csimp (`9 -> 10`), and 6 ruled csimps (`43 -> 49`) to each closure.
-- DefAsserts extension byte adds 6 compiled functions to each closure; other counts unchanged.
-- Parallel artifact preparation (`prepareForWithEvidence`, `checkFromInput`), mode specialization,
-- fast `Address`/`Key` equality, stream-reader interning, and proved `CoreC`/`Installed` `@[csimp]`
-- fast paths update counts with zero unruled findings.
-- Cheap projections, official `defeqBody`, `CState.whnfCoreCheapC`, and `2^62` loop budgets
-- retire `defeqLoopI_eq_defeqLoopFast` (ruled csimp `55 -> 54`) and add 59 compiled functions
-- (`10306 -> 10365`); zero new externs, unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10365 -> 11448` compiled functions, inherited csimp `15 -> 16`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, `assumed`, and `computed_field` counts are unchanged.
/-- info: runtime closure of [Ix.RoleBinding.Artifact.check]: 11448 compiled functions; inherited externs 122, implemented_by 0, unsafe 43, csimp 16; ruled assumed 6, computed_field 31, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith #[``Ix.RoleBinding.Artifact.check] #[`Init, `Std] rulings

-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records (`Constant.modesCanonical` and the mode readers) and the reader's canonical
-- natural-literal check (`ECx.natAt`) add 24 compiled functions to each closure and one inherited
-- extern, as for `Admission.checkBytes`.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions to each closure (`IxCK/Kernel/Audit/Roots.lean`). Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Normalized recursor analysis, the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`),
-- and `Ixon.Env.clearModels` add 48 compiled functions and one ruled csimp (28 to 29).
-- Factoring `Ixon.CheckOrder.postorder` out of `order` adds 1 compiled function; externs and rulings are unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` surfaces specialized kernel helpers, ruled overrides, and all 5 `Blake3.Rust` externs.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Strict admission (`Prepared.admitPins`: `admitPinnedRoles` over the committed default table,
-- decoded and checked; `admitLevels`), divide-and-conquer literal reading, and saturating Géran
-- bounds add 63 compiled functions and one inherited extern.
-- Cheap projections, official `defeqBody`, `CState.whnfCoreCheapC`, and `2^62` loop budgets
-- retire `defeqLoopI_eq_defeqLoopFast` (ruled csimp `55 -> 54`) and add 68 compiled functions
-- (`10772 -> 10840`); zero new externs, unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10840 -> 11923` compiled functions, inherited csimp `15 -> 16`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, `assumed`, and `computed_field` counts are unchanged.
/-- info: runtime closure of [Ix.RoleBinding.Artifact.checkTiered]: 11923 compiled functions; inherited externs 122, implemented_by 0, unsafe 43, csimp 16; ruled assumed 6, computed_field 31, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith #[``Ix.RoleBinding.Artifact.checkTiered] #[`Init, `Std] rulings

-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records (`Constant.modesCanonical` and the mode readers) and the reader's canonical
-- natural-literal check (`ECx.natAt`) add 24 compiled functions to each closure and one inherited
-- extern, as for `Admission.checkBytes`.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions to each closure (`IxCK/Kernel/Audit/Roots.lean`). Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Normalized recursor analysis, the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`),
-- and `Ixon.Env.clearModels` add 48 compiled functions and one ruled csimp (28 to 29).
-- Factoring `Ixon.CheckOrder.postorder` out of `order` adds 1 compiled function; externs and rulings are unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` surfaces specialized kernel helpers, ruled overrides, and all 5 `Blake3.Rust` externs.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Strict admission (`Prepared.admitPins`: `admitPinnedRoles` over the committed default table,
-- decoded and checked; `admitLevels`), divide-and-conquer literal reading, and saturating Géran
-- bounds add 63 compiled functions and one inherited extern.
-- Cheap projections, official `defeqBody`, `CState.whnfCoreCheapC`, and `2^62` loop budgets
-- retire `defeqLoopI_eq_defeqLoopFast` (ruled csimp `55 -> 54`) and add 59 compiled functions
-- (`10305 -> 10364`); zero new externs, unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10364 -> 11447` compiled functions, inherited csimp `15 -> 16`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, `assumed`, and `computed_field` counts are unchanged.
/-- info: runtime closure of [Ix.RoleBinding.Artifact.checkAt]: 11447 compiled functions; inherited externs 122, implemented_by 0, unsafe 43, csimp 16; ruled assumed 6, computed_field 31, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith #[``Ix.RoleBinding.Artifact.checkAt] #[`Init, `Std] rulings

-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Modes in records (`Constant.modesCanonical` and the mode readers) and the reader's canonical
-- natural-literal check (`ECx.natAt`) add 24 compiled functions to each closure and one inherited
-- extern, as for `Admission.checkBytes`.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions to each closure (`IxCK/Kernel/Audit/Roots.lean`). Externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Normalized recursor analysis, the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`),
-- and `Ixon.Env.clearModels` add 48 compiled functions and one ruled csimp (28 to 29).
-- Factoring `Ixon.CheckOrder.postorder` out of `order` adds 1 compiled function; externs and rulings are unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` surfaces specialized kernel helpers, ruled overrides, and all 5 `Blake3.Rust` externs.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Strict admission (`Prepared.admitPins`: `admitPinnedRoles` over the committed default table,
-- decoded and checked; `admitLevels`), divide-and-conquer literal reading, and saturating Géran
-- bounds add 63 compiled functions and one inherited extern.
-- Cheap projections, official `defeqBody`, `CState.whnfCoreCheapC`, and `2^62` loop budgets
-- retire `defeqLoopI_eq_defeqLoopFast` (ruled csimp `55 -> 54`) and add 68 compiled functions
-- (`10769 -> 10837`); zero new externs, unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10837 -> 11920` compiled functions, inherited csimp `15 -> 16`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, `assumed`, and `computed_field` counts are unchanged.
/-- info: runtime closure of [Ix.RoleBinding.Artifact.checkTieredAt]: 11920 compiled functions; inherited externs 122, implemented_by 0, unsafe 43, csimp 16; ruled assumed 6, computed_field 31, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith #[``Ix.RoleBinding.Artifact.checkTieredAt] #[`Init, `Std] rulings

/- `ix check-lean --allow-user-axioms` runs the entries that admit user axioms
in place of `check` and `checkTiered`. When the kernel lists no user axiom,
their receipt is the certified one (`ReceiptConditional.toReceipt`,
`TierReceiptConditional.toTierReceipt`, T1) and a host statement is derived
from it, so their closure is frozen here with the same rulings. It has 61
more compiled functions than `checkTiered`'s (the fold under the axiom policy
and the list); the extern, implemented_by, unsafe and csimp counts and every
ruling are those of `check` and `checkTiered`. Their kernel entries (`Admission.checkBytesUnder`,
`checkBytesTieredUsingUnder`) are frozen apart in
`IxCK/Kernel/Audit/Roots.lean` (`userAxiomOperations`). -/
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions to each closure
-- here, the entry's (`IxCK/Kernel/Audit/Roots.lean`).
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions (`IxCK/Kernel/Audit/Roots.lean`). Externs, implemented_by, unsafe,
-- csimp and all ruling counts are unchanged.
-- Normalized recursor analysis, the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`),
-- and `Ixon.Env.clearModels` add 48 compiled functions and one ruled csimp (28 to 29).
-- Factoring `Ixon.CheckOrder.postorder` out of `order` adds 1 compiled function; externs and rulings are unchanged.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` surfaces specialized kernel helpers, ruled overrides, and all 5 `Blake3.Rust` externs.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Strict admission (`Prepared.admitPins`: `admitPinnedRoles` over the committed default table,
-- decoded and checked; `admitLevels`), divide-and-conquer literal reading, and saturating Géran
-- bounds add 62 compiled functions and one inherited extern.
-- Cheap projections, official `defeqBody`, `CState.whnfCoreCheapC`, and `2^62` loop budgets
-- retire `defeqLoopI_eq_defeqLoopFast` (ruled csimp `55 -> 54`) and add 55 compiled functions
-- (`10143 -> 10198`); zero new externs, unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10198 -> 11281` compiled functions, inherited csimp `13 -> 14`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, `assumed`, and `computed_field` counts are unchanged.
/-- info: runtime closure of [Ix.RoleBinding.Artifact.checkConditional,
 Ix.RoleBinding.Artifact.checkTieredConditional]: 11281 compiled functions; inherited externs 122, implemented_by 0, unsafe 43, csimp 14; ruled assumed 6, computed_field 31, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd do
  Ix.Kernel.Audit.checkRuntimeWith
    #[``Ix.RoleBinding.Artifact.checkConditional, ``Ix.RoleBinding.Artifact.checkTieredConditional]
    #[`Init, `Std] rulings

#guard_kernel_axioms Ixon.putTagN_eq_I [propext, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.Receipt.strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.Receipt.authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.TierReceipt.strongModel [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.TierReceipt.authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.TierReceipt.typed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.materializeOrder_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.prepareRecordsAt_order [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.Materialized.complete [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.prepareRecordsAt_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.prepareRecordsAt_complete [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.decodeRecordsPar_eq [propext, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.prepareRecordsForPar_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.prepareRecordsPar_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.prepareAt_obligations [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.prepareTieredAt_obligations [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.OrderedReceipt.complete [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.OrderedTierReceipt.complete [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.OrderedReceipt.target_unique [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.OrderedTierReceipt.target_unique [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.OrderedReceipt.authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.OrderedTierReceipt.authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.ReceiptConditional.toReceipt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.TierReceiptConditional.toTierReceipt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.ReceiptConditional.strongModel_of_nil [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.RoleBinding.Artifact.TierReceiptConditional.strongModel_of_nil [propext, Classical.choice, Quot.sound]

end Ix.RoleBinding.Artifact.Audit
