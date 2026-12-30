import IxCK.Kernel.Admission.Bytes.Theorems
import IxCK.Ixon.Verify.WorkAdmission
import IxCK.Kernel.Admission.Theorems
import IxCK.Kernel.Admission.TierTheorems
import IxCK.Kernel.Admission.UserAxioms
import IxCK.Ixon.Audit
import IxCK.Kernel.Audit.Policy

/-! The byte adapter has its own import and runtime boundary. The pure
codec's allowlist is not widened.

The certified entry `Ix.Kernel.Admission.checkBytes` runs the verified checker
`Ix.Kernel.Cached.checkDecls` behind the Ixon reader; its closure is frozen with the ruled
constructs it reaches (`Ix.Kernel.Audit.runtimeRulings`), and the externs it
adds beyond the codec, the reader and the fold are listed. -/

namespace Ix.Kernel.Admission.Audit

/-- The certified entry's byte admission. -/
def operations : Array Lean.Name :=
  #[``Ix.Kernel.Admission.preflight, ``Ix.Kernel.Admission.uniqueKeys, ``Ix.Kernel.Admission.authenticate,
    ``Ix.Kernel.Admission.decodeRecords, ``Ix.Kernel.Admission.checkBytes]

/-- Admission runs the kernel's checker behind the Ixon reader
(`Ix.Kernel.Admission`, with the kernel `Ix.Kernel`: the checker with the
reader beside it; `Lean` only below the kernel's ruled
elaboration-time imports), whose closure admits `Std`
(`Ix.Kernel.Audit.importAllowlist`). -/
def dataImports : Array Lean.Name :=
  Ixon.Audit.dataImports ++ #[`IxCK.Kernel, `Std, `IxCK.Kernel.Admission]

def proofImports : Array Lean.Name := dataImports ++ #[`Lean, `Std, `IxCK.Ixon.Verify,
  `IxCK.Kernel.Admission.Theorems]

end Ix.Kernel.Admission.Audit

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Admission] Ix.Kernel.Admission.Audit.dataImports Ix.Kernel.Audit.elaborationImports Ix.Kernel.Audit.importDenylist

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImports #[`IxCK.Kernel.Admission.Bytes.Theorems] Ix.Kernel.Admission.Audit.proofImports

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImports #[`IxCK.Ixon.Verify.WorkAdmission] Ix.Kernel.Admission.Audit.proofImports

#guard_msgs (drop info) in
run_cmd Ix.Kernel.Audit.checkImports #[`IxCK.Kernel.Admission.Theorems] Ix.Kernel.Admission.Audit.proofImports

#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Admission.Audit.dataImports `IxCK.Kernel.Admission.Bytes.Theorems Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Admission.Audit.dataImports `Lean Ix.Kernel.Audit.importDenylist
#guard Ix.Kernel.Audit.allowed Ix.Kernel.Admission.Audit.dataImports `Std.Data.TreeMap Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Admission.Audit.dataImports `Batteries Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.kernelImportAllowlist `IxCK.Kernel.Admission Ix.Kernel.Audit.kernelImportDenylist
#guard !Ix.Kernel.Audit.allowed Ixon.Audit.dataImports `IxCK.Kernel.Admission

/- Measured independently before freezing. The certified entry reaches the
codec, with Ixon v4's TagN integer code (`Ixon.getTagN`, `getTagNWide`,
`getTagN0Values`, `putTagN`, `tagNHeader`, `tagNEnd1..6`, and the twins that
compiled code calls, `getTagNFast`, `putTagNFast`, `getTagN0/2/4`,
`putTagN0/2/4`), the byte stage
(`preflight`, `uniqueKeys`, `authenticate`, `decodeRecords`; the content hash
is a parameter, so no hasher), the binding section's admission
(`admitBinding`: `RoleTable.ofBytes`, `RoleTable.check`), the Ixon reader, the
committed default table and prelude and the verified fold. Its ruled
constructs are the fold's computed-field overrides and proved csimp rewrites.
Retiring the
Nat-operation pin decoder (`builtinNatOpPins`) and its eight string-scanning
externs, and the pin table's derived-shape check (`Reader.derivedShape`) with
`String.Slice.Pattern.Internal.memcmpStr`, preceded typed keys, which moved the count
from 5653 by the entry's change (`IxCK/Kernel/Audit/Roots.lean`): `Key`'s three
computed-field overrides, its rendering for messages (`Key.toName`,
`Role.leanName`, `Derived.spell`) in, the closed terms that spelled role and
derived names out. `LetMeta` moved it from 5444 by the let contract's
equality, hash and `Repr` (`IxCK/Kernel/Audit/Roots.lean`). The arity-reduced walk change
(the source `f` of every arity-reduced `f._redArg` reached is visited, with no
extern, `unsafe`, `csimp` or `partial` constant among them) moved it from 5471.
The mode index moved it from 5563 by the entry's change
(`IxCK/Kernel/Audit/Roots.lean`), and its address keys from 5575 and 111
inherited externs, by the entry's change. The per-step memo reset, shared binder
metadata, fixed-width TagN fast paths, and task-parallel phase B moved it from 5549 and 113 inherited externs by the entry's
change (`IxCK/Kernel/Audit/Roots.lean`): the memo state reset (7
fewer), the shared binder metadata (5 more), the codec's TagN twins
(8 more: `getTagNFast`, `putTagNFast` and the copies at widths 0, 2 and 4,
the ruled csimps 21 to 23, the references they replace still reached, csimp
4 to 6) and phase B on tasks (12 more, with `Init`'s `Task.spawn` and
`Task.get` the two new inherited externs). Structured errors
moved it from 5567 and 115 inherited externs by the entry's change
(`IxCK/Kernel/Audit/Roots.lean`): the fold no longer prints terms (two string
externs fewer), and every fixed message of the fold is a one-part list (two
more closed objects per message site). The validation of the four install
anchors moved it from 5785 by the entry's change (`IxCK/Kernel/Audit/Roots.lean`,
11 more). Display annotations moved it from 5796 by the entry's change
(`IxCK/Kernel/Audit/Roots.lean`, 8 more, one more ruled csimp: shared binder metadata with names),
and its failure display from 5804 by the entry's change (30 more, one more
ruled csimp: `Msg.withTerms`). The reader's and its tables' conversion to Lean
`module`s moved it from 5834 by the entry's change (`IxCK/Kernel/Audit/Roots.lean`,
28 more: the module's own specialisations, `instBEqAddress.beq` and
`Std.Format.defWidth` called). Testing non-recursive fields after the auxiliary rewrite in the in-model generator moved
it from 5862 by the entry's change (`IxCK/Kernel/Audit/Roots.lean`, 4 of `genNested`'s
specialisations gone). Retiring the compiler-trust roles (`IxCK.Kernel.PinGen.Defs`) moved it from 5858 by the
entry's change (`IxCK/Kernel/Audit/Roots.lean`, 122 out: the compiler-trust roles
and their checks). The `.indDecl` shape guard moved it from 5736 by the entry's
change (`IxCK/Kernel/Audit/Roots.lean`, 44 in: the guard, its memoized walk and their specialisations; one more csimp, ruled). The mutual modeller's reading of Lean's
recursive fields moved it from 5780 by the entry's change (9 more). The rest-only
hoist and the decided units check moved it from 5789 by the entry's change
(`IxCK/Kernel/Audit/Roots.lean`, 117 in: `checkUnits` at the fold's end, its
units, their bases and shapes and the prelude-role test, and their specialisations). The
prelude's shape check moved it from 5906 by the entry's change
(`IxCK/Kernel/Audit/Roots.lean`, 12 in). The hoist guard moved it from 5918 by
the entry's change (4 in). The in-model generator's totality moved it from 5922 by the
entry's change (`IxCK/Kernel/Audit/Roots.lean`, 15 more; its nine ruled `partial`
definitions are total, and the ruling is gone). The prelude-copy check
(`State.keepsPrelude` in `readStream`) moved it from 5937 by the entry's
change (38 in: the check, the state's keys and the derived `DecidableEq`);
externs, `implemented_by`, `unsafe`, csimp and their rulings are unchanged. -/
-- The committed fallback recursor guard adds seven compiled
-- functions to each entry closure. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Keeping the fallback's recursors off the input's blocks (`fallbackIndexed`, `indexedRecords`,
-- through `contextOf`) adds four compiled functions. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Declining an inductive read whose declarations repeat a name (`lowerInductive` over
-- `lowerInductiveDecls`) adds 11, the entry's (`IxCK/Kernel/Audit/Roots.lean`). Measured
-- against a walk that stops at the guard; externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- (`inputIndexed`) adds 32, the entry's (`IxCK/Kernel/Audit/Roots.lean`). Measured before
-- refreezing; externs, implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Specification version 3 adds the admission entry's four functions
-- (`IxCK/Kernel/Audit/Roots.lean`), measured with the fallback-record guard.
-- Execution allowances are unchanged.
-- Expanding the table to 103 roles adds the same 811 compiled functions
-- and removes the same eight as the public entry audit: Roles 495, Key 208,
-- RoleData 108 additions. Exact execution-trust entries are unchanged.
-- Auditing `@[csimp]` replacements whose target was inlined into its caller
-- records `Ix.Kernel.Cached.withChain_eq_impl` (`@[inline] def withChainImpl`) in
-- `Ix.Kernel.Cached` (23 -> 24 for raw kernel entries, and 26 -> 27 here; see
-- `IxCK/Kernel/Audit/Roots.lean`).
-- The indexed inductive shape guard adds 14 compiled functions net and the
-- proved indShapeOk_eq_indShapeOkFast replacement (27 -> 28 ruled csimps).
-- This independent byte-entry census leaves every other field unchanged.
-- The decisions' `of_decide_eq_*` dependencies (`Role.deps`) add 7 compiled functions
-- to each closure here (`IxCK/Kernel/Audit/Roots.lean`).
-- Specification version 5 (the compiler-trust roles) adds the entry's 49
-- (`IxCK/Kernel/Audit/Roots.lean`).
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions, the entry's
-- (`IxCK/Kernel/Audit/Roots.lean`).
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- The canonical rule's level link and the declines of rules that would not fire add
-- 17 compiled functions (`IxCK/Kernel/Audit/Roots.lean`).
-- Modes in records (the section nodes' modes, let headers, definition assertions and
-- constructor field modes, `Constant.modesCanonical`) take the closure from 6984 compiled
-- functions and 113 inherited externs to 7003 and 114 (`IxCK/Kernel/Audit/Roots.lean`).
-- The reader's canonical natural-literal check (`ECx.natAt`) adds 5.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions (`IxCK/Kernel/Audit/Roots.lean`). Externs, implemented_by, unsafe,
-- csimp and all ruling counts are unchanged.
-- Normalized recursor analysis and the proved csimp replacement matching `IxCK/Kernel/Audit/Roots.lean`
-- move the byte-entry closure from 7067 compiled functions and 28 ruled csimps to 7114 and 29.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` (`._at_` specialization resolution + target enqueueing) additionally surfaces all inlined ruled `@[computed_field]` `_override`s (`21 -> 29`) and `withExclusiveUnsafe` (`implemented_by 1`), with zero unruled findings.
-- Inert compiler-trust handling (`§7.10`) and reflexive mimic fields (`h-nested-binder` / M8)
-- add 63 compiled functions net (`IxCK/Kernel/Audit/Roots.lean`).
-- Kernel hardening (depth scanner, memoised level/expr walks, `Level.hasParamData`,
-- `Level.isZero`, and raisable `Limits.levelBudget` / `Level.leqCoreB`) updates counts (refreshed in reconciliation).
-- Divide-and-conquer literal reading (`Reader.naturalOfList`) and saturating Géran bounds
-- add 4 compiled functions; the other counts are unchanged.
-- Tail-recursive `getTagN0ValuesFast` (`getTagN0Values_eq_fast` `@[csimp]`) adds 1 compiled function
-- and 1 ruled csimp (`42 -> 43`).
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 31 compiled functions, 1 inherited csimp (`8 -> 9`), and 6 ruled csimps (`43 -> 49`).
-- DefAsserts extension byte adds 6 compiled functions (8377 -> 8383); other counts unchanged.
-- Mode specialization, fast `Address`/`Key` equality, stream-reader interning, and proved
-- `CoreC`/`Installed` `@[csimp]` fast paths update counts with zero unruled findings.
-- Adding `IndCaps.{all, nparams, ctors}` for the uniform inductive installer adds 21 compiled
-- functions; inherited externs, unsafe, csimp, and all ruled counts are unchanged.
-- Uniform inductive installer host cutover updates the compiled-function count (`10189 -> 11258`),
-- inherited stdlib csimp (`14 -> 15`), and ruled csimp (`55 -> 54`); externs, `implemented_by`,
-- `unsafe`, and `computed_field` counts are unchanged.
-- Combining cheap projections / official `is_def_eq_core` staging with the uniform checked
-- inductive installer updates compiled-function counts (`11251 -> 11310`) and retires 1 ruled csimp
-- (`54 -> 53`); externs, `implemented_by`, `unsafe`, and `computed_field` counts are unchanged.
-- Mode specialization (`CheckerC`/`Reader`), RC-linear `checkBlockS_eq_fast`, `StateC`/`CoreC`
-- short-circuits, and `literalEdges_eq_fast` update counts with zero new externs or unruled findings.
/-- info: runtime closure of [Ix.Kernel.Admission.preflight,
 Ix.Kernel.Admission.uniqueKeys,
 Ix.Kernel.Admission.authenticate,
 Ix.Kernel.Admission.decodeRecords,
 Ix.Kernel.Admission.checkBytes]: 12751 compiled functions; inherited externs 128, implemented_by 0, unsafe 84, csimp 19; ruled computed_field 30, ctorIdx 41, implemented_by 1, csimp 76 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ix.Kernel.Admission.Audit.operations #[`Init, `Std] Ix.Kernel.Audit.runtimeRulings

#guard_kernel_axioms Ix.Kernel.Admission.consume_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.preflight_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.uniqueKeys_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.authenticate_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.RecordsRead.hashed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.RecordsRead.encode [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.RecordsRead.univNodes_le [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.RecordsRead.resourceUnits_le [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.RecordsRead.deterministic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.decodeRecords_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Admission.canonicalRecord_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Admission.decodeLoop_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Admission.decodeLoop_work_le [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Admission.parserStage_erases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Verify.Work.Admission.parserStage_work_le [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_has_model_values [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_no_False_theorem [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_resources [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_binding [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.admitBinding_ok_iff [propext, Classical.choice, Quot.sound]

/-- info: Ixon.Verify.Work.Admission.parserStage_erases : ∀ (limits : Ix.Kernel.Admission.Limits)
  (records : Ix.Kernel.Admission.Records) (blobs : Ix.Kernel.Ingress.Blobs),
  (Ixon.Verify.Work.Admission.parserStage limits records blobs).fst = do
    Ix.Kernel.Admission.preflight limits records blobs
    Ix.Kernel.Admission.decodeRecords limits records -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.Work.Admission.parserStage_erases

/-- info: Ixon.Verify.Work.Admission.parserStage_work_le : ∀ (limits : Ix.Kernel.Admission.Limits)
  (records : Ix.Kernel.Admission.Records) (blobs : Ix.Kernel.Ingress.Blobs),
  (Ixon.Verify.Work.Admission.parserStage limits records blobs).snd ≤
    16 * limits.maxTotalBytes + limits.maxRecords * (2 * limits.maxRecordUnivNodes + 3) -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Verify.Work.Admission.parserStage_work_le

/-- info: Ix.Kernel.Admission.preflight_ok_iff : ∀ (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
  (blobs : Ix.Kernel.Ingress.Blobs),
  Ix.Kernel.Admission.preflight limits records blobs = Except.ok () ↔
    Ix.Kernel.Admission.WithinBatch limits records blobs -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.preflight_ok_iff

/-- info: Ix.Kernel.Admission.uniqueKeys_ok_iff : ∀ (records : Ix.Kernel.Admission.Records)
  (blobs : Ix.Kernel.Ingress.Blobs),
  Ix.Kernel.Admission.uniqueKeys records blobs = Except.ok () ↔ Ix.Kernel.Admission.UniqueKeys records blobs -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.uniqueKeys_ok_iff

/-- info: Ix.Kernel.Admission.authenticate_ok_iff : ∀ (hash : ByteArray → Address) (records : Ix.Kernel.Admission.Records)
  (blobs : Ix.Kernel.Ingress.Blobs),
  Ix.Kernel.Admission.authenticate hash records blobs = Except.ok () ↔ Ix.Kernel.Admission.Authentic hash records blobs -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.authenticate_ok_iff

/-- info: Ix.Kernel.Admission.decodeRecords_ok_iff : ∀ (limits : Ix.Kernel.Admission.Limits)
  (records : Ix.Kernel.Admission.Records) (constants : Ix.Kernel.Ingress.Constants),
  Ix.Kernel.Admission.decodeRecords limits records = Except.ok constants ↔
    Ix.Kernel.Admission.RecordsRead limits records constants -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.decodeRecords_ok_iff

/-! ### The certified entry's public theorems -/

/-- info: Ix.Kernel.Admission.checkBytes_has_model : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_has_model

/-- info: Ix.Kernel.Admission.checkBytes_has_model_values : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V]
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∃ M,
      ∀ (cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon) (value : Ix.Kernel.Expr Ix.Kernel.Mode.anon)
        (hint' : Ix.Kernel.ReducibilityHint),
        Ix.Kernel.ConstantInfo.defnInfo cv value hint' ∈ env.consts →
          ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
            Ix.Kernel.Denotes M.cval env φ ρ value (M.cval cv.name φ) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_has_model_values

/-- info: Ix.Kernel.Admission.checkBytes_no_proof_of_False : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∀ (ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon),
      ci ∈ env.consts → ci.toConstantVal.type = Ix.Kernel.Expr.const (Ix.Kernel.roleKey Ix.Kernel.Role.false) [] → False -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_no_proof_of_False

/-- info: Ix.Kernel.Admission.checkBytes_no_False_theorem : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∀ {t : Ix.Kernel.RoleTable} {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon},
      Ix.Kernel.Admission.admitBinding hash binding = Except.ok t →
        Ix.Kernel.Reader.preludeFor t = Except.ok pre →
          ∀ {constants : List (Address × Ixon.Constant)},
            Ix.Kernel.Admission.RecordsRead limits records constants →
              ∀ {owner : Address} {c : Ixon.Constant} {d : Ixon.Definition},
                (owner, c) ∈ constants →
                  c.info = Ixon.ConstantInfo.defn d →
                    d.kind = Ix.DefKind.thm →
                      (Ix.Kernel.Reader.definitionReader
                                (Ix.Kernel.Admission.streamContext hash t pre constants blobs hint) owner c d).read
                            d.typ =
                          Except.ok (Ix.Kernel.Expr.const (Ix.Kernel.roleKey Ix.Kernel.Role.false) []) →
                        False -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_no_False_theorem

/-- info: @Ix.Kernel.Admission.checkBytes_reading : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∃ t pre,
      Ix.Kernel.Admission.admitBinding hash binding = Except.ok t ∧
        Ix.Kernel.Reader.preludeFor t = Except.ok pre ∧
          Ix.Kernel.Admission.WithinBatch limits records blobs ∧
            Ix.Kernel.Admission.UniqueKeys records blobs ∧
              Ix.Kernel.Admission.Authentic hash records blobs ∧
                ∃ constants,
                  Ix.Kernel.Admission.BindingAdmitted hash binding t ∧
                    Ix.Kernel.Admission.RecordsRead limits records constants ∧
                      Ix.Kernel.Admission.Hashed hash constants ∧
                        Ix.Kernel.Admission.Installed hash t pre constants blobs hint env -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_reading

/-- info: @Ix.Kernel.Admission.checkBytes_authentic : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.Authentic hash records blobs ∧ hash binding.bytes = binding.address -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_authentic

/-- info: @Ix.Kernel.Admission.checkBytes_resources : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∃ constants,
      Ix.Kernel.Admission.RecordsRead limits records constants ∧
        Ix.Kernel.Admission.resourceUnits constants ≤
          2 * limits.maxTotalBytes + limits.maxRecords * limits.maxRecordUnivNodes -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_resources

/-! ### Tiered and user-axiom statement pins -/

/-- info: Ix.Kernel.Admission.checkBytesTiered_has_model : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V]
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon}
  {ts : List (Ix.Kernel.Tier.TierConst Ix.Kernel.Mode.anon)},
  Ix.Kernel.Admission.checkBytesTiered hash binding limits records blobs hint = Except.ok (env, ts) →
    Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesTiered_has_model

/-- info: Ix.Kernel.Admission.checkBytesTiered_typed : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V]
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon}
  {ts : List (Ix.Kernel.Tier.TierConst Ix.Kernel.Mode.anon)},
  Ix.Kernel.Admission.checkBytesTiered hash binding limits records blobs hint = Except.ok (env, ts) →
    Ix.Kernel.EnvWF env ∧
      (∀ (c : Ix.Kernel.Tier.TierConst Ix.Kernel.Mode.anon), c ∈ ts → env.find? c.cv.name = none) ∧
        ∃ tds, ∀ (c : Ix.Kernel.Tier.TierConst Ix.Kernel.Mode.anon), c ∈ ts → Ix.Kernel.Tier.TypedIn env tds ts c -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesTiered_typed

/-- info: @Ix.Kernel.Admission.checkBytesUnder_strict_of_nil : ∀ {policy : Ix.Kernel.Cached.AxiomPolicy}
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesUnder policy hash binding pre limits records blobs hint = Except.ok (env, []) →
    Ix.Kernel.Admission.checkBytesWith hash binding pre limits records blobs hint = Except.ok env -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesUnder_strict_of_nil

section UserAxiomSoundPin
universe u
example {md : Ix.Kernel.Mode} {V : Type u} [Ix.Kernel.SetTheory V]
    {μ : Ix.Kernel.CheckMode} {ev : Ix.Kernel.Evidences md}
    (hμ : μ.verifiedChecks = true)
    {ds : Array (Ix.Kernel.Declaration md)} {env' : Ix.Kernel.Env md}
    (h : Ix.Kernel.Cached.checkDeclsWithUserAxioms μ ev ds = .ok env')
    (hnone : Ix.Kernel.userAxiomsOfDecls ds.toList = []) :
    Nonempty (Ix.Kernel.Model.EnvModelM V μ env') :=
  Ix.Kernel.Cached.checkDeclsWithUserAxioms_sound (V := V) hμ h hnone
end UserAxiomSoundPin

/- The certified entry adds two Init externs beyond the codec, the reader
and the fold: `ByteArray.mk` and `Array.pop`, used to load the committed
default table and prelude (`Ix.Kernel.Reader.defaultTable`, `preludeFor`).
Step 4 removed nine: the eight string-scanning primitives of the retired
Nat-operation pin decoder (`builtinNatOpPins`) and
`String.Slice.Pattern.Internal.memcmpStr`, the retired pin table's
derived-shape check (`Reader.derivedShape`, through `String.startsWith`). No
further unsafe primitive. Step 6's structured errors took the fold's spelling
of keys and numbers out (`IxCK/Kernel/Audit/Roots.lean`), so seven `Init`
externs the fold used to share with the entry now show here: the string
primitives `String.Internal.next`, `extract`, `posOf`, `offsetOfPos`,
`length` and `pushn`, and `UInt32.decEq`, with which the entry parses the
committed default table and prelude (`addressOfHex`, `bytesOfHex`,
`natOfHex`) and spells the loader's messages. The entry reaches no new
extern: its inherited externs went from 115 to 113. -/
/-- info: Additional certified-entry externs: [Array.pop,
 ByteArray.uget,
 UInt8.sub,
 String.Internal.next,
 String.Internal.extract,
 String.Internal.posOf,
 String.Internal.offsetOfPos,
 String.Internal.pushn,
 String.compare,
 ByteArray.compare,
 String.decidableLT,
 ByteArray.decidableLT]
---
info: Additional certified-entry unsafe: [] -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let env ← Lean.getEnv
  let before := Ix.Kernel.Audit.runtimeClosure env
    (Ixon.Audit.operations ++ Ix.Kernel.Audit.kernelOperations ++ Ix.Kernel.Audit.readerOperations)
  let after := Ix.Kernel.Audit.runtimeClosure env Ix.Kernel.Admission.Audit.operations
  Lean.logInfo m!"Additional certified-entry externs: {after.externs.filter (!before.externs.contains ·)}"
  Lean.logInfo m!"Additional certified-entry unsafe: {after.unsafes.filter fun n => !before.unsafes.contains n && !Ix.Kernel.Audit.isCompilerCtorIdxImpl env n}"

/-! ### The strict admission

`checkBytesStrict` is `checkBytes` behind the strict admission's refusals
(`admitStrict`: the universe-parameter bound and the pinned roles). Its
theorems reduce to `checkBytes`'s, and its runtime closure is fenced here. -/

#guard_kernel_axioms Ix.Kernel.Admission.checkBytesStrict [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesStrict_checkBytes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesStrict_strict [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesStrict_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesStrict_trustAnchors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.admitPinnedRoles_committed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.admitPinnedRoles_trustAnchors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.admitStrict_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.admitLevels_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.RoleTable.unpinnedIn?_eq_none_iff [propext, Quot.sound]
#guard_kernel_axioms Ix.Kernel.RoleTable.unpinned?_eq_none_iff [propext, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.naturalOfList_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Reader.natural_eq_foldr [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Cached.checkDecls_consts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.Installed.consts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesWith_consts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytes_consts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.Admission.checkBytesStrict_consts [propext, Classical.choice, Quot.sound]

/-- info: @Ix.Kernel.Admission.checkBytesStrict_checkBytes : ∀ {pins : Ix.Kernel.Admission.RolePins}
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesStrict_checkBytes

/-- info: @Ix.Kernel.Admission.checkBytesStrict_strict : ∀ {pins : Ix.Kernel.Admission.RolePins}
  {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env →
    ∃ t constants,
      Ix.Kernel.Admission.BindingAdmitted hash binding t ∧
        Ix.Kernel.Admission.RecordsRead limits records constants ∧
          (∀ (e : Address × Ixon.Constant), e ∈ constants →
            Ix.Kernel.Admission.levelCount e.snd.info ≤ Ix.Kernel.Admission.maxRecordLevelParams) ∧
            (pins = Ix.Kernel.Admission.RolePins.committed →
              ∃ d, Ix.Kernel.Reader.defaultTable = Except.ok d ∧ t.PinnedTo d) -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesStrict_strict

/-- info: Ix.Kernel.Role.pinnedToReference : List Ix.Kernel.Role -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Role.pinnedToReference

/-- info: [Ix.Kernel.Role.string, Ix.Kernel.Role.stringOfList, Ix.Kernel.Role.list, Ix.Kernel.Role.listNil,
 Ix.Kernel.Role.listCons, Ix.Kernel.Role.char, Ix.Kernel.Role.charOfNat, Ix.Kernel.Role.true,
 Ix.Kernel.Role.trueIntro] -/
#guard_msgs (whitespace := lax) in
#eval Ix.Kernel.Role.pinnedToReference

/-- info: [Ix.Kernel.Role.string, Ix.Kernel.Role.stringOfList, Ix.Kernel.Role.list, Ix.Kernel.Role.listNil,
 Ix.Kernel.Role.listCons, Ix.Kernel.Role.char, Ix.Kernel.Role.charOfNat] -/
#guard_msgs (whitespace := lax) in
#eval Ix.Kernel.Role.literalSupportPinned

/-- info: [Ix.Kernel.Role.true, Ix.Kernel.Role.trueIntro] -/
#guard_msgs (whitespace := lax) in
#eval Ix.Kernel.Role.trustAnchorsPinned

/-- info: @Ix.Kernel.Admission.checkBytesStrict_trustAnchors : ∀ {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesStrict Ix.Kernel.Admission.RolePins.trustAnchors hash binding limits records blobs
        hint =
      Except.ok env →
    ∃ t constants,
      Ix.Kernel.Admission.BindingAdmitted hash binding t ∧
        Ix.Kernel.Admission.RecordsRead limits records constants ∧
          (∀ (e : Address × Ixon.Constant),
              e ∈ constants → Ix.Kernel.Admission.levelCount e.snd.info ≤ Ix.Kernel.Admission.maxRecordLevelParams) ∧
            ∃ d,
              Ix.Kernel.Reader.defaultTable = Except.ok d ∧
                Ix.Kernel.RoleTable.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned t d -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesStrict_trustAnchors

/-! ### Per-record type fidelity -/

/-- info: @Ix.Kernel.Cached.checkDecls_consts : ∀ {md : Ix.Kernel.Mode} {ev : Ix.Kernel.Evidences md} (V : Type u_1)
  [Ix.Kernel.SetTheory V] {ds : Array (Ix.Kernel.Declaration md)} {env : Ix.Kernel.Env md},
  Ix.Kernel.Cached.checkDecls Ix.Kernel.CheckMode.verified ev ds = Except.ok env →
    ∀ {pd : Ix.Kernel.Declaration md},
      pd ∈ ds →
        ∀ {cv : Ix.Kernel.ConstantVal md},
          Ix.Kernel.Cached.Declaration.Declares pd cv →
            ∃ c,
              env.find? cv.name = some c ∧
                c.toConstantVal.levelParams = cv.levelParams ∧ Ix.Kernel.AnnotOf cv.type c.toConstantVal.type -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Cached.checkDecls_consts

/-- info: Ix.Kernel.Admission.checkBytes_consts : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytes hash binding limits records blobs hint = Except.ok env →
    ∀ {t : Ix.Kernel.RoleTable} {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon},
      Ix.Kernel.Admission.admitBinding hash binding = Except.ok t →
        Ix.Kernel.Reader.preludeFor t = Except.ok pre →
          ∀ {constants : List (Address × Ixon.Constant)},
            Ix.Kernel.Admission.RecordsRead limits records constants →
              ∀ {owner : Address} {c : Ixon.Constant},
                (owner, c) ∈ constants →
                  Ix.Kernel.Reader.isSingleton c.info = true →
                    ∃ st decl,
                      Ix.Kernel.Reader.SingletonRead (Ix.Kernel.Admission.streamContext hash t pre constants blobs hint)
                          st owner c decl ∧
                        ∀ (cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon),
                          Ix.Kernel.Cached.Declaration.Declares decl cv →
                            ∃ ci,
                              env.find? cv.name = some ci ∧
                                ci.toConstantVal.levelParams = cv.levelParams ∧
                                  Ix.Kernel.AnnotOf cv.type ci.toConstantVal.type -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytes_consts

/-- info: Ix.Kernel.Admission.checkBytesStrict_consts : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V]
  {pins : Ix.Kernel.Admission.RolePins} {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint = Except.ok env →
    ∀ {t : Ix.Kernel.RoleTable} {pre : Ix.Kernel.Reader.Prelude Ix.Kernel.Mode.anon},
      Ix.Kernel.Admission.admitBinding hash binding = Except.ok t →
        Ix.Kernel.Reader.preludeFor t = Except.ok pre →
          ∀ {constants : List (Address × Ixon.Constant)},
            Ix.Kernel.Admission.RecordsRead limits records constants →
              ∀ {owner : Address} {c : Ixon.Constant},
                (owner, c) ∈ constants →
                  Ix.Kernel.Reader.isSingleton c.info = true →
                    ∃ st decl,
                      Ix.Kernel.Reader.SingletonRead (Ix.Kernel.Admission.streamContext hash t pre constants blobs hint)
                          st owner c decl ∧
                        ∀ (cv : Ix.Kernel.ConstantVal Ix.Kernel.Mode.anon),
                          Ix.Kernel.Cached.Declaration.Declares decl cv →
                            ∃ ci,
                              env.find? cv.name = some ci ∧
                                ci.toConstantVal.levelParams = cv.levelParams ∧
                                  Ix.Kernel.AnnotOf cv.type ci.toConstantVal.type -/
#guard_msgs (whitespace := lax) in
#check @Ix.Kernel.Admission.checkBytesStrict_consts

/-- info: 1024 -/
#guard_msgs in
#eval Ix.Kernel.Admission.maxRecordLevelParams

-- The strict entry reaches no extern, unsafe or ruled replacement beyond `checkBytes`'s.
/-- info: runtime closure of [Ix.Kernel.Admission.checkBytesStrict]: 12792 compiled functions; inherited externs 128, implemented_by 0, unsafe 84, csimp 19; ruled computed_field 30, ctorIdx 41, implemented_by 1, csimp 76 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith #[``Ix.Kernel.Admission.checkBytesStrict] #[`Init, `Std] Ix.Kernel.Audit.runtimeRulings
