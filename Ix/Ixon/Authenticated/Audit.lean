import Ix.Ixon.Authenticated.Theorems
import Ix.Ixon.Projection.Audit

/-! # The authenticated entries' boundary

The instantiation at pure 64-byte `B2M16` (`Address.admissionHash = Address.b2m16Pure`)
adds zero `@[implemented_by]` substitutions and zero foreign primitives to the
generic entries' compiled closures: `Ix.Kernel.Audit.assumedSubstitutions` is
empty, and the runtime audit succeeds under the kernel's plain `runtimeRulings`
with no assumed substitutions at all. The instantiated entries are the generic
ones applied to the admission hash (their definitions are frozen below). The
generic entries keep their hash-free import fence (`Ixon.Projection.Audit`). -/

namespace Ixon.Authenticated.Audit

/-- The authenticated entries, and the admission hash itself (pure `B2M16`,
zero `@[implemented_by]` substitutions). -/
def operations : Array Lean.Name :=
  #[``Ixon.Authenticated.checkBytes, ``Ixon.Authenticated.checkBytesProjection,
    ``Address.admissionHash]

/-- The kernel's rulings plus the proved `@[csimp]` for pure `B2M16`
(`Address.b2m16Pure_eq_fast` in `Ix.Address.Pure`); `assumedSubstitutions`
remains empty. -/
def rulings : Ix.Kernel.Audit.RuntimeRulings :=
  { Ix.Kernel.Audit.runtimeRulings with
    assumed := Ix.Kernel.Audit.assumedSubstitutions
    csimpModules := Ix.Kernel.Audit.runtimeRulings.csimpModules.push `Ix.Address.Pure }

/-- The generic entries the instantiation applies. -/
def generic : Array Lean.Name :=
  Ix.Kernel.Admission.Audit.operations ++ Ixon.Projection.Audit.operations

end Ixon.Authenticated.Audit

-- Typed keys moved the count from 5839 by the generic entries' change
-- (`IxCK/Kernel/Audit/Roots.lean`); `LetMeta` from 5630, by the let
-- contract's equality, hash and `Repr`; the arity-reduced walk change from 5657, by the
-- sources of the arity-reduced `f._redArg` the walk reaches (no extern, `unsafe`,
-- `csimp` or `partial` constant among them); the mode index from 5752, by
-- the generic entries' change; its address keys from 5764 and 115 inherited
-- externs, by the generic entries' change; the per-step memo reset, shared
-- binder metadata, fixed-width TagN fast paths, and task-parallel phase B
-- from 5727 and 117 inherited externs, by the generic
-- entries' change (`IxCK/Kernel/Audit/Roots.lean`); structured errors
-- from 5745 and 119 inherited externs, by the generic entries' change; the
-- validation of the four install anchors from 5963, by the generic entries' change;
-- display annotations from 5974, by the generic entries' change (8
-- more, one more ruled csimp), and its failure display from 5982 (30 more, one
-- more ruled csimp); the reader's conversion to Lean `module`s from 6012, by the
-- generic entries' change (29 more, the block-order entry's); the block
-- order's `let` key (a `let`'s nondependency bit,
-- `Ixon.BlockOrder.compareExpr_letE`) from 6041, by `compareExpr`'s own
-- compiler-generated lambdas (`Ix/Ixon/BlockOrder/Audit.lean`); testing non-recursive fields after the auxiliary rewrite in
-- the in-model generator from 6043, by the generic entries' change (4 of
-- `genNested`'s specialisations gone, `IxCK/Kernel/Audit/Roots.lean`); retiring the compiler-trust roles (`IxCK.Kernel.PinGen.Defs`) from 6039, by the generic entries' change (122 out:
-- the compiler-trust roles and their checks, `IxCK/Kernel/Audit/Roots.lean`); the
-- `.indDecl` shape guard from 5917, by the generic entries' change (44 in: the guard,
-- its memoized walk and their specialisations; one more csimp, ruled,
-- `IxCK/Kernel/Audit/Roots.lean`); the mutual modeller's reading of Lean's recursive
-- fields from 5961, likewise (9 more); the rest-only hoist and the decided units
-- check from 5970, by the generic entries' change (117 in,
-- `IxCK/Kernel/Audit/Roots.lean`); the prelude's
-- shape check from 6087, likewise (12 in); the hoist guard
-- from 6099, likewise (4 in); the in-model generator's totality
-- from 6103, likewise (15 more; its nine ruled `partial` definitions are total,
-- and the ruling is gone); the prelude-copy check (`State.keepsPrelude` in
-- `readStream`) from 6118, likewise (38 in: the check, the state's keys and the derived
-- `DecidableEq` it compares with; externs, `unsafe` and csimp unchanged).
-- The committed fallback recursor guard adds seven compiled
-- functions to each entry closure. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Module visibility compiles one additional specialization,
-- Option.instBEq.beq._at_.Ixon.BlockOrder.checkMotives.spec_0,
-- instead of reusing Reader.buildIndex's Option Nat equality helper.
-- Its IR is identical after symbol renaming. Measured +1 against the
-- archived pre-header modules; extern/unsafe/opaque/substitution and
-- csimp sets and every ruling count are unchanged.
-- Keeping the fallback's recursors off the input's blocks (`fallbackIndexed`, `indexedRecords`,
-- through `contextOf`) adds four compiled functions. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Declining an inductive read whose declarations repeat a name (`lowerInductive` over
-- `lowerInductiveDecls`) adds 11 compiled functions, the entry's
-- (`IxCK/Kernel/Audit/Roots.lean`). Measured against a walk that stops at the guard; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Removing the block-order entry (`checkBytesBlockOrder`: every block is stored in its
-- source's order, so the structural order check is gone) removes 141 compiled functions
-- (6179 to 6038) and the one extern only it reached, `String.compare` (117 to 116);
-- implemented_by, unsafe, csimp and all ruling counts are unchanged. Measured before
-- refreezing.
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- (`inputIndexed`) adds 32 compiled functions, the reader's (`IxCK/Kernel/Audit/Roots.lean`):
-- the predicate and the derived equality of `Ixon.Constant` that compares a record with the
-- fallback's. Measured before refreezing; externs, implemented_by, unsafe, csimp and all
-- ruling counts are unchanged.
-- The role-shape validation merge adds the entry's four compiled functions
-- (`IxCK/Kernel/Audit/Roots.lean`), measured with the fallback-record guard.
-- Execution allowances are unchanged.
-- The expanded role and evidence catalog adds 811 compiled functions and removes
-- eight specializations in both authenticated closures: 495 role helpers, 208
-- key helpers and 108 fixture helpers are added. Every extern, unsafe, direct
-- and reached implementation, csimp, replacement and opaque entry is unchanged.
-- Auditing `@[csimp]` replacements whose target was inlined into its caller
-- records `Ix.Kernel.Cached.withChain_eq_impl` (`@[inline] def withChainImpl`) in
-- `Ix.Kernel.Cached` (26 -> 27; see `IxCK/Kernel/Audit/Roots.lean`).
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
-- The Ixon v5 binder-data section (its parser and the local canonical check that
-- `Admission.decodeRecords` runs on every record) adds 38 compiled functions, as for
-- `Admission.checkBytes` (`IxCK/Kernel/Admission/Audit.lean`). Externs, implemented_by,
-- unsafe, csimp and all ruling counts are unchanged.
-- Modes in records (the section nodes' modes, let headers, definition assertions and
-- constructor field modes, `Constant.modesCanonical`) and the reader's canonical
-- natural-literal check (`ECx.natAt`) take the closure from 7025 compiled functions and 116
-- inherited externs to 7049 and 117, as for `Admission.checkBytes`.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions (`IxCK/Kernel/Audit/Roots.lean`). Externs, implemented_by, unsafe,
-- csimp and all ruling counts are unchanged.
-- Normalized recursor analysis and the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`)
-- move the closure from 7108 compiled functions and 28 ruled csimps to 7155 and 29.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` (`reducedAritySource?` stripping `._at_.<caller>`, `scanLogical`
-- following `implemented_by`/`csimp` targets and checking `@[extern]`/`opaque`/`isUnsafe`)
-- surfaces specialized kernel helpers, ruled `withExclusive`/`computed_field` overrides, and
-- all 5 `@[extern]` methods on `Blake3.Rust.instHasherOpsHasher`.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Divide-and-conquer literal reading (`Reader.naturalOfList`) and saturating Géran bounds add 4 compiled functions.
-- Tail-recursive `getTagN0ValuesFast` (`getTagN0Values_eq_fast` `@[csimp]`) adds 1 compiled function
-- and 1 ruled csimp (`42 -> 43`).
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 31 compiled functions, 1 inherited csimp (`8 -> 9`), and 6 ruled csimps (`43 -> 49`).
-- DefAsserts extension byte adds 6 compiled functions (8420 -> 8426); other counts unchanged.
-- Mode specialization, fast `Address`/`Key` equality, stream-reader interning, and proved
-- `CoreC`/`Installed` `@[csimp]` fast paths update counts with zero unruled findings.
-- Cheap projections, official `defeqBody`, `CState.whnfCoreCheapC`, and `2^62` loop budgets
-- retire `defeqLoopI_eq_defeqLoopFast` (ruled csimp `55 -> 54`) and add 59 compiled functions
-- (`10211 -> 10270`); zero new externs, unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10270 -> 11353` compiled functions, inherited csimp `14 -> 15`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, `assumed`, and `computed_field` counts are unchanged.
-- Cutover to pure 64-byte `B2M16` (`Address.admissionHash = Address.b2m16Pure`), Lean 4.37.1
-- (`ctorIdx` rulings), and single-pass / RC-linear kernel updates (`e6e8efd271`) eliminate all
-- `Blake3.Rust` FFI and `@[implemented_by]` substitutions (`inherited implemented_by 1 -> 0`,
-- `ruled assumed 6 -> 0`) and update counts to `12743` compiled functions with zero unruled findings.
/-- info: runtime closure of [Ixon.Authenticated.checkBytes,
 Ixon.Authenticated.checkBytesProjection,
 Address.admissionHash]: 12861 compiled functions; inherited externs 134, implemented_by 0, unsafe 85, csimp 20; ruled computed_field 30, ctorIdx 42, implemented_by 1, csimp 78 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ixon.Authenticated.Audit.operations #[`Init, `Std] Ixon.Authenticated.Audit.rulings

-- Under plain `IxCK` `runtimeRulings` (without `Ix.Address.Pure`), the sole
-- additional project-level execution replacement is the proved `@[csimp]`
-- `Address.b2m16Pure_eq_fast` (`Address.b2m16Pure`), with zero assumed
-- substitutions and zero foreign primitives.
/-- error: project-level execution replacements reached from [Ixon.Authenticated.checkBytes,
 Ixon.Authenticated.checkBytesProjection,
 Address.admissionHash]:
[Address.b2m16Pure] -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ixon.Authenticated.Audit.operations #[`Init, `Std] Ix.Kernel.Audit.runtimeRulings

/-- info: Additional authenticated-entry externs: []
---
info: Additional authenticated-entry implemented_by: []
---
info: Additional authenticated-entry unsafe: [] -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let env ← Lean.getEnv
  let before := Ix.Kernel.Audit.runtimeClosure env Ixon.Authenticated.Audit.generic
  let after := Ix.Kernel.Audit.runtimeClosure env Ixon.Authenticated.Audit.operations
  Lean.logInfo m!"Additional authenticated-entry externs: {after.externs.filter (!before.externs.contains ·)}"
  Lean.logInfo m!"Additional authenticated-entry implemented_by: {after.implementedBy}"
  Lean.logInfo m!"Additional authenticated-entry unsafe: {after.unsafes.filter (!before.unsafes.contains ·)}"

/-! ## The instantiation -/

/-- info: def Address.admissionHash : ByteArray → Address :=
fun x => Address.b2m16Pure x -/
#guard_msgs (whitespace := lax) in
#print Address.admissionHash

/-- info: def Ixon.Authenticated.checkBytes : Ix.Kernel.Admission.Binding →
  Ix.Kernel.Admission.Limits →
    Ix.Kernel.Admission.Records →
      Ix.Kernel.Ingress.Blobs →
        (optParam (Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) fun x => none) →
          Except Ix.Kernel.Admission.Error (Ix.Kernel.Env Ix.Kernel.Mode.anon) :=
fun binding limits records blobs hint =>
  Ix.Kernel.Admission.checkBytes Address.admissionHash binding limits records blobs hint -/
#guard_msgs (whitespace := lax) in
#print Ixon.Authenticated.checkBytes

/-- info: def Ixon.Authenticated.checkBytesProjection : Ix.Kernel.Admission.Binding →
  Nat →
    Ix.Kernel.Admission.Limits →
      Ix.Kernel.Admission.Records →
        Ix.Kernel.Ingress.Blobs →
          (optParam (Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint) fun x => none) →
            Except Ixon.Projection.CheckError (Ix.Kernel.Env Ix.Kernel.Mode.anon) :=
fun binding maxProjections limits records blobs hint =>
  Ixon.Projection.checkBytes Address.admissionHash binding maxProjections limits records blobs hint -/
#guard_msgs (whitespace := lax) in
#print Ixon.Authenticated.checkBytesProjection

#guard_kernel_axioms Address.admissionHash_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.admissionHash_width [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytes_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesProjection_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesProjection [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytes_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytes_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytes_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytes_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesProjection_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesProjection_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesProjection_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesProjection_no_proof_of_False [propext, Classical.choice, Quot.sound]

/-! ## The statements at BLAKE3 -/

/-- info: @Ixon.Authenticated.checkBytes_authentic : ∀ {binding : Ix.Kernel.Admission.Binding}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Authenticated.checkBytes binding limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.Authentic Address.blake3Pure records blobs ∧ Address.blake3Pure binding.bytes = binding.address -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Authenticated.checkBytes_authentic

/-- info: Ixon.Authenticated.checkBytes_has_model : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V]
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Authenticated.checkBytes binding limits records blobs hint = Except.ok env → Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Authenticated.checkBytes_has_model

/-- info: Ixon.Authenticated.checkBytes_no_proof_of_False : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V]
  {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Authenticated.checkBytes binding limits records blobs hint = Except.ok env →
    ∀ (ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon),
      ci ∈ env.consts → ci.toConstantVal.type = Ix.Kernel.Expr.const (Ix.Kernel.roleKey Ix.Kernel.Role.false) [] → False -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Authenticated.checkBytes_no_proof_of_False

/-- info: @Ixon.Authenticated.checkBytesProjection_authentic : ∀ {binding : Ix.Kernel.Admission.Binding} {maxProjections : Nat}
  {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Authenticated.checkBytesProjection binding maxProjections limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.Authentic Address.blake3Pure records blobs ∧
      ∃ output,
        Ix.Kernel.Admission.Hashed Address.blake3Pure output ∧
          Ix.Kernel.Admission.checkConstantsAt Address.blake3Pure binding output blobs hint limits.fold = Except.ok env -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Authenticated.checkBytesProjection_authentic

/-! ## The tiered entry at BLAKE3 (the typing tier)

The tiered entry's closure is frozen apart, so the entries' above is
unchanged: the generic tiered entries' (`Ix.Kernel.Audit.tierOperations`)
and the same one assumed substitution: 5878 and 10 more, the Rust BLAKE3
backend's three externs among them (ruled assumed 4). Display
annotations moved it from 5888 by the generic tiered entries' change (8 more,
one more ruled csimp), and its failure display from 5896, likewise (33 more,
one more ruled csimp). The reader's conversion to Lean `module`s moved it from 5929,
likewise (28 more), and the tier fold's unsafe stage from 5957, likewise (10
more: the fold's split by kind and the staging; `IxCK/Kernel/Audit/Roots.lean`), and the
tiered Ixon entry's routing of unsafe records from 5967, likewise (12 more: the
partition's safety and the tier reader's unsafe opaque and axiom branches), and testing non-recursive fields after the auxiliary rewrite in the in-model generator from 5979, likewise (4 of `genNested`'s
specialisations gone), and retiring the compiler-trust roles (`IxCK.Kernel.PinGen.Defs`) from 5975, likewise (122
out: the compiler-trust roles and their checks), and the `.indDecl` shape guard from
5853, likewise (44 in: the guard, its memoized walk and their specialisations; one more csimp, ruled),
and the mutual modeller's reading of Lean's recursive fields from 5897, likewise (9 more),
and the rest-only hoist and the decided units check from 5906, likewise (117 in),
and the prelude's shape check from 6023, likewise (12 in),
and the hoist guard from 6035, likewise (4 in),
and the in-model generator's totality from 6039, likewise (15 more; its nine ruled
`partial` definitions are total, and the ruling is gone),
and the admission chain's conversion to Lean `module`s from 6054, likewise
(codegen only: the partition's `HashSet` specialisations, 7 in and 1 out, and `wordC`
under its public name; externs, `unsafe` and csimp unchanged),
and the prelude-copy check (`State.keepsPrelude` in `readStream`) from 6060, likewise
(38 in: the check, the state's keys and the derived `DecidableEq` it compares with). -/

-- Keeping the fallback's recursors off the input's blocks (`fallbackIndexed`, `indexedRecords`,
-- through `contextOf`) adds four compiled functions. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Declining an inductive read whose declarations repeat a name (`lowerInductive` over
-- `lowerInductiveDecls`) adds 11 compiled functions, the entry's
-- (`IxCK/Kernel/Audit/Roots.lean`). Measured against a walk that stops at the guard; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- (`inputIndexed`) adds 32 compiled functions, the reader's, as above. Measured before
-- refreezing; externs, implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- The role-shape validation merge adds the same four compiled functions,
-- measured with the fallback-record guard. Execution allowances are unchanged.
-- Specification version 5 adds the tiered entry's 49.
-- Lifting the parameters of a nested occurrence's index arguments in the in-model generator
-- (`genNested`'s `fieldIdxAt` and `ctorIdxAt`) adds 2 compiled functions, the entry's
-- (`IxCK/Kernel/Audit/Roots.lean`).
-- Reflexive fields, members behind definitions and erasing fields in the in-model generator
-- (`fieldKind`, `fieldNorm`, `substMembers`, `ihBinder`) and the reader's K check on a nested
-- block add 21 compiled functions. Externs, implemented_by, unsafe, csimp and all ruling
-- counts are unchanged.
-- The Ixon v5 binder-data section (its parser and the local canonical check that
-- `Admission.decodeRecords` runs on every record) adds 38 compiled functions, as for
-- `Admission.checkBytes` (`IxCK/Kernel/Admission/Audit.lean`). Externs, implemented_by,
-- unsafe, csimp and all ruling counts are unchanged.
-- Modes in records and the reader's canonical natural-literal check take the closure from
-- 7107 compiled functions and 116 inherited externs to 7131 and 117.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions (`IxCK/Kernel/Audit/Roots.lean`). Externs, implemented_by, unsafe,
-- csimp and all ruling counts are unchanged.
-- Normalized recursor analysis and the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`)
-- move the tiered closure from 7190 compiled functions and 28 ruled csimps to 7237 and 29.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` surfaces specialized kernel helpers, ruled overrides, and all 5 `Blake3.Rust` externs.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Divide-and-conquer literal reading (`Reader.naturalOfList`) and saturating Géran bounds add 4 compiled functions.
-- Tail-recursive `getTagN0ValuesFast` (`getTagN0Values_eq_fast` `@[csimp]`) adds 1 compiled function
-- and 1 ruled csimp (`42 -> 43`).
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 31 compiled functions, 1 inherited csimp (`8 -> 9`), and 6 ruled csimps (`43 -> 49`).
-- DefAsserts extension byte adds 6 compiled functions (8503 -> 8509); other counts unchanged.
-- Mode specialization, fast `Address`/`Key` equality, stream-reader interning, and proved
-- `CoreC`/`Installed` `@[csimp]` fast paths update counts with zero unruled findings.
-- Cheap projections, official `defeqBody`, `CState.whnfCoreCheapC`, and `2^62` loop budgets
-- retire `defeqLoopI_eq_defeqLoopFast` (ruled csimp `55 -> 54`) and add 68 compiled functions
-- (`10624 -> 10692`); zero new externs, unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10692 -> 11775` compiled functions, inherited csimp `14 -> 15`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, `assumed`, and `computed_field` counts are unchanged.
-- Pure 64-byte `B2M16`, Lean 4.37.1 (`ctorIdx` rulings), and `e6e8efd271` eliminate all
-- `Blake3.Rust` FFI (`ruled assumed 6 -> 0`) and update counts to `13166` compiled functions.
/-- info: runtime closure of [Ixon.Authenticated.checkBytesTiered]: 13335 compiled functions; inherited externs 134, implemented_by 0, unsafe 85, csimp 20; ruled computed_field 30, ctorIdx 42, implemented_by 1, csimp 78 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith #[``Ixon.Authenticated.checkBytesTiered] #[`Init, `Std] Ixon.Authenticated.Audit.rulings

#guard_kernel_axioms Ixon.Authenticated.checkBytesTiered [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesTiered_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Authenticated.checkBytesTiered_typed [propext, Classical.choice, Quot.sound]
