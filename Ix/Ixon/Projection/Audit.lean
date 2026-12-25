import Ix.Ixon.Projection.Theorems
import IxCK.Kernel.Admission.Audit

/-! Projection reconstruction has an explicit boundary outside the
dependency-free kernel and codec. It takes its content hash as a parameter,
as the kernel's entry does, so its boundary admits no hasher: no `Blake3`
module, pure or foreign, and no `Ix.Address` module. The root library's
instantiation at BLAKE3 is audited on its own (`Ixon.Authenticated.Audit`). -/

namespace Ixon.Projection.Audit

/-- The certified entry with projection reconstruction. -/
def operations : Array Lean.Name :=
  #[``Projection.address, ``Projection.reconstruct, ``Projection.checkBytes]

def dataPrefixes : Array Lean.Name :=
  Ix.Kernel.Admission.Audit.dataImports ++ #[`Std, `Ix.Ixon.Projection]

/-- The theorem and audit modules under `dataPrefixes`. -/
def dataDenied : Array Lean.Name :=
  Ix.Kernel.Audit.importDenylist ++ #[`Ix.Ixon.Projection.Theorems, `Ix.Ixon.Projection.Audit]

def allowedData (name : Lean.Name) : Bool :=
  Ix.Kernel.Audit.allowed dataPrefixes name dataDenied

def allowedProof (name : Lean.Name) : Bool :=
  allowedData name || Ix.Kernel.Audit.allowed #[`Lean, `IxCK.Ixon.Verify, `Ix.Ixon.Projection.Theorems,
    `IxCK.Kernel.Admission.Theorems, `IxCK.Kernel.Admission.Bytes.Theorems] name

/-- The import closure of `roots` stays inside `allowed`, below the kernel's
ruled elaboration-time imports inside `Kernel.Audit.elaborationImports`
(the kernel's `BasisGen` uses `Lean` at elaboration time
only). -/
def checkImports (roots : Array Lean.Name) (allowed : Lean.Name → Bool) : Lean.Elab.Command.CommandElabM Unit := do
  let graph := Ix.Kernel.Audit.importEdges (← Lean.getEnv)
  for root in roots do
    unless graph.contains root do throwError m!"required root module is missing: {root}"
  let (closure, below) := Ix.Kernel.Audit.splitClosure graph Ix.Kernel.Audit.elaborationImports roots
  let offenders := closure.filter (!allowed ·) |>.qsort Lean.Name.lt
  unless offenders.isEmpty do throwError m!"forbidden projection imports: {offenders}"
  let elaborationOffenders := below.filter (fun module =>
    !allowed module && !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.elaborationImports.allowed module)
    |>.qsort Lean.Name.lt
  unless elaborationOffenders.isEmpty do
    throwError m!"forbidden projection imports below the elaboration-time imports: {elaborationOffenders}"
  Lean.logInfo m!"projection import boundary passed: {closure.size} modules"

end Ixon.Projection.Audit

#guard_msgs (drop info) in
run_cmd Ixon.Projection.Audit.checkImports #[`Ix.Ixon.Projection] Ixon.Projection.Audit.allowedData

#guard_msgs (drop info) in
run_cmd Ixon.Projection.Audit.checkImports #[`Ix.Ixon.Projection.Theorems] Ixon.Projection.Audit.allowedProof

#guard !Ixon.Projection.Audit.allowedData `Ix.Ixon.Projection.Theorems
#guard !Ixon.Projection.Audit.allowedData `IxCK.Kernel.Admission.Bytes.Theorems
#guard !Ixon.Projection.Audit.allowedData `Blake3.Rust
#guard !Ixon.Projection.Audit.allowedData `Blake3.C
#guard !Ixon.Projection.Audit.allowedData `Blake3.Pure.Proofs
#guard !Ixon.Projection.Audit.allowedData `Blake3
#guard !Ixon.Projection.Audit.allowedData `Blake3.Pure
#guard !Ixon.Projection.Audit.allowedData `Ix.Address.Pure
#guard !Ixon.Projection.Audit.allowedData `Ix.Address.Admission
#guard !Ixon.Projection.Audit.allowedData `Ix.Tc
#guard !Ixon.Projection.Audit.allowedData `Ix.Address
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Audit.importAllowlist `Ix.Address.Pure Ix.Kernel.Audit.importDenylist
#guard !Ix.Kernel.Audit.allowed Ixon.Audit.dataImports `Ix.Ixon.Projection
#guard !Ix.Kernel.Audit.allowed Ix.Kernel.Admission.Audit.dataImports `Ix.Ixon.Projection Ix.Kernel.Audit.importDenylist
#guard !Ixon.Projection.Audit.allowedData `Ix.Ixon.Projection.Audit
#guard !Ixon.Projection.Audit.allowedData `IxCK.Kernel.Admission.Theorems
#guard Ixon.Projection.Audit.allowedData `Ix.Ixon.Projection

/- Measured independently before freezing. The certified entry adds
projection reconstruction (under the entry's hash parameter, so no hasher) to
the certified byte admission
(`Ix.Kernel.Admission.Audit`), with the same ruled constructs and the same
codec: projection records are written with Ixon v4's TagN writer
(`Ixon.putTagN`, `tagNHeader`, `tagNEnd1..6`) and read with its reader
(`getTagN`, `getTagNWide`, `getTagN0Values`). Typed keys moved the
count from 5687 by the entry's change (`IxCK/Kernel/Audit/Roots.lean`);
`LetMeta` from 5478, by the let contract's equality, hash and `Repr`; the
arity-reduced walk change from 5505, by the sources of the arity-reduced `f._redArg` the walk
reaches (no extern, `unsafe`, `csimp` or `partial` constant among them); the
mode index from 5598, by the entry's change; its address keys from 5610
and 111 inherited externs, by the entry's change; the per-step memo reset,
shared binder metadata, fixed-width TagN fast paths, and task-parallel phase B
from 5574 and 113 inherited externs, by the entry's
change (`IxCK/Kernel/Audit/Roots.lean`: the memo state reset, the shared
binder metadata, the codec's TagN twins with their two ruled csimps, which
the projection writer and reader also call, and phase B on tasks with
`Init`'s `Task.spawn` and `Task.get`). Structured errors moved it from 5592 and 115
inherited externs, by the entry's change (`IxCK/Kernel/Audit/Roots.lean`: the
fold no longer spells keys or prints terms, and a fixed message is a one-part
list, two more closed objects per message site); the validation of the four
install anchors from 5810, by the entry's change; display annotations from
5821, by the entry's change (8 more, one more ruled csimp), and its failure display
from 5829 (30 more, one more ruled csimp); the reader's conversion to Lean `module`s from
5859, by the entry's change (28 more: the module's own specialisations,
`instBEqAddress.beq` and `Std.Format.defWidth` called); testing non-recursive fields after the auxiliary rewrite in the
in-model generator from 5887, by the entry's change (4 of `genNested`'s
specialisations gone, `IxCK/Kernel/Audit/Roots.lean`); retiring the compiler-trust roles (`IxCK.Kernel.PinGen.Defs`) from 5883, by the entry's change (122 out: the compiler-trust roles and
their checks, `IxCK/Kernel/Audit/Roots.lean`); the `.indDecl` shape guard from 5761, by the
entry's change (44 in: the guard, its memoized walk and their specialisations; one more csimp, ruled, `IxCK/Kernel/Audit/Roots.lean`); the mutual modeller's reading of Lean's
recursive fields from 5805, by the entry's change (9 more); the rest-only hoist and the
decided units check from 5814, by the entry's change (117 in,
`IxCK/Kernel/Audit/Roots.lean`); the prelude's shape check from 5931, by the entry's change (12 in); the hoist guard from 5943, by
the entry's change (4 in); the in-model generator's totality from
5947, by the entry's change (15 more; its nine ruled `partial` definitions are total,
and the ruling is gone); the prelude-copy check (`State.keepsPrelude` in `readStream`)
from 5962, by the entry's change (38 in: the check, the state's keys and the derived
`DecidableEq` it compares with; externs, `unsafe` and csimp unchanged). -/
-- The committed fallback recursor guard adds seven compiled
-- functions to each entry closure. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Keeping the fallback's recursors off the input's blocks (`fallbackIndexed`, `indexedRecords`,
-- through `contextOf`) adds four compiled functions. Measured before refreezing; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Declining an inductive read whose declarations repeat a name (`lowerInductive` over
-- `lowerInductiveDecls`) adds 11 compiled functions, the entry's
-- (`IxCK/Kernel/Audit/Roots.lean`). Measured against a walk that stops at the guard; externs,
-- implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- Leaving out of the index an input recursor filed under a block only the fallback supplies
-- (`inputIndexed`) adds 32, the entry's (`IxCK/Kernel/Audit/Roots.lean`). Measured before
-- refreezing; externs, implemented_by, unsafe, csimp and all ruling counts are unchanged.
-- The role-shape validation merge adds the four compiled functions attributed in
-- `IxCK/Kernel/Audit/Roots.lean`, measured with the fallback-record guard above.
-- Execution allowances are unchanged.
-- The expanded role and evidence catalog adds 811 compiled functions (495 role
-- helpers, 208 key helpers and 108 fixture helpers) and removes eight obsolete
-- specializations. The complete extern, unsafe, implementation, replacement and
-- opaque entry sets are identical; only the compiled-function count changes.
-- Auditing `@[csimp]` replacements whose target was inlined into its caller
-- records `Ix.Kernel.Cached.withChain_eq_impl` (`@[inline] def withChainImpl`) in
-- `Ix.Kernel.Cached` (26 -> 27; see `IxCK/Kernel/Audit/Roots.lean`).
-- The indexed inductive shape guard adds 14 compiled functions net and the
-- proved indShapeOk_eq_indShapeOkFast replacement (27 -> 28 ruled csimps; see
-- `IxCK/Kernel/Audit/Roots.lean`).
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
-- The Ixon v5 binder-data section (its parser and the local canonical check that
-- `Admission.decodeRecords` runs on every record) adds 38 compiled functions, as for
-- `Admission.checkBytes` (`IxCK/Kernel/Admission/Audit.lean`). Externs, implemented_by,
-- unsafe, csimp and all ruling counts are unchanged.
-- Modes in records (the section nodes' modes, let headers, definition assertions and
-- constructor field modes, `Constant.modesCanonical`) take the closure from 7009 compiled
-- functions and 113 inherited externs to 7028 and 114, as for `Admission.checkBytes`.
-- The reader's canonical natural-literal check (`ECx.natAt`) adds 5.
-- Indexing and lowering twin recursor records (`RecIndex.twins`, `readRecursor`, `lowerTwin`)
-- add 24 compiled functions (`IxCK/Kernel/Audit/Roots.lean`). Externs, implemented_by, unsafe,
-- csimp and all ruling counts are unchanged.
-- Normalized recursor analysis and the proved csimp replacement (`IxCK/Kernel/Audit/Roots.lean`)
-- move the closure from 7092 compiled functions and 28 ruled csimps to 7139 and 29.
-- Transitive logical-body `scanLogical` walk in `Runtime.lean` catches 3 multi-hop inlined ruled `@[csimp]`s (29 -> 32).
-- Hardened `Runtime.lean` (`._at_` specialization resolution + target enqueueing) additionally surfaces all inlined ruled `@[computed_field]` `_override`s (`21 -> 29`) and `withExclusiveUnsafe` (`implemented_by 1`), with zero unruled findings.
-- Kernel hardening updates counts (refreshed in reconciliation).
-- Divide-and-conquer literal reading (`Reader.naturalOfList`) and saturating Géran bounds add 4 compiled functions.
-- Tail-recursive `getTagN0ValuesFast` (`getTagN0Values_eq_fast` `@[csimp]`) adds 1 compiled function
-- and 1 ruled csimp (`42 -> 43`).
-- Direct-`ByteArray` `Nat` decoding and literal-blob memoization (`Reader.lean` `@[csimp]`s; IX-39)
-- add 31 compiled functions, 1 inherited csimp (`8 -> 9`), and 6 ruled csimps (`43 -> 49`).
-- DefAsserts extension byte adds 6 compiled functions (8402 -> 8408); other counts unchanged.
-- Mode specialization, fast `Address`/`Key` equality, stream-reader interning, and proved
-- `CoreC`/`Installed` `@[csimp]` fast paths update counts with zero unruled findings.
-- Cheap projections (`whnfCore (cheap : Bool)`, `reduceProjCore`, `lazyDeltaProjReduction`),
-- official `defeqBody` (`quickDefEq`, `defeqOffset`, `tryUnfoldProjApp`, `defeqProjPair`),
-- `CState.whnfCoreCheapC`, and `2^62` loop budgets retire `defeqLoopI_eq_defeqLoopFast`
-- (ruled csimp `55 -> 54`) and add 59 compiled functions (`10193 -> 10252`); zero new externs,
-- unsafe declarations, or unruled findings.
-- Host cutover to the uniform checked inductive installer (`2c1553883b`/`8ce76e358f`) updates
-- counts (`10252 -> 11335` compiled functions, inherited csimp `14 -> 15`, ruled csimp `54 -> 53`);
-- externs, `implemented_by`, `unsafe`, and `computed_field` counts are unchanged.
-- Lean 4.37.1 (`ctorIdx` fast-tag rulings) and Stage 1B/K16 TCB refresh update the
-- compiled-function and ruled `ctorIdx` counts with zero unruled findings.
-- Single-pass driver / wave-parallel Phase A / RC-linear checkBlockS (`e6e8efd271`) updates
-- counts (12340 -> 12349 compiled functions; strictly fewer inherited unsafe 83 -> 82,
-- inherited csimp 13 -> 12, ruled ctorIdx 39 -> 38; zero new externs, zero unruled findings).
/-- info: runtime closure of [Ixon.Projection.address,
 Ixon.Projection.reconstruct,
 Ixon.Projection.checkBytes]: 12349 compiled functions; inherited externs 121, implemented_by 0, unsafe 82, csimp 12; ruled computed_field 31, ctorIdx 38, implemented_by 1, csimp 53 -/
#guard_msgs (whitespace := lax) in
run_cmd Ix.Kernel.Audit.checkRuntimeWith Ixon.Projection.Audit.operations #[`Init, `Std] Ix.Kernel.Audit.runtimeRulings

#guard_kernel_axioms Ixon.Projection.Expanded.hashed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.requests_spec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.Reads.decode [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.reconstruct_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.Added.preserves [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.Added.lookup [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.Added.primaries [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.Expanded.complete [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.Expanded.origin [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.Expanded.length [propext, Classical.choice, Quot.sound]
-- The projection writer the reconstruction runs.
#guard_kernel_axioms Ix.Kernel.Egress.writeProjection_reading [propext, Classical.choice]
#guard_kernel_axioms Ix.Kernel.Egress.writeProjection_roundtrip [propext, Classical.choice]
#guard_kernel_axioms Ixon.Projection.checkBytes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.checkBytes_ok_iff [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.checkBytes_of_expansion [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.checkBytes_reading [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.checkBytes_authentic [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.checkBytes_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ixon.Projection.checkBytes_no_proof_of_False [propext, Classical.choice, Quot.sound]

/-- info: def Ixon.Projection.address : (ByteArray → Address) → Ixon.Constant → Address :=
fun hash record => hash (Ixon.serConstant record) -/
#guard_msgs (whitespace := lax) in
#print Ixon.Projection.address

/-- info: Ixon.Projection.requests_spec : ∀ (constants : Ix.Kernel.Ingress.Constants)
  (request : Ixon.Projection.Request),
  request ∈ Ixon.Projection.requests constants ↔ Ixon.Projection.Requested constants request -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.requests_spec

/-- info: Ixon.Projection.reconstruct_ok_iff : ∀ (hash : ByteArray → Address) (limit : Nat)
  (input output : Ix.Kernel.Ingress.Constants),
  Ixon.Projection.reconstruct hash limit input = Except.ok output ↔ Ixon.Projection.Expanded hash limit input output -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.reconstruct_ok_iff

/-- info: @Ixon.Projection.Added.primaries : ∀ {hash : ByteArray → Address} {todo : List Ixon.Projection.Request}
  {input output : Ix.Kernel.Ingress.Constants},
  Ixon.Projection.Added hash todo input output → Ixon.Projection.primaries output = Ixon.Projection.primaries input -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.Added.primaries

/-- info: @Ixon.Projection.Added.lookup : ∀ {hash : ByteArray → Address} {todo : List Ixon.Projection.Request}
  {input output : Ix.Kernel.Ingress.Constants},
  Ixon.Projection.Added hash todo input output →
    ∀ {key : Address} {record : Ixon.Constant},
      Ix.Kernel.Ingress.lookup input key = some record → Ix.Kernel.Ingress.lookup output key = some record -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.Added.lookup

/-- info: @Ixon.Projection.Expanded.complete : ∀ {hash : ByteArray → Address} {limit : Nat}
  {input output : Ix.Kernel.Ingress.Constants},
  Ixon.Projection.Expanded hash limit input output →
    ∀ {request : Ixon.Projection.Request},
      Ixon.Projection.Requested input request →
        ∃ record,
          Ixon.Projection.Reads request record ∧
            Ix.Kernel.Ingress.lookup output (Ixon.Projection.address hash record) = some record -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.Expanded.complete

/-- info: @Ixon.Projection.Expanded.origin : ∀ {hash : ByteArray → Address} {limit : Nat}
  {input output : Ix.Kernel.Ingress.Constants},
  Ixon.Projection.Expanded hash limit input output →
    ∀ {pair : Address × Ixon.Constant},
      pair ∈ output →
        pair ∈ input ∨
          ∃ request,
            Ixon.Projection.Requested input request ∧
              Ixon.Projection.Reads request pair.snd ∧ pair.fst = hash (Ixon.serConstant pair.snd) -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.Expanded.origin

/-- info: @Ixon.Projection.Expanded.hashed : ∀ {hash : ByteArray → Address} {limit : Nat}
  {input output : Ix.Kernel.Ingress.Constants},
  Ixon.Projection.Expanded hash limit input output →
    Ix.Kernel.Admission.Hashed hash input → Ix.Kernel.Admission.Hashed hash output -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.Expanded.hashed

/-- info: @Ixon.Projection.Expanded.length : ∀ {hash : ByteArray → Address} {limit : Nat}
  {input output : Ix.Kernel.Ingress.Constants},
  Ixon.Projection.Expanded hash limit input output → List.length output ≤ List.length input + limit -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.Expanded.length

/-! ### The certified entry's theorems -/

/-- info: Ixon.Projection.checkBytes_ok_iff : ∀ (hash : ByteArray → Address) (binding : Ix.Kernel.Admission.Binding)
  (maxProjections : Nat) (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
  (blobs : Ix.Kernel.Ingress.Blobs) (hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint)
  (env : Ix.Kernel.Env Ix.Kernel.Mode.anon),
  Ixon.Projection.checkBytes hash binding maxProjections limits records blobs hint = Except.ok env ↔
    Ix.Kernel.Admission.WithinBatch limits records blobs ∧
      Ix.Kernel.Admission.UniqueKeys records blobs ∧
        Ix.Kernel.Admission.Authentic hash records blobs ∧
          ∃ input output,
            Ix.Kernel.Admission.RecordsRead limits records input ∧
              Ix.Kernel.Admission.DepthsWithin limits records input ∧
                Ixon.Projection.Expanded hash maxProjections input output ∧
                  Ix.Kernel.Admission.checkConstantsAt hash binding output blobs hint limits.fold = Except.ok env -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.checkBytes_ok_iff

/-- info: @Ixon.Projection.checkBytes_of_expansion : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {maxProjections : Nat} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {input output : Ix.Kernel.Ingress.Constants} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint},
  Ix.Kernel.Admission.WithinBatch limits records blobs →
    Ix.Kernel.Admission.UniqueKeys records blobs →
      Ix.Kernel.Admission.Authentic hash records blobs →
        Ix.Kernel.Admission.RecordsRead limits records input →
          Ix.Kernel.Admission.DepthsWithin limits records input →
            Ixon.Projection.Expanded hash maxProjections input output →
              Ixon.Projection.checkBytes hash binding maxProjections limits records blobs hint =
                Except.mapError Ixon.Projection.CheckError.checker
                  (Ix.Kernel.Admission.checkConstantsAt hash binding output blobs hint limits.fold) -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.checkBytes_of_expansion

/-- info: @Ixon.Projection.checkBytes_reading : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {maxProjections : Nat} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Projection.checkBytes hash binding maxProjections limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.UniqueKeys records blobs ∧
      Ix.Kernel.Admission.Authentic hash records blobs ∧
        ∃ input output,
          Ix.Kernel.Admission.RecordsRead limits records input ∧
            Ixon.Projection.Expanded hash maxProjections input output ∧
              Ix.Kernel.Admission.Hashed hash output ∧
                ∃ t pre,
                  Ix.Kernel.Admission.BindingAdmitted hash binding t ∧
                    Ix.Kernel.Reader.preludeFor t = Except.ok pre ∧
                      Ix.Kernel.Admission.Installed hash t pre output blobs hint env -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.checkBytes_reading

/-- info: @Ixon.Projection.checkBytes_authentic : ∀ {hash : ByteArray → Address} {binding : Ix.Kernel.Admission.Binding}
  {maxProjections : Nat} {limits : Ix.Kernel.Admission.Limits} {records : Ix.Kernel.Admission.Records}
  {blobs : Ix.Kernel.Ingress.Blobs} {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
  {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Projection.checkBytes hash binding maxProjections limits records blobs hint = Except.ok env →
    Ix.Kernel.Admission.Authentic hash records blobs ∧
      ∃ output,
        Ix.Kernel.Admission.Hashed hash output ∧
          Ix.Kernel.Admission.checkConstantsAt hash binding output blobs hint limits.fold = Except.ok env -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.checkBytes_authentic

/-- info: Ixon.Projection.checkBytes_has_model : ∀ (V : Type u_1) [inst : Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {maxProjections : Nat} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Projection.checkBytes hash binding maxProjections limits records blobs hint = Except.ok env →
    Nonempty (Ix.Kernel.Model V env) -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.checkBytes_has_model

/-- info: Ixon.Projection.checkBytes_no_proof_of_False : ∀ (V : Type u_1) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
  {binding : Ix.Kernel.Admission.Binding} {maxProjections : Nat} {limits : Ix.Kernel.Admission.Limits}
  {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
  {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env Ix.Kernel.Mode.anon},
  Ixon.Projection.checkBytes hash binding maxProjections limits records blobs hint = Except.ok env →
    ∀ (ci : Ix.Kernel.ConstantInfo Ix.Kernel.Mode.anon),
      ci ∈ env.consts → ci.toConstantVal.type = Ix.Kernel.Expr.const (Ix.Kernel.roleKey Ix.Kernel.Role.false) [] → False -/
#guard_msgs (whitespace := lax) in
#check @Ixon.Projection.checkBytes_no_proof_of_False

-- Reconstruction hashes through the entry's parameter, so it adds no extern
-- (only Lean 4.37.1's compiler-generated `ProjectionLayout.ctorIdx._impl`).
/-- info: Additional certified projection externs: []
---
info: Additional certified projection unsafe: [Ix.Kernel.Egress.ProjectionLayout.ctorIdx._impl] -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let env ← Lean.getEnv
  let before := Ix.Kernel.Audit.runtimeClosure env Ix.Kernel.Admission.Audit.operations
  let after := Ix.Kernel.Audit.runtimeClosure env Ixon.Projection.Audit.operations
  Lean.logInfo m!"Additional certified projection externs: {after.externs.filter (!before.externs.contains ·)}"
  Lean.logInfo m!"Additional certified projection unsafe: {after.unsafes.filter (!before.unsafes.contains ·)}"
