import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Admission.Theorems
import IxCK.Kernel.Admission.TierTheorems
import IxCK.Kernel.Admission.UserAxioms.Model
import IxCK.Kernel.Audit.FinalCapstones
import IxCK.Kernel.Audit.NativeCapstones
import IxCK.Kernel.Audit.NativeSelfTest
import IxCK.Kernel.Audit.SilentCapstones
import IxCK.Kernel.Audit.IndexedCapstones
import IxCK.Kernel.Audit.TrieCapstones
import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.Imports
import IxCK.Kernel.Audit.ClosureManifest
import IxCK.Kernel.Ixon.NonContradiction

/-! # Capstone Statement Lock (`W9 K0` — R31 Item 7)

Spec-only lock pinning every top-level ZFC soundness theorem signature, its exact
axiom boundary, the spec-layer import fence, and the canonical SHA-256 kernel
content digests of the specification definitions (`SetTheory`, `Denotes`, `Model`,
`Consistent`, `StrongModel`, `ValueClauses`, `Authentic`, `Hashed`, `WithinBatch`,
`UniqueKeys`, `BindingAdmitted`, `RecordsRead`, and every constructor thereof).

Purpose: prevent W9 K1–K5 (and any future kernel refactor) from silently weakening
a capstone statement, adding hidden hypotheses, relaxing a specification definition's
body, or introducing non-standard axioms. Zero `sorry`, zero new axioms, zero kernel
bypasses.

Unlike text-only `#guard_msgs in #check` checks:
1. Every top-level ZFC soundness theorem is bound by an explicit Lean type annotation
   (`theorem lock_<name> : <ExactType> := @<Theorem>`), checked directly by Lean's
   kernel for exact universe polymorphism, binder structure, hypotheses, and conclusions.
2. Every specification definition and every constructor of every specification inductive
   has its canonical alpha-equivalence kernel DAG (`ClosureManifest.constBytes`) pinned
   by SHA-256 digest, so changing the body of `Model`, `Denotes`, `SetTheory`, `Consistent`,
   or the byte-admission predicates fails elaboration even if pretty-printed theorem
   signatures are textually identical.
3. Checker implementation modules (`Core`, `CoreC`, `CoreFast`, `Circuit`, `Inductives/*`)
   are NOT included in the spec-body digest table, so legitimate K1–K3 implementation work
   elaborates cleanly as long as the pinned ZFC contracts remain intact.
4. Every locked capstone is individually fenced to `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel.Audit.StatementLock

open Ix.Kernel
open Ix.Kernel.Admission
open Ix.Kernel.Reader
open Ix.Kernel.Tier (TierConst)
open Ix.Kernel.Cached (StrongModel ValueClauses)

universe u

/-! ## 1. Host Cached Kernel Capstones (`IxCK.Kernel.MainTheorem`) -/

theorem lock_model_exists_cfg :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      (ev : Evidences md) (ds : Array (Declaration md)) (cfg : Cached.FoldConfig)
      (env : Env md),
      Cached.checkDecls .verified ev ds cfg = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.model_exists_cfg

theorem lock_model_exists :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md),
      Cached.checkDecls .verified ev ds = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.model_exists

theorem lock_model_exists_of_no_user_axioms_cfg :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      (ev : Evidences md) (ds : Array (Declaration md)) (cfg : Cached.FoldConfig)
      (env : Env md),
      Cached.checkDeclsWithUserAxioms .verified ev ds cfg = .ok env →
      userAxiomsOfDecls ds.toList = [] →
      Nonempty (Model V env) :=
  @Ix.Kernel.model_exists_of_no_user_axioms_cfg

theorem lock_model_exists_of_no_user_axioms :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md),
      Cached.checkDeclsWithUserAxioms .verified ev ds = .ok env →
      userAxiomsOfDecls ds.toList = [] →
      Nonempty (Model V env) :=
  @Ix.Kernel.model_exists_of_no_user_axioms

theorem lock_checkDecls_consistent :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md),
      Cached.checkDecls .verified ev ds = .ok env →
      Consistent env :=
  @Ix.Kernel.checkDecls_consistent

/-! ## 2. Certified Ixon Byte-Admission Capstones (`IxCK.Kernel.Admission`) -/

theorem lock_checkBytes_has_model :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytes_has_model

theorem lock_checkBytesWith_has_model :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {pre : Prelude .anon} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesWith hash binding pre limits records blobs hint = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytesWith_has_model

theorem lock_checkBytes_has_model_values :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      ∃ M : Model V env, ∀ cv value hint',
        ConstantInfo.defnInfo cv value hint' ∈ env.consts →
        ∀ φ ρ, Denotes M.cval env φ ρ value (M.cval cv.name φ) :=
  @Ix.Kernel.Admission.checkBytes_has_model_values

theorem lock_checkBytes_consistent :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      Consistent env :=
  @Ix.Kernel.Admission.checkBytes_consistent

theorem lock_checkBytes_no_empty_type :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      ∃ M : Model V env,
        ∀ ci ∈ env.consts, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (T : V),
          Denotes M.cval env φ ρ ci.toConstantVal.type T → T ≠ SetTheory.empty :=
  @Ix.Kernel.Admission.checkBytes_no_empty_type

theorem lock_checkBytes_no_proof_of_False :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .false) [] → False :=
  @Ix.Kernel.Admission.checkBytes_no_proof_of_False

theorem lock_checkBytes_no_False_theorem :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      ∀ {t : RoleTable} {pre : Prelude .anon},
        admitBinding hash binding = .ok t →
        preludeFor t = .ok pre →
        ∀ {constants : List (Address × Ixon.Constant)},
          RecordsRead limits records constants →
          ∀ {owner : Address} {c : Ixon.Constant} {d : Ixon.Definition},
            (owner, c) ∈ constants →
            c.info = .defn d →
            d.kind = .thm →
            (definitionReader (streamContext hash t pre constants blobs hint) owner c d).read d.typ =
              .ok (.const (roleKey .false) []) →
            False :=
  @Ix.Kernel.Admission.checkBytes_no_False_theorem

theorem lock_checkBytes_no_proof_of_Empty :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .empty) [] → False :=
  @Ix.Kernel.Admission.checkBytes_no_proof_of_Empty

theorem lock_checkBytes_no_Empty_theorem :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytes hash binding limits records blobs hint = .ok env →
      ∀ {t : RoleTable} {pre : Prelude .anon},
        admitBinding hash binding = .ok t →
        preludeFor t = .ok pre →
        ∀ {constants : List (Address × Ixon.Constant)},
          RecordsRead limits records constants →
          ∀ {owner : Address} {c : Ixon.Constant} {d : Ixon.Definition},
            (owner, c) ∈ constants →
            c.info = .defn d →
            d.kind = .thm →
            (definitionReader (streamContext hash t pre constants blobs hint) owner c d).read d.typ =
              .ok (.const (roleKey .empty) []) →
            False :=
  @Ix.Kernel.Admission.checkBytes_no_Empty_theorem

theorem lock_checkBytesStrict_has_model :
    ∀ (V : Type u) [SetTheory V] {pins : RolePins}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesStrict pins hash binding limits records blobs hint = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytesStrict_has_model

theorem lock_checkBytesStrict_consistent :
    ∀ (V : Type u) [SetTheory V] {pins : RolePins}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesStrict pins hash binding limits records blobs hint = .ok env →
      Consistent env :=
  @Ix.Kernel.Admission.checkBytesStrict_consistent

theorem lock_checkBytesStrict_no_proof_of_False :
    ∀ (V : Type u) [SetTheory V] {pins : RolePins}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesStrict pins hash binding limits records blobs hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .false) [] → False :=
  @Ix.Kernel.Admission.checkBytesStrict_no_proof_of_False

theorem lock_checkBytesStrict_no_proof_of_Empty :
    ∀ (V : Type u) [SetTheory V] {pins : RolePins}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesStrict pins hash binding limits records blobs hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .empty) [] → False :=
  @Ix.Kernel.Admission.checkBytesStrict_no_proof_of_Empty

theorem lock_checkBytesTiered_has_model :
    ∀ (V : Type u) [SetTheory V] {hash : ByteArray → Address}
      {binding : Binding} {limits : Limits} {records : Records}
      {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon} {ts : List (TierConst .anon)},
      checkBytesTiered hash binding limits records blobs hint = .ok (env, ts) →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytesTiered_has_model

theorem lock_checkBytesUnder_has_model_of_nil :
    ∀ (V : Type u) [SetTheory V] {policy : Cached.AxiomPolicy}
      {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
      {limits : Limits} {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesUnder policy hash binding pre limits records blobs hint = .ok (env, []) →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytesUnder_has_model_of_nil

/-! ## 3. Shard-Immutable `FinalEnv` / Circuit Kernel Capstones -/

theorem lock_checkDeclsTrieFinal_model :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrieFinal fuel pre ev planned ds = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.checkDeclsTrieFinal_model

theorem lock_checkDeclsTrieFinal_strongModel :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrieFinal fuel pre ev planned ds = .ok env →
      Nonempty (StrongModel V env) :=
  @Ix.Kernel.Cached.checkDeclsTrieFinal_strongModel

theorem lock_checkDeclsTrieFinal_model_values :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrieFinal fuel pre ev planned ds = .ok env →
      ∃ M : Model V env, ValueClauses M :=
  @Ix.Kernel.Cached.checkDeclsTrieFinal_model_values

theorem lock_checkDeclsTrieFinal_no_proof_of_False :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrieFinal fuel pre ev planned ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  @Ix.Kernel.checkDeclsTrieFinal_no_proof_of_False

theorem lock_checkDeclsTrieFinal_no_proof_of_Empty :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrieFinal fuel pre ev planned ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  @Ix.Kernel.checkDeclsTrieFinal_no_proof_of_Empty

theorem lock_checkBytesFinal_has_model :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytesFinal_has_model

theorem lock_checkBytesFinal_strongModel :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      Nonempty (StrongModel V env) :=
  @Ix.Kernel.Admission.checkBytesFinal_strongModel

theorem lock_checkBytesFinal_has_model_values :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      ∃ M : Model V env, ∀ cv value hint',
        ConstantInfo.defnInfo cv value hint' ∈ env.consts →
        ∀ φ ρ, Denotes M.cval env φ ρ value (M.cval cv.name φ) :=
  @Ix.Kernel.Admission.checkBytesFinal_has_model_values

theorem lock_checkBytesFinal_no_proof_of_False :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .false) [] → False :=
  @Ix.Kernel.Admission.checkBytesFinal_no_proof_of_False

theorem lock_checkBytesFinal_no_proof_of_Empty :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesFinal fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .empty) [] → False :=
  @Ix.Kernel.Admission.checkBytesFinal_no_proof_of_Empty

/-! ## 3b. Pure-`Array` Cached `Native` & `NativeSeq` Raw-Bytes Capstones -/

theorem lock_checkBytesNative_strongModel :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      Nonempty (StrongModel V env) :=
  @Ix.Kernel.Admission.checkBytesNative_strongModel

theorem lock_checkBytesNative_has_model :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytesNative_has_model

theorem lock_checkBytesNative_model_values :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      ∃ M : Model V env, ValueClauses M :=
  @Ix.Kernel.Admission.checkBytesNative_model_values

theorem lock_checkBytesNative_no_proof_of_False :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .false) [] → False :=
  @Ix.Kernel.Admission.checkBytesNative_no_proof_of_False

theorem lock_checkBytesNative_no_proof_of_Empty :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {planned : List (ConstantInfo .anon)}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNative fuel preAnnotated hash binding limits records blobs planned hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .empty) [] → False :=
  @Ix.Kernel.Admission.checkBytesNative_no_proof_of_Empty

theorem lock_checkBytesNativeSeq_strongModel :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env →
      Nonempty (StrongModel V env) :=
  @Ix.Kernel.Admission.checkBytesNativeSeq_strongModel

theorem lock_checkBytesNativeSeq_has_model :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env →
      Nonempty (Model V env) :=
  @Ix.Kernel.Admission.checkBytesNativeSeq_has_model

theorem lock_checkBytesNativeSeq_model_values :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env →
      ∃ M : Model V env, ValueClauses M :=
  @Ix.Kernel.Admission.checkBytesNativeSeq_model_values

theorem lock_checkBytesNativeSeq_no_proof_of_False :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .false) [] → False :=
  @Ix.Kernel.Admission.checkBytesNativeSeq_no_proof_of_False

theorem lock_checkBytesNativeSeq_no_proof_of_Empty :
    ∀ (V : Type u) [SetTheory V] {fuel : Nat} {preAnnotated : Bool}
      {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
      {records : Records} {blobs : Ingress.Blobs}
      {hint : ConstRef Address → Option ReducibilityHint}
      {env : Env .anon},
      checkBytesNativeSeq fuel preAnnotated hash binding limits records blobs hint = .ok env →
      ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (roleKey .empty) [] → False :=
  @Ix.Kernel.Admission.checkBytesNativeSeq_no_proof_of_Empty

/-! ## 3c. Placed 7-Root `NativeABI` `CFK1` Capstones -/

theorem lock_nativeABI_strongModel :
    ∀ (V : Type u) [SetTheory V] {capHint fuel : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size →
      env.failed = false ∧
      ∃ envCtx envMod : Env .anon,
        (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
        HEnvAgree env.ctx env.limit envCtx ∧
        FinalHCapsMatch env.ctx envCtx ∧
        EnvThmEquiv envCtx envMod ∧
        Nonempty (StrongModel V envMod) :=
  @Ix.Kernel.Cached.Ix.Kernel.nativeABI_strongModel

theorem lock_nativeABI_model_values :
    ∀ (V : Type u) [SetTheory V] {capHint fuel : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size →
      env.failed = false ∧
      ∃ envCtx envMod : Env .anon,
        (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
        HEnvAgree env.ctx env.limit envCtx ∧
        FinalHCapsMatch env.ctx envCtx ∧
        EnvThmEquiv envCtx envMod ∧
        ∃ M : Model V envMod, ValueClauses M :=
  @Ix.Kernel.Cached.Ix.Kernel.nativeABI_model_values

theorem lock_nativeABI_no_proof_of_False :
    ∀ (V : Type u) [SetTheory V] {capHint fuel : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size →
      env.failed = false ∧
      ∀ (k : Key .anon) (hci : HConstInfo .anon),
        env.ctx.find? k = some hci →
        hci.toConstInfo.toConstantVal.type = .const falseName [] → False :=
  @Ix.Kernel.nativeABI_no_proof_of_False

theorem lock_nativeABI_no_proof_of_Empty :
    ∀ (V : Type u) [SetTheory V] {capHint fuel : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size →
      env.failed = false ∧
      ∀ (k : Key .anon) (hci : HConstInfo .anon),
        env.ctx.find? k = some hci →
        hci.toConstInfo.toConstantVal.type = .const emptyName [] → False :=
  @Ix.Kernel.nativeABI_no_proof_of_Empty

theorem lock_nativeABI_strongModel_selftest_witness :
    ∀ (V : Type u) [SetTheory V],
      let env := nativeLoadChunks (nativeEnvEmpty 16) [(cfSelfTestChunk 1, 208)]
      env.failed = false ∧
      ∃ envCtx envMod : Env .anon,
        (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
        HEnvAgree env.ctx env.limit envCtx ∧
        FinalHCapsMatch env.ctx envCtx ∧
        EnvThmEquiv envCtx envMod ∧
        Nonempty (StrongModel V envMod) :=
  @Ix.Kernel.Cached.Ix.Kernel.nativeABI_strongModel_selftest_witness

theorem lock_nativeABICached_strongModel :
    ∀ (V : Type u) [SetTheory V] {capHint fuel small : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
      {wc' : WorkerCache .anon},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
        ⟨env.tasks.size, wc'⟩ →
      env.failed = false ∧
      ∃ envCtx envMod : Env .anon,
        (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
        HEnvAgree env.ctx env.limit envCtx ∧
        FinalHCapsMatch env.ctx envCtx ∧
        EnvThmEquiv envCtx envMod ∧
        Nonempty (StrongModel V envMod) :=
  @Ix.Kernel.Cached.Ix.Kernel.nativeABICached_strongModel

theorem lock_nativeABICached_model_values :
    ∀ (V : Type u) [SetTheory V] {capHint fuel small : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
      {wc' : WorkerCache .anon},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
        ⟨env.tasks.size, wc'⟩ →
      env.failed = false ∧
      ∃ envCtx envMod : Env .anon,
        (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
        HEnvAgree env.ctx env.limit envCtx ∧
        FinalHCapsMatch env.ctx envCtx ∧
        EnvThmEquiv envCtx envMod ∧
        ∃ M : Model V envMod, ValueClauses M :=
  @Ix.Kernel.Cached.Ix.Kernel.nativeABICached_model_values

theorem lock_nativeABICached_no_proof_of_False :
    ∀ (V : Type u) [SetTheory V] {capHint fuel small : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
      {wc' : WorkerCache .anon},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
        ⟨env.tasks.size, wc'⟩ →
      env.failed = false ∧
      ∀ (k : Key .anon) (hci : HConstInfo .anon),
        env.ctx.find? k = some hci →
        hci.toConstInfo.toConstantVal.type = .const falseName [] → False :=
  @Ix.Kernel.nativeABICached_no_proof_of_False

theorem lock_nativeABICached_no_proof_of_Empty :
    ∀ (V : Type u) [SetTheory V] {capHint fuel small : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
      {wc' : WorkerCache .anon},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.tasks.size < cfCheckErrBit →
      nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
        ⟨env.tasks.size, wc'⟩ →
      env.failed = false ∧
      ∀ (k : Key .anon) (hci : HConstInfo .anon),
        env.ctx.find? k = some hci →
        hci.toConstInfo.toConstantVal.type = .const emptyName [] → False :=
  @Ix.Kernel.nativeABICached_no_proof_of_Empty

theorem lock_nativeABI_of_tasksAccepted :
    ∀ (V : Type u) [SetTheory V] {capHint fuel : Nat}
      {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv},
      capHint ≤ 1073741816 →
      nativeLoadChunks (nativeEnvEmpty capHint) chunks = env →
      env.failed = false →
      (∀ i, i < env.tasks.size →
        TaskAccepted env.ctx env.natOpCount env.tasks fuel i) →
      env.failed = false ∧
      ∃ envCtx envMod : Env .anon,
        (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
        HEnvAgree env.ctx env.limit envCtx ∧
        FinalHCapsMatch env.ctx envCtx ∧
        EnvThmEquiv envCtx envMod ∧
        Model.EnvModelT V .verified envMod :=
  @Ix.Kernel.nativeABI_of_tasksAccepted

/-! ## 4. Silent, Indexed, and Growing-Trie Kernel Capstones -/

theorem lock_checkDeclsSilent_strongModel :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env : Env md},
      checkDeclsSilent .verified F ev ds = .ok env →
      Nonempty (StrongModel V env) :=
  @Ix.Kernel.Cached.checkDeclsSilent_strongModel

theorem lock_checkDeclsSilent_model_values :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env : Env md},
      checkDeclsSilent .verified F ev ds = .ok env →
      ∃ M : Model V env, ValueClauses M :=
  @Ix.Kernel.Cached.checkDeclsSilent_model_values

theorem lock_checkDeclsSilent_no_proof_of_False :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {μ : CheckMode} (_ : μ.verifiedChecks = true)
      {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env : Env md},
      checkDeclsSilent μ F ev ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  @Ix.Kernel.checkDeclsSilent_no_proof_of_False

theorem lock_checkDeclsSilent_no_proof_of_Empty :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {μ : CheckMode} (_ : μ.verifiedChecks = true)
      {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env : Env md},
      checkDeclsSilent μ F ev ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  @Ix.Kernel.checkDeclsSilent_no_proof_of_Empty

theorem lock_checkDeclsIndexed_strongModel :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsIndexed fuel pre ev planned ds = .ok env →
      Nonempty (StrongModel V env) :=
  @Ix.Kernel.Cached.checkDeclsIndexed_strongModel

theorem lock_checkDeclsIndexed_model_values :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsIndexed fuel pre ev planned ds = .ok env →
      ∃ M : Model V env, ValueClauses M :=
  @Ix.Kernel.Cached.checkDeclsIndexed_model_values

theorem lock_checkDeclsIndexed_no_proof_of_False :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsIndexed fuel pre ev planned ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  @Ix.Kernel.checkDeclsIndexed_no_proof_of_False

theorem lock_checkDeclsIndexed_no_proof_of_Empty :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md},
      checkDeclsIndexed fuel pre ev planned ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  @Ix.Kernel.checkDeclsIndexed_no_proof_of_Empty

theorem lock_checkDeclsTrie_strongModel :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrie fuel pre ev ds = .ok env →
      Nonempty (StrongModel V env) :=
  @Ix.Kernel.Cached.checkDeclsTrie_strongModel

theorem lock_checkDeclsTrie_model_values :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrie fuel pre ev ds = .ok env →
      ∃ M : Model V env, ValueClauses M :=
  @Ix.Kernel.Cached.checkDeclsTrie_model_values

theorem lock_checkDeclsTrie_no_proof_of_False :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrie fuel pre ev ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  @Ix.Kernel.checkDeclsTrie_no_proof_of_False

theorem lock_checkDeclsTrie_no_proof_of_Empty :
    ∀ {md : Mode} (V : Type u) [SetTheory V]
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ds : List (Declaration md)} {env : Env md},
      checkDeclsTrie fuel pre ev ds = .ok env →
      ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  @Ix.Kernel.checkDeclsTrie_no_proof_of_Empty

/-! ## 5. Multi-Leaf Partition Coherence & Cross-Mode Non-Contradiction Capstones -/

theorem lock_partition_glued_model_sound :
    ∀ {md : Mode} (V : Type u) [SetTheory V] {n : Nat}
      {leafEnvs : Fin n → Env md} {X : Env md},
      PartitionSchedule n leafEnvs X →
      Nonempty (Model V X) :=
  @Ix.Kernel.partition_glued_model_sound

theorem lock_partition_no_proof_of_False :
    ∀ {md : Mode} (V : Type u) [SetTheory V] {n : Nat}
      {leafEnvs : Fin n → Env md} {X : Env md},
      PartitionSchedule n leafEnvs X →
      ∀ c ∈ X.consts, c.toConstantVal.type = .const falseName [] → False :=
  @Ix.Kernel.partition_no_proof_of_False

theorem lock_partition_no_proof_of_Empty :
    ∀ {md : Mode} (V : Type u) [SetTheory V] {n : Nat}
      {leafEnvs : Fin n → Env md} {X : Env md},
      PartitionSchedule n leafEnvs X →
      ∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False :=
  @Ix.Kernel.partition_no_proof_of_Empty

theorem lock_partition_leaf_no_proof_of_False :
    ∀ {md : Mode} (V : Type u) [SetTheory V] {n : Nat}
      {leafEnvs : Fin n → Env md} {X : Env md},
      PartitionSchedule n leafEnvs X →
      ∀ (k : Fin n) {name : Key md} {c : ConstantInfo md},
        (leafEnvs k).find? name = some c →
        c.toConstantVal.type = .const falseName [] →
        False :=
  @Ix.Kernel.partition_leaf_no_proof_of_False

theorem lock_partition_leaf_no_proof_of_Empty :
    ∀ {md : Mode} (V : Type u) [SetTheory V] {n : Nat}
      {leafEnvs : Fin n → Env md} {X : Env md},
      PartitionSchedule n leafEnvs X →
      ∀ (k : Fin n) {name : Key md} {c : ConstantInfo md},
        (leafEnvs k).find? name = some c →
        c.toConstantVal.type = .const emptyName [] →
        False :=
  @Ix.Kernel.partition_leaf_no_proof_of_Empty

theorem lock_nonContradiction :
    ∀ (V : Type u) [SetTheory V] {f : Mode.Id .source → Mode.Id .anon}
      {S : Mode.Id .source → Prop},
      InjOn f S →
      ∀ {evS : Evidences .source} {dsS : List (Declaration .source)} {envS : Env .source},
        Cached.AcceptsRef .verified evS dsS envS →
        evS.Good (KeyScope.ofId S) →
        (∀ d ∈ dsS, d.Good (KeyScope.ofId S)) →
        ∀ {evA : Evidences .anon} {front : List (Declaration .anon)}
          {usA usS : List (List (Declaration .anon))} {envA : Env .anon},
          Cached.AcceptsRef .verified evA (front ++ usA.flatten) envA →
          dsS.map (Declaration.mapKeys f) = front ++ usS.flatten →
          UnitsOk front usA →
          UnitsOk front usS →
          UnitsAgree usA usS →
          Closed (front ++ usA.flatten) →
          Closed (front ++ usS.flatten) →
          (∀ u ∈ usS, (∃ d ∈ u, ¬ d.NoOp) → u ∈ usA) →
          ∀ {kr : Key .source} {r : ConstantInfo .source},
            envS.find? kr = some r →
            kr.Good (KeyScope.ofId S) →
            ∀ {P : Expr .source},
              r.toConstantVal.type.IsNegationOf P →
              ∀ {kt : Key .anon} {t : ConstantInfo .anon},
                envA.find? kt = some t →
                t.toConstantVal.type = P.mapKeys f →
                False :=
  @Ix.Kernel.nonContradiction

/-! ## 6. Non-Vacuity / `no_model_of_false` Witness Over Locked Signatures -/

/-- Any environment containing a constant of literal type `False` is rejected by
`checkDecls`, witnessing that `Consistent` and `Model` are non-vacuous. -/
theorem lock_nonvacuous_no_false_checkDecls {md : Mode} (V : Type u) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md)
    (ci : ConstantInfo md) (hci : ci ∈ env.consts)
    (hty : ci.toConstantVal.type = .const falseName []) :
    Cached.checkDecls .verified ev ds ≠ .ok env :=
  fun h => lock_checkDecls_consistent V ev ds env h ci hci hty

/-- Any environment containing a constant of literal type `False` is rejected by
`checkDeclsTrieFinal`, witnessing non-vacuity of the circuit-kernel lock. -/
theorem lock_nonvacuous_no_false_checkDeclsTrieFinal {md : Mode} (V : Type u) [SetTheory V]
    (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md)) (ds : List (Declaration md)) (env : Env md)
    (ci : ConstantInfo md) (hci : ci ∈ env.consts)
    (hty : ci.toConstantVal.type = .const falseName []) :
    checkDeclsTrieFinal fuel pre ev planned ds ≠ .ok env :=
  fun h => lock_checkDeclsTrieFinal_no_proof_of_False V h ci hci hty

/-! ## 7. Spec-Layer Import Fence -/

#guard_msgs (drop info) in
run_cmd
  Ix.Kernel.Audit.checkImports #[`IxCK.Kernel.SetTheory.Core] #[`Init, `Std, `IxCK.Kernel.SetTheory]

#guard_msgs (drop info) in
run_cmd
  Ix.Kernel.Audit.checkImportsWith #[`IxCK.Kernel.Denotes]
    #[`Init, `Std, `IxCK.Kernel, `IxCK.Address.Core, `IxCK.Ixon.Types]
    { importers := #[`IxCK.Kernel.BasisGen], allowed := #[`Init, `Std, `Lean, `IxCK.Kernel] }
    #[`IxCK.Kernel.Admission, `IxCK.Kernel.Audit, `IxCK.Kernel.Model, `IxCK.Kernel.Verify.Cached]

/-! ## 8. Specification-Body Canonical SHA-256 Digest Lock (R31 Item 7) -/

/-- Specification definitions whose exact canonical kernel AST (`ClosureManifest.constBytes`,
including all inductive constructors) is pinned against silent semantic weakening. -/
private def pinnedSpecDigests : Array (Lean.Name × String) := #[
  (``Ix.Kernel.SetTheory, "64f1f403aeeeb702a6de556695b7a9f0c192fc2d2d03f078bb1a923d82c7a5a8"),
  (``Ix.Kernel.Denotes, "2eb7c894b5cc8bc5429b63b0d288abc7916efca7e0f0fe5d41744e9bdf0bafd3"),
  (``Ix.Kernel.Model, "bf83dabc14cd1efb8e84ae665d176161b2c19ad915999dd5be230398f8ee2f0a"),
  (``Ix.Kernel.Consistent, "c789eb80a7aaa034d681d6b2bbf65dcb1e0b2d4ae3697fd6bbdfe23753687075"),
  (``Ix.Kernel.IotaLaw, "0aecf20ad440de925bc61b15d193e6f6d0ede30f1ffa422c946fcc69f41b00b2"),
  (``Ix.Kernel.UnitLikeLaw, "fbc567cc8c5e4bfae8551a57c73add2f7dc9ceff3db834cbb9ec4bd9eabde94e"),
  (``Ix.Kernel.ProjLaw, "a72f5421f9e5490fedad1ab3ff5b35734836e38aad79bdc2bb93d93375969a60"),
  (``Ix.Kernel.ProjTypeLaw, "3cd9efbe8b7d7ab8c0ab12d1bf90d18601f4b6da301879c9f397647c5d29a6fc"),
  (``Ix.Kernel.EtaFnLaw, "45e31dbfc566d57f8ce686846008698e1c825df27c9d482bf9e29f38de3b0a57"),
  (``Ix.Kernel.NatLitLaw, "9df56c9ae8eb050ba6736b6d70cf1300dc8c3b765f25bb3cebeeda5a93e895a1"),
  (``Ix.Kernel.NatAddLaw, "dd28ede38b65e642df66bbf7d46047fd35f59888604e9382f2937f7e29c3c4e5"),
  (``Ix.Kernel.GradedLaw, "761156a4bc7bca3ec4ad2ae2d6e1a04c1f27c5a3b8eeea0000803475fb4bf713"),
  (``Ix.Kernel.Cached.StrongModel, "73b5226e28ef024eadbe86368cc177631354a584c3618f14e48e9f4441025059"),
  (``Ix.Kernel.Cached.ValueClauses, "08e10be852d82b9e286d3e65c0b4d2255b9e860f659054f68cf3f4e9c6d2d401"),
  (``Ix.Kernel.Admission.WithinBatch, "0ac05308f49149a7901e70a1560743bfe5126612ae36784f605cda12151b925d"),
  (``Ix.Kernel.Admission.UniqueKeys, "1dcb27680fd600ffa0f7338ac33ac89ed6db58a9a9b86333e8f20a332eecacf4"),
  (``Ix.Kernel.Admission.Authentic, "c21398381b3364409d6d74e81ebad69c861aa05bdd7ea56e61f3294d5cdbdba2"),
  (``Ix.Kernel.Admission.Hashed, "c1f714916516d8ef2f71ddcceb2cd95f52cf8c0aa8dc3abc6d47ffc75dd9ac52"),
  (``Ix.Kernel.Admission.BindingAdmitted, "86f450bda070d8adb8d980d1b6032faa9eeee45ac30fc0b26eafb900d96d0ff7"),
  (``Ix.Kernel.Admission.RecordsRead, "6730225e952777827055d9c3da9d590d1393eb476ff4e9ee0d47796ea8d1b668")
]

open Lean Elab Command in
private def checkPinnedSpecDigests : CommandElabM Unit := do
  let env ← getEnv
  let mut mismatches : Array String := #[]
  for (name, expected) in pinnedSpecDigests do
    let some ci := env.find? name
      | throwError "StatementLock: missing specification declaration {name}"
    let mut parts : Array ByteArray := #[]
    match Ix.Kernel.Audit.ClosureManifest.constBytes ci with
    | .error e => throwError "StatementLock: failed to serialize {name}: {e}"
    | .ok bs => parts := parts.push bs
    if let .inductInfo iv := ci then
      for ctorName in iv.ctors do
        let some cci := env.find? ctorName
          | throwError "StatementLock: missing constructor {ctorName} of {name}"
        match Ix.Kernel.Audit.ClosureManifest.constBytes cci with
        | .error e => throwError "StatementLock: failed to serialize {ctorName}: {e}"
        | .ok bs => parts := parts.push bs
    let mut combined := ByteArray.empty
    for p in parts do
      combined := combined.append p
    let actual := Ix.Kernel.Audit.ClosureManifest.sha256Hex combined
    if actual != expected then
      mismatches := mismatches.push s!"  (``{name}, \"{actual}\"),  -- expected {expected}"
  unless mismatches.isEmpty do
    throwError m!"StatementLock: specification definition digest mismatch ({mismatches.size}):\n{"\n".intercalate mismatches.toList}"

run_cmd checkPinnedSpecDigests

/-! ## 9. Exact Axiom Boundaries (`[propext, Classical.choice, Quot.sound]`)

Reuses a single `Ix.Kernel.Audit.Cache` across all 70 locked capstones via
`collectCached` so every root's exact axiom set is verified afresh against
`[propext, Classical.choice, Quot.sound]` in a few seconds instead of 70 cold
traversals. -/

private def lockedCapstoneNames : Array Lean.Name := #[
  ``lock_model_exists_cfg,
  ``lock_model_exists,
  ``lock_model_exists_of_no_user_axioms_cfg,
  ``lock_model_exists_of_no_user_axioms,
  ``lock_checkDecls_consistent,
  ``lock_checkBytes_has_model,
  ``lock_checkBytesWith_has_model,
  ``lock_checkBytes_has_model_values,
  ``lock_checkBytes_consistent,
  ``lock_checkBytes_no_empty_type,
  ``lock_checkBytes_no_proof_of_False,
  ``lock_checkBytes_no_False_theorem,
  ``lock_checkBytes_no_proof_of_Empty,
  ``lock_checkBytes_no_Empty_theorem,
  ``lock_checkBytesStrict_has_model,
  ``lock_checkBytesStrict_consistent,
  ``lock_checkBytesStrict_no_proof_of_False,
  ``lock_checkBytesStrict_no_proof_of_Empty,
  ``lock_checkBytesTiered_has_model,
  ``lock_checkBytesUnder_has_model_of_nil,
  ``lock_checkDeclsTrieFinal_model,
  ``lock_checkDeclsTrieFinal_strongModel,
  ``lock_checkDeclsTrieFinal_model_values,
  ``lock_checkDeclsTrieFinal_no_proof_of_False,
  ``lock_checkDeclsTrieFinal_no_proof_of_Empty,
  ``lock_checkBytesFinal_has_model,
  ``lock_checkBytesFinal_strongModel,
  ``lock_checkBytesFinal_has_model_values,
  ``lock_checkBytesFinal_no_proof_of_False,
  ``lock_checkBytesFinal_no_proof_of_Empty,
  ``lock_checkBytesNative_strongModel,
  ``lock_checkBytesNative_has_model,
  ``lock_checkBytesNative_model_values,
  ``lock_checkBytesNative_no_proof_of_False,
  ``lock_checkBytesNative_no_proof_of_Empty,
  ``lock_checkBytesNativeSeq_strongModel,
  ``lock_checkBytesNativeSeq_has_model,
  ``lock_checkBytesNativeSeq_model_values,
  ``lock_checkBytesNativeSeq_no_proof_of_False,
  ``lock_checkBytesNativeSeq_no_proof_of_Empty,
  ``lock_nativeABI_strongModel,
  ``lock_nativeABI_model_values,
  ``lock_nativeABI_no_proof_of_False,
  ``lock_nativeABI_no_proof_of_Empty,
  ``lock_nativeABI_strongModel_selftest_witness,
  ``lock_nativeABICached_strongModel,
  ``lock_nativeABICached_model_values,
  ``lock_nativeABICached_no_proof_of_False,
  ``lock_nativeABICached_no_proof_of_Empty,
  ``lock_nativeABI_of_tasksAccepted,
  ``lock_checkDeclsSilent_strongModel,
  ``lock_checkDeclsSilent_model_values,
  ``lock_checkDeclsSilent_no_proof_of_False,
  ``lock_checkDeclsSilent_no_proof_of_Empty,
  ``lock_checkDeclsIndexed_strongModel,
  ``lock_checkDeclsIndexed_model_values,
  ``lock_checkDeclsIndexed_no_proof_of_False,
  ``lock_checkDeclsIndexed_no_proof_of_Empty,
  ``lock_checkDeclsTrie_strongModel,
  ``lock_checkDeclsTrie_model_values,
  ``lock_checkDeclsTrie_no_proof_of_False,
  ``lock_checkDeclsTrie_no_proof_of_Empty,
  ``lock_partition_glued_model_sound,
  ``lock_partition_no_proof_of_False,
  ``lock_partition_no_proof_of_Empty,
  ``lock_partition_leaf_no_proof_of_False,
  ``lock_partition_leaf_no_proof_of_Empty,
  ``lock_nonContradiction,
  ``lock_nonvacuous_no_false_checkDecls,
  ``lock_nonvacuous_no_false_checkDeclsTrieFinal
]

open Lean Elab Command in
private def checkLockedCapstoneAxioms : CommandElabM Unit := do
  let env ← getEnv
  let expected := Ix.Kernel.Audit.logicalAxioms.qsort Lean.Name.lt
  let mut cache : Ix.Kernel.Audit.Cache := {}
  for root in lockedCapstoneNames do
    unless env.contains root do
      throwError m!"StatementLock: required locked capstone missing: {root}"
    let (state, cache') ← match Ix.Kernel.Audit.collectCached env root cache with
      | .ok r => pure r
      | .error e => throwError m!"StatementLock: axiom traversal error on {root}: {e}"
    cache := cache'
    let actual := state.axioms.qsort Lean.Name.lt
    unless actual == expected do
      let missing := expected.filter (!actual.contains ·)
      let additional := actual.filter (!expected.contains ·)
      throwError m!"StatementLock: axiom boundary changed for {root}\n\
        expected but absent: {missing}\nactual but unlisted: {additional}"

run_cmd checkLockedCapstoneAxioms

end Ix.Kernel.Audit.StatementLock
