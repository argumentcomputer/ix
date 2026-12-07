import IxCK.Kernel.Admission
import IxCK.Kernel.Denotes
import IxCK.Ixon.Bounded.Size
import IxCK.Ixon.Verify.Canonical
import IxCK.Kernel.Ixon.ReaderSpec
import IxCK.Kernel.Ixon.Installed
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Verify.Cached.StreamConsts
import IxCK.Kernel.Verify.Cached.Reference

/-!
# IxCK Main Theorems — Certified Ixon Byte Entry (`Ix.Kernel.Admission.checkBytes`)

This module collects the public specification predicates and main theorems of
IxCK's certified byte entry `Ix.Kernel.Admission.checkBytes` (from `docs/kernel.md`),
with all proof bodies replaced by `sorry`.

## Pipeline (`IxCK/Kernel/Admission.lean`)
```
preflight → uniqueKeys → authenticate hash → admitBinding hash
          → decodeWithin limits → readStream (Ixon reader + evidenceOf)
          → preparePrelude → Ix.Kernel.Cached.checkDecls .verified ev
```

## Key definitions to jump to
* `Ix.Kernel.Admission.checkBytes` & `checkBytesStrict` (`IxCK/Kernel/Admission.lean`)
* `Ix.Kernel.Admission.preflight`, `uniqueKeys`, `authenticate`, `decodeRecords`, `decodeWithin` (`IxCK/Kernel/Admission/Bytes.lean`)
* `Ix.Kernel.Admission.admitBinding`, `Ix.Kernel.RoleTable` (`IxCK/Kernel/Admission.lean`, `IxCK/Kernel/Ixon/RoleTable.lean`)
* `Ix.Kernel.Reader.readRecords` & `StreamRead` / `SingletonRead` (`IxCK/Kernel/Ixon/Reader.lean`, `IxCK/Kernel/Ixon/ReaderSpec.lean`)
* `Ix.Kernel.SetTheory`, `Ix.Kernel.Denotes`, `Ix.Kernel.Model` (`IxCK/Kernel/SetTheory/Core.lean`, `IxCK/Kernel/Denotes.lean`)

Original proof files in `ix`:
* `IxCK/Kernel/Admission/Bytes/Theorems.lean`
* `IxCK/Kernel/Admission/Theorems.lean`
* `IxCK/Kernel/Admission/Reference.lean`
* `IxCK/Kernel/Admission/UserAxioms.lean`
* `IxCK/Kernel/Admission/UserAxioms/Model.lean`
-/

namespace Ix.Kernel.Admission

open Ixon
open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader
open Ix.Kernel.Cached (declSkel)

universe u v w

/-! ## Specification predicates for byte admission, role binding, and fidelity -/

/-- Batch limits concern the supplied payloads, including literal blobs.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
def WithinBatch (limits : Limits) (records : Records) (blobs : Ingress.Blobs) : Prop :=
  records.length ≤ limits.maxRecords ∧ blobs.length ≤ limits.maxBlobs ∧
    payloadBytes records + payloadBytes blobs ≤ limits.maxTotalBytes

/-- Each record address and each blob address of a batch occurs once.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
def UniqueKeys (records : Records) (blobs : Ingress.Blobs) : Prop :=
  (records.map Prod.fst).Nodup ∧ (blobs.map Prod.fst).Nodup

/-- Every record and every blob of a batch is stored under `hash` of its bytes,
exactly as supplied.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
def Authentic (hash : ByteArray → Address) (records : Records) (blobs : Ingress.Blobs) : Prop :=
  (∀ entry ∈ records, entry.1 = hash entry.2) ∧ ∀ entry ∈ blobs, entry.1 = hash entry.2

/-- An exact ordered reading of record bytes: keys are unchanged and each
payload satisfies `Ixon.Verify.Canonical.Reads` within the per-record limits.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
inductive RecordsRead (limits : Limits) : Records → Ingress.Constants → Prop where
  | nil : RecordsRead limits [] []
  | cons {address : Address} {bytes : ByteArray} {constant : Constant}
      {rest : Records} {constants : Ingress.Constants}
      (reads : Ixon.Verify.Canonical.Reads limits.maxRecordBytes limits.maxRecordUnivNodes bytes constant)
      (tail : RecordsRead limits rest constants) :
      RecordsRead limits ((address, bytes) :: rest) ((address, constant) :: constants)

/-- Every decoded record is stored under `hash` of its canonical encoding.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
def Hashed (hash : ByteArray → Address) (constants : Ingress.Constants) : Prop :=
  ∀ entry ∈ constants, entry.1 = hash (serConstant entry.2)

/-- Structural units in the decoded records, plus expanded universe nodes.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
def resourceUnits (constants : Ingress.Constants) : Nat :=
  (constants.map (fun pair => pair.2.resourceSize + Bounded.univNodes pair.2.univs)).sum

/-- **Within the depth limit**: the stored-nesting scan of `records` and the
expanded-depth check of their reading `constants` pass.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
def DepthsWithin (limits : Limits) (records : Records) (constants : Ingress.Constants) : Prop :=
  scanDepths limits records = .ok () ∧ expandedDepths limits constants = .ok ()

/-- **An admitted role table**: its section is stored under `hash` of its bytes,
the bytes are the canonical encoding of `t`, and `t` is well formed.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
structure BindingAdmitted (hash : ByteArray → Address) (b : Binding)
    (t : Ix.Kernel.RoleTable) : Prop where
  authentic : hash b.bytes = b.address
  canonical : t.wireWF = true ∧ t.toBytes = b.bytes
  wellFormed : t.check = .ok ()

/-- **What an accepted check of decoded records installs**: the reader's output
`decls` is a record-by-record reading (`StreamRead`) of `constants` under `t`,
the verified fold accepted `decls` behind `pre` at `evidenceOf`, and no two
records share an address.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
structure Installed (hash : ByteArray → Address) (t : Ix.Kernel.RoleTable) (pre : Prelude .anon)
    (constants : List (Address × Ixon.Constant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint) (env : Ix.Kernel.Env .anon) : Prop where
  reading : ∃ decls st' cfg, StreamRead (streamContext hash t pre constants blobs hint) pre.state constants st' decls ∧
    Ix.Kernel.Cached.checkDecls .verified (evidenceOf (streamContext hash t pre constants blobs hint) st' t)
      (Ix.Kernel.Frontend.preparePrelude pre.ix decls) cfg = .ok env
  keys : (constants.map Prod.fst).Nodup

/-! ## Headline soundness & consistency theorems (`checkBytes`) -/

/-- **Model existence for `checkBytes`**: every environment `checkBytes` accepts,
at any content hash `hash` and any role table `binding`, has a 14-law
set-theoretic model `Ix.Kernel.Model V env` in every `SetTheory V`.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_has_model (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {binding : Binding} {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- **Model existence with definition values**: the model can be chosen so that
every stored definition's value denotes the constant.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_has_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ∀ cv value hint', Ix.Kernel.ConstantInfo.defnInfo cv value hint' ∈ env.consts →
      ∀ φ ρ, Ix.Kernel.Denotes M.cval env φ ρ value (M.cval cv.name φ) :=
  sorry

/-- **Model existence with full `ValueClauses`**: definitions denote their
values, and stored constants read only their own level parameters.
(Source: `IxCK/Kernel/Admission/Reference.lean`) -/
theorem checkBytes_model_values (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∃ M : Ix.Kernel.Model V env, Ix.Kernel.Cached.ValueClauses M :=
  sorry

/-- **No proof of `False`** (at `False`'s role key, for every hash and role
table): no constant of an accepted environment has type `.const (roleKey .false) []`.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_no_proof_of_False (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) [] → False :=
  sorry

/-- **No accepted theorem of `False`, at the records**: no theorem record of
accepted bytes has a type that reads as `False`'s role key.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_no_False_theorem (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env)
    {t : Ix.Kernel.RoleTable} {pre : Prelude .anon}
    (ht : admitBinding hash binding = .ok t) (hpre : preludeFor t = .ok pre)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant} {d : Ixon.Definition}
    (hmem : (owner, c) ∈ constants) (hc : c.info = .defn d) (hk : d.kind = .thm)
    (hty : (definitionReader (streamContext hash t pre constants blobs hint) owner c d).read d.typ =
      .ok (.const (Ix.Kernel.roleKey .false) [])) : False :=
  sorry

/-- **Syntactic no-False theorem**: a theorem record whose type is a bare
reference `.ref i #[]` to the constant keyed as `False` is never accepted.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytesWith_no_False_reference (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding}
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon} (h : checkBytesWith hash binding pre limits records blobs hint = .ok env)
    {t : Ix.Kernel.RoleTable} (ht : admitBinding hash binding = .ok t)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant} {d : Ixon.Definition}
    (hmem : (owner, c) ∈ constants) (hc : c.info = .defn d) (hk : d.kind = .thm)
    {i : UInt64} {a : Address}
    (hty : d.typ = .ref i #[]) (href : c.refs[i.toNat]? = some a)
    (hfalse : (streamContext hash t pre constants blobs hint).keyAt a = .ok (Ix.Kernel.roleKey .false)) :
    False :=
  sorry

/-! ## Authentication, role binding, fidelity, resources, and reference refinement -/

/-- **Fidelity**: accepted bytes satisfy batch limits, key uniqueness, hash
authentication, role-table admission, canonical decoding (`RecordsRead`,
`Hashed`), and full installation (`Installed`) behind the committed prelude.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_reading {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∃ t pre, admitBinding hash binding = .ok t ∧ preludeFor t = .ok pre ∧
      WithinBatch limits records blobs ∧ UniqueKeys records blobs ∧ Authentic hash records blobs ∧
        ∃ constants, BindingAdmitted hash binding t ∧ RecordsRead limits records constants ∧
          Hashed hash constants ∧ Installed hash t pre constants blobs hint env :=
  sorry

/-- **Authentication**: every record, every blob, and the role table's binding
section are stored under `hash` of their exact supplied bytes.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_authentic {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    Authentic hash records blobs ∧ hash binding.bytes = binding.address :=
  sorry

/-- **The role table**: accepted bytes came with an admitted, authentic,
canonical, well-formed role table.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_binding {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∃ t, BindingAdmitted hash binding t :=
  sorry

/-- **Resources**: the byte limits checked before decoding bound the entire
decoded representation (structural units + expanded universe nodes).
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_resources {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∃ constants, RecordsRead limits records constants ∧
      resourceUnits constants ≤ 2 * limits.maxTotalBytes + limits.maxRecords * limits.maxRecordUnivNodes :=
  sorry

/-- **Per-record type fidelity**: every singleton record (definition, theorem,
opaque, axiom, or quotient) of accepted bytes reads (`SingletonRead`) to a
declaration whose declared constant (`Declaration.Declares`) is stored in `env`
under its own name, with its own level parameters, and with `AnnotOf` of its
declared type.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytes_consts (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env)
    {t : Ix.Kernel.RoleTable} {pre : Prelude .anon}
    (ht : admitBinding hash binding = .ok t) (hpre : preludeFor t = .ok pre)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant}
    (hmem : (owner, c) ∈ constants) (hs : isSingleton c.info = true) :
    ∃ st decl, SingletonRead (streamContext hash t pre constants blobs hint) st owner c decl ∧
      ∀ cv, Ix.Kernel.Cached.Declaration.Declares decl cv →
        ∃ ci, env.find? cv.name = some ci ∧
          ci.toConstantVal.levelParams = cv.levelParams ∧
          Ix.Kernel.AnnotOf cv.type ci.toConstantVal.type :=
  sorry

/-- **Reference refinement**: an accept of `checkBytes` is a reference accept
(`AcceptsRef`: pure fueled fold at some fuel) of the reader's declarations
behind the prelude.
(Source: `IxCK/Kernel/Admission/Reference.lean`) -/
theorem checkBytes_refines_ref (V : Type u) [Ix.Kernel.SetTheory V]
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits}
    {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs hint = .ok env) :
    ∃ t pre constants, admitBinding hash binding = .ok t ∧ preludeFor t = .ok pre ∧
      RecordsRead limits records constants ∧
      ∃ decls st', StreamRead (streamContext hash t pre constants blobs hint) pre.state constants st' decls ∧
        Ix.Kernel.Cached.AcceptsRef .verified (evidenceOf (streamContext hash t pre constants blobs hint) st' t)
          (Ix.Kernel.Frontend.preparePrelude pre.ix decls).toList env :=
  sorry

/-! ## Strict admission (`checkBytesStrict`) -/

/-- **An accept of `checkBytesStrict` is an accept of `checkBytes`.**
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytesStrict_checkBytes {pins : RolePins} {hash : ByteArray → Address}
    {binding : Binding} {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytesStrict pins hash binding limits records blobs hint = .ok env) :
    checkBytes hash binding limits records blobs hint = .ok env :=
  sorry

/-- **What `checkBytesStrict` adds**: per-record universe-parameter bound
(`maxRecordLevelParams = 1024`) and, under `.committed`, pinned roles matching
the committed default table (`RoleTable.PinnedTo`).
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytesStrict_strict {pins : RolePins} {hash : ByteArray → Address}
    {binding : Binding} {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytesStrict pins hash binding limits records blobs hint = .ok env) :
    ∃ t constants, BindingAdmitted hash binding t ∧ RecordsRead limits records constants ∧
      (∀ e ∈ constants, levelCount e.2.info ≤ maxRecordLevelParams) ∧
      (pins = .committed → ∃ d, defaultTable = .ok d ∧ t.PinnedTo d) :=
  sorry

/-- **Model existence for `checkBytesStrict`.**
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytesStrict_has_model (V : Type v) [Ix.Kernel.SetTheory V] {pins : RolePins}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesStrict pins hash binding limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- **What `checkBytesStrict .trustAnchors` adds**: pins `True` and `True.intro`
while allowing custom literal-support bindings.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytesStrict_trustAnchors {hash : ByteArray → Address}
    {binding : Binding} {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytesStrict .trustAnchors hash binding limits records blobs hint = .ok env) :
    ∃ t constants, BindingAdmitted hash binding t ∧ RecordsRead limits records constants ∧
      (∀ e ∈ constants, levelCount e.2.info ≤ maxRecordLevelParams) ∧
      ∃ d, defaultTable = .ok d ∧ t.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d :=
  sorry

/-- **Per-record type fidelity for `checkBytesStrict`.**
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytesStrict_consts (V : Type v) [Ix.Kernel.SetTheory V] {pins : RolePins}
    {hash : ByteArray → Address} {binding : Binding} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon}
    (h : checkBytesStrict pins hash binding limits records blobs hint = .ok env)
    {t : Ix.Kernel.RoleTable} {pre : Prelude .anon}
    (ht : admitBinding hash binding = .ok t) (hpre : preludeFor t = .ok pre)
    {constants : List (Address × Ixon.Constant)} (reading : RecordsRead limits records constants)
    {owner : Address} {c : Ixon.Constant}
    (hmem : (owner, c) ∈ constants) (hs : isSingleton c.info = true) :
    ∃ st decl, SingletonRead (streamContext hash t pre constants blobs hint) st owner c decl ∧
      ∀ cv, Ix.Kernel.Cached.Declaration.Declares decl cv →
        ∃ ci, env.find? cv.name = some ci ∧
          ci.toConstantVal.levelParams = cv.levelParams ∧
          Ix.Kernel.AnnotOf cv.type ci.toConstantVal.type :=
  sorry

/-! ## Exact stage characterizations (byte stage & role table) -/

/-- Exact characterization of `preflight`.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
theorem preflight_ok_iff (limits : Limits) (records : Records) (blobs : Ingress.Blobs) :
    preflight limits records blobs = .ok () ↔ WithinBatch limits records blobs :=
  sorry

/-- Exact characterization of `uniqueKeys`.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
theorem uniqueKeys_ok_iff (records : Records) (blobs : Ingress.Blobs) :
    uniqueKeys records blobs = .ok () ↔ UniqueKeys records blobs :=
  sorry

/-- Exact characterization of `authenticate`.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
theorem authenticate_ok_iff (hash : ByteArray → Address) (records : Records) (blobs : Ingress.Blobs) :
    authenticate hash records blobs = .ok () ↔ Authentic hash records blobs :=
  sorry

/-- Exact characterization of `admitBinding`.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem admitBinding_ok_iff (hash : ByteArray → Address) (b : Binding)
    (t : Ix.Kernel.RoleTable) : admitBinding hash b = .ok t ↔ BindingAdmitted hash b t :=
  sorry

/-- Exact characterization of `decodeRecords`.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
theorem decodeRecords_ok_iff (limits : Limits) (records : Records) (constants : Ingress.Constants) :
    decodeRecords limits records = .ok constants ↔ RecordsRead limits records constants :=
  sorry

/-- Exact characterization of `decodeWithin`.
(Source: `IxCK/Kernel/Admission/Bytes/Theorems.lean`) -/
theorem decodeWithin_ok_iff (limits : Limits) (records : Records) (constants : Ingress.Constants) :
    decodeWithin limits records = .ok constants ↔
      RecordsRead limits records constants ∧ DepthsWithin limits records constants :=
  sorry

/-! ## Explicit-prelude, decoded-record, and user-axiom-policy variants -/

/-- Model existence for `checkBytesWith` (any hash, role table, and prelude).
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkBytesWith_has_model (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytesWith hash binding pre limits records blobs hint = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- Model existence for `checkConstantsWith` (over decoded records).
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkConstantsWith_has_model (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {t : Ix.Kernel.RoleTable} {pre : Prelude .anon} {constants : List (Address × Ixon.Constant)}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {cfg : Ix.Kernel.Cached.FoldConfig} {env : Ix.Kernel.Env .anon}
    (h : checkConstantsWith hash t pre constants blobs hint cfg = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- Model existence for `checkConstants` (over decoded records, committed prelude).
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkConstants_has_model (V : Type u) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {t : Ix.Kernel.RoleTable} {constants : List (Address × Ixon.Constant)}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {cfg : Ix.Kernel.Cached.FoldConfig} {env : Ix.Kernel.Env .anon}
    (h : checkConstants hash t constants blobs hint cfg = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- Model existence for `checkConstantsAt` (admits role table, then checks decoded records).
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem checkConstantsAt_has_model (V : Type w) [Ix.Kernel.SetTheory V] {hash : ByteArray → Address}
    {binding : Binding} {constants : List (Address × Ixon.Constant)} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {cfg : Ix.Kernel.Cached.FoldConfig} {env : Ix.Kernel.Env .anon}
    (h : checkConstantsAt hash binding constants blobs hint cfg = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

/-- Skeleton fidelity off `Installed`.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem Installed.skels {hash : ByteArray → Address} {t : Ix.Kernel.RoleTable} {pre : Prelude .anon}
    {constants : List (Address × Ixon.Constant)} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : Installed hash t pre constants blobs hint env) :
    ∃ decls st', StreamRead (streamContext hash t pre constants blobs hint) pre.state constants st' decls ∧
      Ix.Kernel.Cached.envSkels env =
        Ix.Kernel.Cached.streamSkels (Ix.Kernel.Frontend.preparePrelude pre.ix decls).toList :=
  sorry

/-- Per-record singleton fidelity off `Installed`.
(Source: `IxCK/Kernel/Admission/Theorems.lean`) -/
theorem Installed.singleton {hash : ByteArray → Address} {t : Ix.Kernel.RoleTable} {pre : Prelude .anon}
    {constants : List (Address × Ixon.Constant)} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : Installed hash t pre constants blobs hint env) {owner : Address} {c : Ixon.Constant}
    (hmem : (owner, c) ∈ constants) (hs : isSingleton c.info = true) :
    ∃ st decl ev ds cfg, SingletonRead (streamContext hash t pre constants blobs hint) st owner c decl ∧
      decl ∈ ds ∧ Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok env ∧
      ∀ s, declSkel decl = some s → ∃ ci ∈ env.consts, Ix.Kernel.Cached.ciSkel ci = s :=
  sorry

/-- **At `.strict`, `checkBytesUnder` is `checkBytesWith`.**
(Source: `IxCK/Kernel/Admission/UserAxioms.lean`) -/
theorem checkBytesUnder_strict (hash : ByteArray → Address) (binding : Binding) (pre : Prelude .anon)
    (limits : Limits) (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint) :
    Prod.fst <$> checkBytesUnder .strict hash binding pre limits records blobs hint =
      checkBytesWith hash binding pre limits records blobs hint :=
  sorry

/-- **T1 over record bytes**: an accept under any axiom policy that lists no
user axioms is `checkBytesWith`'s accept, with the same environment.
(Source: `IxCK/Kernel/Admission/UserAxioms.lean`) -/
theorem checkBytesUnder_strict_of_nil {policy : Ix.Kernel.Cached.AxiomPolicy}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytesUnder policy hash binding pre limits records blobs hint = .ok (env, [])) :
    checkBytesWith hash binding pre limits records blobs hint = .ok env :=
  sorry

/-- **Model existence without user axioms**: an accept of `checkBytesUnder`
listing no user axioms has a model in every set theory.
(Source: `IxCK/Kernel/Admission/UserAxioms/Model.lean`) -/
theorem checkBytesUnder_has_model_of_nil (V : Type u) [Ix.Kernel.SetTheory V]
    {policy : Ix.Kernel.Cached.AxiomPolicy}
    {hash : ByteArray → Address} {binding : Binding} {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option Ix.Kernel.ReducibilityHint} {env : Ix.Kernel.Env .anon}
    (h : checkBytesUnder policy hash binding pre limits records blobs hint = .ok (env, [])) :
    Nonempty (Ix.Kernel.Model V env) :=
  sorry

end Ix.Kernel.Admission
