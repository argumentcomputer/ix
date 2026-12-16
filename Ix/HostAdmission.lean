module

public import Ix.HostAdmission.Codec
public import Ix.HostAdmission.Merkle
public import Ix.RoleBinding.ArtifactTiered
public import Ix.SpecDigest

/-! # Host Artifact Admission Statements (`Ix.HostAdmission`)

Host commitments (`IXHC` v1 and v2) to actual whole-artifact admission by `ixck check` /
`ixck verify-host` (deprecated aliases `ix check-lean` / `ix verify-host`). A parsed statement
is never trusted evidence: verification replays fresh admission on the complete artifact and
checks exact byte/commitment equality. There is no Source-value or `CompileCorrect` constructor.

### Role Pinning & Admission Policy
* Only complete bound whole-artifact checks issue host statements (selected, capped,
  `--allow-declined`, unresolved thin bundles, and external artifact assumptions are refused).
* The host verifies the artifact prelude against committed addresses/records
  (`Ix.RoleBinding.Artifact.checkPreludePinned`).
* Moving `True` or `True.intro` off the default role table is always refused (exit 3). Moving
  literal-support roles (e.g. `String.ofList`) is refused unless `--allow-custom-literal-support`
  (`RolePins.trustAnchors`) is explicitly passed, which warns and requires pinning the binding.
* Logical admission yields a standard-three set-theoretic model; tiered admission additionally
  certifies opaque-tier typing (unsafe tier axioms carry no logical model; tier axioms or a
  tiered `main` exit 9 while still allowing receipt issuance/replay).

### Canonical `IXHC` Wire Format
* **v1 (`IXHC`, `0x01`, object format `0x04`):** `kind` (`00` logical, `01` tiered), `policy`
  (`00` no external assumptions), three 32-byte digests (`hostSpecDigest`, `bindingHash`,
  `contentRoot`), optional `main` (`00` / `01 || addr32`), and for tiered kind optional
  `logicalRoot` and `tierRoot`. Roots use canonical Merkle trees (byte-lexical sort/dedup,
  BLAKE3 leaf `0x00`, node `0x01`, 32 zero bytes odd pad).
* **v2 (`IXHC`, `0x02`):** prepends `pinMode` (`00` committed pins, `01` trust anchors),
  32-byte checker executable BLAKE3 (`IO.appPath`) and default role table digest, seven u64 LE
  limits (records, blobs, total bytes, record bytes, univ nodes, depth, level budget), optional
  worker count, `main` partition (`00` absent, `01` logical, `02` tier), followed by the full v1
  statement. V2 additionally checks complete canonical binder/mode bytes and recomputes sharing
  under the frozen K16 rule (`sharing-k16-greedy-v1`), refusing altered layouts (exit 3).
* Replay (`ixck verify-host <addr> <env.ixe> [--v2] [--statement-file ...]`) never adopts limits
  or custom literal support from a receipt; mismatched build/policy/version exits 3.
* Audited in `Ix/HostAdmission/Audit.lean` alongside `Ix.SpecDigest.Audit`. -/

@[expose] public section

namespace Ix.HostAdmission

open Ix.RoleBinding

inductive Error where
  | encoding (message : String)
  | preparation (error : Artifact.Error)
  | tiered (error : Artifact.TierError)
  | identity (message : String)
  deriving Inhabited

instance : ToString Error where
  toString
    | .encoding e | .identity e => e
    | .preparation e => toString e
    | .tiered e => toString e

inductive Run (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits) where
  | logical (receipt : Artifact.Receipt artifact limits)
  | tiered (receipt : Artifact.TierReceipt artifact limits)

def Run.prepared : Run artifact limits → Artifact.Prepared
  | .logical receipt => receipt.prepared
  | .tiered receipt => receipt.prepared

def Run.logicalEnv : Run artifact limits → Ix.Kernel.Env .anon
  | .logical receipt => receipt.target
  | .tiered receipt => receipt.logical

def Run.typed : Run artifact limits → List (Ix.Kernel.Tier.TierConst .anon)
  | .logical _ => []
  | .tiered receipt => receipt.tier

def MainMember (main : Option Address) (addresses : List Address) : Prop :=
  match main with | none => True | some address => address ∈ addresses

instance (main : Option Address) (addresses : List Address) : Decidable (MainMember main addresses) := by
  cases main <;> unfold MainMember <;> infer_instance

def KindAgreement (limits : Ix.Kernel.Admission.Limits) (records : Ix.Kernel.Admission.Records)
    (kind : Kind) : Prop :=
  ∃ constants, Ix.Kernel.Admission.decodeRecords limits records = .ok constants ∧
    constants.map (·.1) = records.map (·.1) ∧
    match kind with
    | .logical => constants.any (fun (_, c) => Ix.Kernel.Admission.isTierInfo c.info) = false
    | .tiered logicalRoot tierRoot =>
      constants.any (fun (_, c) => Ix.Kernel.Admission.isTierInfo c.info) = true ∧
      Merkle.root ((Ix.Kernel.Admission.partitionTier constants).1.map (·.1)).toArray = .ok logicalRoot ∧
      Merkle.root ((Ix.Kernel.Admission.partitionTier constants).2.map fun (_, a, _) => a) = .ok tierRoot

structure Facts (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (run : Run artifact limits) (kind : Kind) (spec root : Address) : Prop where
  closed : artifact.assumptions.isEmpty = true
  mainMember : MainMember artifact.main (run.prepared.records.map (·.1))
  currentSpec : Ix.SpecDigest.specDigest = .ok spec
  contentRoot : Merkle.root (run.prepared.records.map (·.1)).toArray = .ok (some root)
  kindAgreement : KindAgreement limits run.prepared.records kind

structure Components (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (run : Run artifact limits) where
  kind : Kind
  spec : Address
  root : Address
  facts : Facts artifact limits run kind spec root

def require (condition : Prop) [Decidable condition] (message : String) :
    Except Error (PLift condition) :=
  if proved : condition then .ok ⟨proved⟩ else .error (.identity message)

def unique (addresses : List Address) : Except Error (Std.HashSet Address) := do
  let mut seen := {}
  for address in addresses do
    unless address.hash.size == 32 do throw (.identity "host statement: prepared address width is not 32 bytes")
    if seen.contains address then throw (.identity "host statement: duplicate prepared address")
    seen := seen.insert address
  return seen

/-- All fields are derived from the complete actual receipt input, rather than
an independently proposed table, subject, main, or success flag. -/
def componentsOf (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (run : Run artifact limits) : Except Error (Components artifact limits run) := do
  let ⟨closed⟩ ← require (artifact.assumptions.isEmpty = true)
    "host statement: external artifact assumptions are unsupported"
  let p := run.prepared
  let addresses := p.records.map (·.1)
  let all ← unique addresses
  for main in artifact.main do
    unless main.hash.size == 32 do throw (.identity "host statement: main address width is not 32 bytes")
  let ⟨member⟩ ← require (MainMember artifact.main addresses)
    "host statement: main is not an actual input record"
  match rootEq : Merkle.root addresses.toArray with
  | .error e => throw (.encoding e)
  | .ok none => throw (.identity "host statement: no content root for an empty input")
  | .ok (some root) =>
    match specEq : Ix.SpecDigest.specDigest with
    | .error e => throw (.encoding e)
    | .ok spec =>
      match decodedPar : Artifact.decodeRecordsPar limits p.records with
      | .error e => throw (.preparation (.bytes e))
      | .ok constants =>
        have decoded : Ix.Kernel.Admission.decodeRecords limits p.records = .ok constants := by
          rw [← Artifact.decodeRecordsPar_eq]; exact decodedPar
        let ⟨keys⟩ ← require (constants.map (·.1) = addresses)
          "host statement: decoded records changed input coverage"
        let hasTier := constants.any fun (_, c) => Ix.Kernel.Admission.isTierInfo c.info
        let ⟨kind, kindAgreement⟩ : { k // KindAgreement limits p.records k } ← match run with
          | .logical _ => do
            if tier : hasTier = false then
              pure ⟨.logical, constants, decoded, keys, tier⟩
            else throw (.identity "host statement: logical mode has tier input")
          | .tiered _ => do
            let ⟨tier⟩ ← require (hasTier = true) "host statement: tier mode has no tier input"
            let parts := Ix.Kernel.Admission.partitionTier constants
            let logical := parts.1.map (·.1)
            let typed := parts.2.map fun (_, a, _) => a
            let partition ← unique (logical ++ typed.toList)
            unless partition.size == all.size && addresses.all partition.contains do
              throw (.identity "host statement: partition does not cover the complete input")
            match left : Merkle.root logical.toArray, right : Merkle.root typed with
            | .error e, _ | _, .error e => throw (.encoding e)
            | .ok l, .ok t => pure ⟨.tiered l t, constants, decoded, keys, tier, left, right⟩
        return { kind, spec, root, facts := ⟨closed, member, specEq, rootEq, kindAgreement⟩ }

def statementOf (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (run : Run artifact limits) : Except Error Statement :=
  (componentsOf artifact limits run).map fun value =>
    { kind := value.kind, hostSpecDigest := value.spec, bindingHash := run.prepared.binding.address
      contentRoot := value.root, main := artifact.main }

/-- This contains actual entry evidence and equality to its derived statement.
It is never deserialized from an untrusted claim or stored success marker. -/
structure Checked (statement : Statement) (artifact : Ixon.Env)
    (limits : Ix.Kernel.Admission.Limits) where
  run : Run artifact limits
  derived : statementOf artifact limits run = .ok statement

def certify (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (Σ statement, Checked statement artifact limits) := do
  unless artifact.assumptions.isEmpty do
    throw (.identity "host statement: external artifact assumptions are unsupported")
  match hpar : Artifact.prepareRecordsPar artifact limits with
  | .error e => throw (.preparation e)
  | .ok input =>
    have hinput : Artifact.prepareRecords artifact limits = .ok input := by
      rw [← Artifact.prepareRecordsPar_eq]; exact hpar
    let run ← if input.hasTier then
        (Artifact.checkTieredFromInput artifact limits input hinput pins).map Run.tiered
          |>.mapError .tiered
      else
        (Artifact.checkFromInput artifact limits input hinput pins).map Run.logical
          |>.mapError .preparation
    match made : statementOf artifact limits run with
    | .error e => throw e
    | .ok statement => return ⟨statement, ⟨run, made⟩⟩

def verify (expected : Statement) (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (Checked expected artifact limits) := do
  expected.check.mapError .encoding
  let ⟨actual, checked⟩ ← certify artifact limits pins
  if same : actual = expected then return same ▸ checked
  else throw (.identity "host statement: commitments differ from actual admitted artifact")

def verifyBytes (bytes : ByteArray) (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (Σ statement, Checked statement artifact limits) := do
  let statement ← Statement.decode bytes |>.mapError .encoding
  return ⟨statement, ← verify statement artifact limits pins⟩

/-- Store.read does not authenticate its key. Every addressed verification
must check the bytes at that address before parsing or replaying admission. -/
def verifyAddressed (address : Address) (bytes : ByteArray) (artifact : Ixon.Env)
    (limits : Ix.Kernel.Admission.Limits) (pins : Ix.Kernel.Admission.RolePins := .committed) :
    Except Error (Σ statement, Checked statement artifact limits) := do
  unless Address.admissionHash bytes == address do
    throw (.identity "host statement: stored bytes do not match their address")
  verifyBytes bytes artifact limits pins

end Ix.HostAdmission
