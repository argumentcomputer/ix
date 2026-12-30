import Ix.HostAdmission
import Ix.HostAdmission.V2
import Ix.RoleBinding.ArtifactTheorems
import Ix.RoleBinding.ArtifactTieredTheorems

namespace Ix.HostAdmission

theorem Checked.bindingAndMain {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    statement.bindingHash = checked.run.prepared.binding.address ∧ statement.main = artifact.main := by
  rcases checked with ⟨run, derived⟩
  unfold statementOf at derived
  cases result : componentsOf artifact limits run with
  | error error => simp [result, Except.map] at derived
  | ok value =>
    obtain ⟨kind, spec, root, _⟩ := value
    simp only [result, Except.map, Except.ok.injEq] at derived
    cases derived
    exact ⟨rfl, rfl⟩

theorem Checked.facts {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    Facts artifact limits checked.run statement.kind statement.hostSpecDigest statement.contentRoot := by
  rcases checked with ⟨run, derived⟩
  unfold statementOf at derived
  cases result : componentsOf artifact limits run with
  | error error => simp [result, Except.map] at derived
  | ok value =>
    simp only [result, Except.map, Except.ok.injEq] at derived
    cases derived
    exact value.facts

theorem Checked.currentSpec {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    Ix.SpecDigest.specDigest = .ok statement.hostSpecDigest := checked.facts.currentSpec

theorem Checked.contentRoot {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    Merkle.root (checked.run.prepared.records.map (·.1)).toArray = .ok (some statement.contentRoot) :=
  checked.facts.contentRoot

theorem Checked.closed {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    artifact.assumptions.isEmpty = true ∧ statement.policy = .noExternalArtifactAssumptions :=
  ⟨checked.facts.closed, by cases statement.policy; rfl⟩

theorem Checked.mainMember {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits)
    (main : Address) (atMain : statement.main = some main) :
    main ∈ checked.run.prepared.records.map (·.1) := by
  have member := checked.facts.mainMember
  rw [← checked.bindingAndMain.2, atMain] at member
  exact member

theorem Checked.kindAgreement {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    KindAgreement limits checked.run.prepared.records statement.kind := checked.facts.kindAgreement

theorem Checked.logicalModel (V : Type u) [Ix.Kernel.SetTheory V]
    {statement : Statement} {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (checked : Checked statement artifact limits) :
    Nonempty (Ix.Kernel.Cached.StrongModel V checked.run.logicalEnv) := by
  rcases checked with ⟨run, _⟩
  cases run with
  | logical receipt => exact receipt.strongModel V
  | tiered receipt => exact receipt.strongModel V

theorem Checked.authentic {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    Ix.Kernel.Admission.Authentic Address.admissionHash checked.run.prepared.records checked.run.prepared.blobs ∧
      Address.admissionHash checked.run.prepared.binding.bytes = statement.bindingHash := by
  rw [checked.bindingAndMain.1]
  rcases checked with ⟨run, _⟩
  cases run with
  | logical receipt => exact receipt.authentic
  | tiered receipt => exact receipt.authentic

/-- The tier conclusion is typing over an opaque scope, not a model for those
constants (which may include the tier's permitted unsafe axioms). -/
theorem Checked.tierTyped (V : Type u) [Ix.Kernel.SetTheory V]
    {statement : Statement} {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (checked : Checked statement artifact limits) :
    ∃ declarations : List (Ix.Kernel.Tier.TierDecl .anon),
      ∀ c ∈ checked.run.typed, Ix.Kernel.Tier.TypedIn checked.run.logicalEnv declarations checked.run.typed c := by
  rcases checked with ⟨run, _⟩
  cases run with
  | logical _ => exact ⟨[], by simp [Run.typed]⟩
  | tiered receipt =>
    obtain ⟨_, _, _, _, _, _, tds, _, _, _, _, typed⟩ := receipt.typed V
    exact ⟨tds.toList.map Prod.snd, typed⟩

/-- A logical constant's stored type has nonempty denotation in the receipt's
model. The claim excludes the separately typed tier. -/
theorem Checked.no_empty_type (V : Type u) [Ix.Kernel.SetTheory V]
    {statement : Statement} {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (checked : Checked statement artifact limits) :
    ∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
      ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
        (ρ : Ix.Kernel.BVarIdx → V) (T : V),
        Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
          T ≠ Ix.Kernel.SetTheory.empty := by
  obtain ⟨M⟩ := checked.logicalModel V
  refine ⟨M.model, fun ci hci φ ρ T hden hEmpty => ?_⟩
  obtain ⟨T', hden', hmem⟩ := M.model.mem ci hci φ ρ
  have hEq := Ix.Kernel.Denotes_functional hden' hden
  rw [hEq, hEmpty] at hmem
  exact Ix.Kernel.SetTheory.not_mem_empty _ hmem

/-- For a tiered run the typing judgment uses the exact declarations read
from the authenticated partition. A logical run has no typed tier. -/
theorem Checked.tierTyped_readTier (V : Type u) [Ix.Kernel.SetTheory V]
    {statement : Statement} {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (checked : Checked statement artifact limits) :
    match checked.run with
    | .logical _ => checked.run.typed = []
    | .tiered receipt =>
      ∃ t pre constants tds,
        Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
        receipt.prepared.preludeFor t = .ok pre ∧
        Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
        Ix.Kernel.Admission.readTier
          (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
            receipt.prepared.blobs receipt.prepared.hints.lookup)
          (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
        ∀ c ∈ receipt.tier,
          Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c := by
  rcases checked with ⟨run, _⟩
  cases run with
  | logical _ => rfl
  | tiered receipt => exact (receipt.typed V).2.2.2

/-- **Prelude-role pinning for any certified `Checked` host admission (`IX-12`)**:
every prelude role bound by the artifact's role table agrees with the committed
default role table. -/
theorem Checked.preludePinned {statement : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} (checked : Checked statement artifact limits) :
    ∃ committedTable,
      Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
      (∀ r ∈ Ix.Kernel.preludeShape.flatten,
        checked.run.prepared.table.addressOf? r = committedTable.addressOf? r) ∧
      checked.run.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable := by
  rcases checked with ⟨run, _⟩
  cases run with
  | logical receipt => exact receipt.preludePinned
  | tiered receipt => exact receipt.preludePinned

/-- Every accepted `HostAdmission.certify` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem certify_admitPins_ok {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {pins : Ix.Kernel.Admission.RolePins} {statement : Statement}
    {checked : Checked statement artifact limits}
    (h : certify artifact limits pins = .ok ⟨statement, checked⟩) :
    Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () := by
  unfold certify at h
  cases hAssump : artifact.assumptions.isEmpty with
  | false =>
    simp [hAssump, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hAssump, bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i input hpar
      cases hTier : input.hasTier with
      | true =>
        simp only [hTier, ↓reduceIte] at h
        cases hChk : Ix.RoleBinding.Artifact.checkTieredFromInput artifact limits input
            (by rw [← Ix.RoleBinding.Artifact.prepareRecordsPar_eq]; exact hpar) pins with
        | error e => simp [hChk, Except.map, Except.mapError] at h
        | ok receipt =>
          simp only [hChk, Except.map, Except.mapError] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · simp only [Except.ok.injEq, Sigma.mk.injEq] at h
            rcases h with ⟨rfl, hEq⟩
            cases eq_of_heq hEq
            exact Ix.RoleBinding.Artifact.checkTieredFromInput_admitPins_ok hChk
      | false =>
        simp only [hTier, Bool.false_eq_true, ↓reduceIte] at h
        cases hChk : Ix.RoleBinding.Artifact.checkFromInput artifact limits input
            (by rw [← Ix.RoleBinding.Artifact.prepareRecordsPar_eq]; exact hpar) pins with
        | error e => simp [hChk, Except.map, Except.mapError] at h
        | ok receipt =>
          simp only [hChk, Except.map, Except.mapError] at h
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · simp only [Except.ok.injEq, Sigma.mk.injEq] at h
            rcases h with ⟨rfl, hEq⟩
            cases eq_of_heq hEq
            exact Ix.RoleBinding.Artifact.checkFromInput_admitPins_ok hChk

/-- **Default-table role-pinning soundness for `HostAdmission.certify` under `.committed`**:
every pinned role (`Role.pinnedToReference`) is bound identically to `Reader.defaultTable`
(or left unbound). -/
theorem certify_pinned_committed {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {statement : Statement} {checked : Checked statement artifact limits}
    (h : certify artifact limits .committed = .ok ⟨statement, checked⟩) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧ checked.run.prepared.table.PinnedTo d :=
  Ix.Kernel.Admission.admitPinnedRoles_committed (certify_admitPins_ok h)

/-- **Trust-anchor role-pinning soundness for `HostAdmission.certify` under `.trustAnchors`**:
`True` and `True.intro` remain pinned to `Reader.defaultTable` while custom literal-support
bindings are permitted. -/
theorem certify_pinned_trustAnchors {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {statement : Statement} {checked : Checked statement artifact limits}
    (h : certify artifact limits .trustAnchors = .ok ⟨statement, checked⟩) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
      checked.run.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d :=
  Ix.Kernel.Admission.admitPinnedRoles_trustAnchors (certify_admitPins_ok h)

/-- Executed-function soundness wrapper for whole-artifact host certification
(`certify`). Connects `.ok ⟨statement, checked⟩` directly to authenticated input
records and binding, root/main/spec/closure bindings, pinned-role and prelude-role
admission, `Checked.no_empty_type`, and `Checked.tierTyped_readTier`. -/
theorem certify_ok_sound (V : Type u) [Ix.Kernel.SetTheory V]
    (artifact : Ixon.Env) (limits : Ix.Kernel.Admission.Limits)
    (pins : Ix.Kernel.Admission.RolePins)
    (statement : Statement) (checked : Checked statement artifact limits)
    (h : certify artifact limits pins = .ok ⟨statement, checked⟩) :
    Ix.Kernel.Admission.Authentic Address.admissionHash
        checked.run.prepared.records checked.run.prepared.blobs ∧
      Address.admissionHash checked.run.prepared.binding.bytes = statement.bindingHash ∧
      statement.bindingHash = checked.run.prepared.binding.address ∧
      Merkle.root (checked.run.prepared.records.map (·.1)).toArray =
        .ok (some statement.contentRoot) ∧
      statement.main = artifact.main ∧
      artifact.assumptions.isEmpty = true ∧
      Ix.SpecDigest.specDigest = .ok statement.hostSpecDigest ∧
      Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () ∧
      (∃ committedTable, Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable) ∧
      (∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty) ∧
      (match checked.run with
        | .logical _ => checked.run.typed = []
        | .tiered receipt =>
          ∃ t pre constants tds,
            Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
            receipt.prepared.preludeFor t = .ok pre ∧
            Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
            Ix.Kernel.Admission.readTier
              (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
                receipt.prepared.blobs receipt.prepared.hints.lookup)
              (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
            ∀ c ∈ receipt.tier,
              Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c) := by
  obtain ⟨hAuth, hBindHash⟩ := checked.authentic
  obtain ⟨hBindAddr, hMain⟩ := checked.bindingAndMain
  obtain ⟨ct, hDef, _, hPrePin⟩ := checked.preludePinned
  exact ⟨hAuth, hBindHash, hBindAddr, checked.contentRoot, hMain, checked.closed.1,
    checked.currentSpec, certify_admitPins_ok h, ⟨ct, hDef, hPrePin⟩,
    checked.no_empty_type V, checked.tierTyped_readTier V⟩

/-- Every accepted `HostAdmission.verify` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem verify_admitPins_ok {expected : Statement} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} {pins : Ix.Kernel.Admission.RolePins}
    {checked : Checked expected artifact limits}
    (h : verify expected artifact limits pins = .ok checked) :
    Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () := by
  unfold verify at h
  cases hChk : expected.check with
  | error e => simp [hChk, Except.mapError, bind, Except.bind] at h
  | ok u =>
    simp only [hChk, Except.mapError, bind, Except.bind] at h
    cases hCert : certify artifact limits pins with
    | error e => simp [hCert] at h
    | ok pair =>
      rcases pair with ⟨actual, checked'⟩
      simp only [hCert] at h
      by_cases hSame : actual = expected
      · subst hSame
        simp only [↓reduceDIte, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact certify_admitPins_ok hCert
      · simp [hSame, throw, throwThe, MonadExceptOf.throw] at h

/-- Every accepted `HostAdmission.verifyBytes` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem verifyBytes_admitPins_ok {bytes : ByteArray} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} {pins : Ix.Kernel.Admission.RolePins}
    {statement : Statement} {checked : Checked statement artifact limits}
    (h : verifyBytes bytes artifact limits pins = .ok ⟨statement, checked⟩) :
    Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () := by
  unfold verifyBytes at h
  cases hDec : Statement.decode bytes with
  | error e => simp [hDec, Except.mapError, bind, Except.bind] at h
  | ok decoded =>
    simp only [hDec, Except.mapError, bind, Except.bind] at h
    cases hVer : verify decoded artifact limits pins with
    | error e => simp [hVer] at h
    | ok checked' =>
      simp only [hVer, pure, Except.pure, Except.ok.injEq, Sigma.mk.injEq] at h
      rcases h with ⟨rfl, hEq⟩
      cases eq_of_heq hEq
      exact verify_admitPins_ok hVer

/-- Every accepted `HostAdmission.verifyAddressed` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem verifyAddressed_admitPins_ok {address : Address} {bytes : ByteArray}
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {pins : Ix.Kernel.Admission.RolePins} {statement : Statement}
    {checked : Checked statement artifact limits}
    (h : verifyAddressed address bytes artifact limits pins = .ok ⟨statement, checked⟩) :
    Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () := by
  unfold verifyAddressed at h
  cases hAddr : (Address.admissionHash bytes == address) with
  | false => simp [hAddr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hAddr, ↓reduceIte] at h
    exact verifyBytes_admitPins_ok h

/-- Every accepted `HostAdmission.V2.issue` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem V2.issue_admitPins_ok {checker : Address} {artifact : Ixon.Env}
    {limits : Ix.Kernel.Admission.Limits} {pins : Ix.Kernel.Admission.RolePins}
    {raw : ByteArray} {statement : Statement} {checked : Checked statement artifact limits}
    (h : V2.issue checker artifact limits pins = .ok (raw, ⟨statement, checked⟩)) :
    Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () := by
  unfold V2.issue at h
  cases hCert : certify artifact limits pins with
  | error e => simp [hCert, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨statement', checked'⟩
    simp only [hCert, bind, Except.bind] at h
    cases hTag : V2.mainTag artifact limits checked' with
    | error e => simp [hTag] at h
    | ok partition =>
      simp only [hTag] at h
      split at h
      · cases h
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, rfl, hEq⟩
        cases eq_of_heq hEq
        exact certify_admitPins_ok hCert

/-- Every accepted `HostAdmission.V2.verifyAddressed` run enforces `admitPinnedRoles pins`
on the artifact's role table. -/
theorem V2.verifyAddressed_admitPins_ok {checker expected : Address} {raw : ByteArray}
    {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    {pins : Ix.Kernel.Admission.RolePins} {statement : Statement}
    {checked : Checked statement artifact limits}
    (h : V2.verifyAddressed checker expected raw artifact limits pins = .ok ⟨statement, checked⟩) :
    Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () := by
  unfold V2.verifyAddressed at h
  cases hAddr : (Address.admissionHash raw == expected) with
  | false => simp [hAddr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hAddr, bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
    cases hHdr : V2.header checker limits pins with
    | error e => simp [hHdr] at h
    | ok localHeader =>
      simp only [hHdr] at h
      cases hPref : (raw.extract 0 localHeader.size == localHeader) with
      | false => simp [hPref, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        simp only [hPref, ↓reduceIte] at h
        cases hIss : V2.issue checker artifact limits pins with
        | error e => simp [hIss] at h
        | ok issued =>
          rcases issued with ⟨actual, ⟨statement', checked'⟩⟩
          simp only [hIss] at h
          cases hRaw : (raw == actual) with
          | false => simp [hRaw, throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            simp only [hRaw, ↓reduceIte, Except.ok.injEq, Sigma.mk.injEq] at h
            rcases h with ⟨rfl, hEq⟩
            cases eq_of_heq hEq
            exact V2.issue_admitPins_ok hIss

private theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  cases a; cases b
  exact congrArg ByteArray.mk (eq_of_beq h)

/-- Executed-function soundness wrapper for IXHC v1 addressed replay
(`verifyAddressed`). Connects `.ok ⟨statement, checked⟩` directly to the receipt
address hash, canonical decoding/encoding of `statement`, authenticated input
records and binding, root/main/spec/closure bindings, pinned-role and prelude-role
admission, `Checked.no_empty_type`, and `Checked.tierTyped_readTier`. -/
theorem verifyAddressed_ok_sound (V : Type u) [Ix.Kernel.SetTheory V]
    (address : Address) (bytes : ByteArray) (artifact : Ixon.Env)
    (limits : Ix.Kernel.Admission.Limits) (pins : Ix.Kernel.Admission.RolePins)
    (statement : Statement) (checked : Checked statement artifact limits)
    (h : verifyAddressed address bytes artifact limits pins = .ok ⟨statement, checked⟩) :
    Address.admissionHash bytes = address ∧
      Statement.decode bytes = .ok statement ∧
      statement.bytes = .ok bytes ∧
      Ix.Kernel.Admission.Authentic Address.admissionHash
        checked.run.prepared.records checked.run.prepared.blobs ∧
      Address.admissionHash checked.run.prepared.binding.bytes = statement.bindingHash ∧
      statement.bindingHash = checked.run.prepared.binding.address ∧
      Merkle.root (checked.run.prepared.records.map (·.1)).toArray =
        .ok (some statement.contentRoot) ∧
      statement.main = artifact.main ∧
      artifact.assumptions.isEmpty = true ∧
      Ix.SpecDigest.specDigest = .ok statement.hostSpecDigest ∧
      Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () ∧
      (∃ committedTable, Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable) ∧
      (∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty) ∧
      (match checked.run with
        | .logical _ => checked.run.typed = []
        | .tiered receipt =>
          ∃ t pre constants tds,
            Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
            receipt.prepared.preludeFor t = .ok pre ∧
            Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
            Ix.Kernel.Admission.readTier
              (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
                receipt.prepared.blobs receipt.prepared.hints.lookup)
              (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
            ∀ c ∈ receipt.tier,
              Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c) := by
  unfold verifyAddressed verifyBytes at h
  cases hAddr : (Address.admissionHash bytes == address) with
  | false =>
    simp [hAddr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    have hHash : Address.admissionHash bytes = address := beq_iff_eq.mp hAddr
    simp only [hAddr, bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
    cases hDec : Statement.decode bytes with
    | error e =>
      simp [hDec, Except.mapError] at h
    | ok decoded =>
      simp only [hDec, Except.mapError] at h
      cases hVer : verify decoded artifact limits pins with
      | error e =>
        simp [hVer] at h
      | ok checked' =>
        simp only [hVer, Except.ok.injEq, Sigma.mk.injEq] at h
        rcases h with ⟨rfl, hEq⟩
        cases eq_of_heq hEq
        have hBytes : decoded.bytes = .ok bytes := by
          have hd := hDec
          unfold Statement.decode at hd
          cases hGet : Ixon.runGetExact Statement.get bytes with
          | error e => simp [hGet, bind, Except.bind] at hd
          | ok parsed =>
            simp only [hGet, bind, Except.bind, pure, Except.pure] at hd
            cases hEnc : parsed.bytes with
            | error e => simp [hEnc] at hd
            | ok enc =>
              simp only [hEnc] at hd
              cases hCmp : (enc == bytes) with
              | false => simp [hCmp, throw, throwThe, MonadExceptOf.throw] at hd
              | true =>
                simp only [hCmp, ↓reduceIte, Except.ok.injEq] at hd
                subst hd
                rw [byteArray_eq_of_beq hCmp] at hEnc
                exact hEnc
        obtain ⟨hAuth, hBindHash⟩ := checked'.authentic
        obtain ⟨hBindAddr, hMain⟩ := checked'.bindingAndMain
        obtain ⟨ct, hDef, _, hPrePin⟩ := checked'.preludePinned
        exact ⟨hHash, rfl, hBytes, hAuth, hBindHash, hBindAddr, checked'.contentRoot, hMain,
          checked'.closed.1, checked'.currentSpec, verify_admitPins_ok hVer, ⟨ct, hDef, hPrePin⟩,
          checked'.no_empty_type V, checked'.tierTyped_readTier V⟩

/-- Trust-anchor soundness corollary for IXHC v1 addressed replay (`verifyAddressed`
under `.trustAnchors`): exposes `PinnedRoles Role.trustAnchorsPinned d` against
`Reader.defaultTable` directly alongside all soundness guarantees of `verifyAddressed_ok_sound`. -/
theorem verifyAddressed_trustAnchors_sound (V : Type u) [Ix.Kernel.SetTheory V]
    (address : Address) (bytes : ByteArray) (artifact : Ixon.Env)
    (limits : Ix.Kernel.Admission.Limits)
    (statement : Statement) (checked : Checked statement artifact limits)
    (h : verifyAddressed address bytes artifact limits .trustAnchors = .ok ⟨statement, checked⟩) :
    Address.admissionHash bytes = address ∧
      Statement.decode bytes = .ok statement ∧
      statement.bytes = .ok bytes ∧
      Ix.Kernel.Admission.Authentic Address.admissionHash
        checked.run.prepared.records checked.run.prepared.blobs ∧
      Address.admissionHash checked.run.prepared.binding.bytes = statement.bindingHash ∧
      statement.bindingHash = checked.run.prepared.binding.address ∧
      Merkle.root (checked.run.prepared.records.map (·.1)).toArray =
        .ok (some statement.contentRoot) ∧
      statement.main = artifact.main ∧
      artifact.assumptions.isEmpty = true ∧
      Ix.SpecDigest.specDigest = .ok statement.hostSpecDigest ∧
      (∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d) ∧
      (∃ committedTable, Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable) ∧
      (∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty) ∧
      (match checked.run with
        | .logical _ => checked.run.typed = []
        | .tiered receipt =>
          ∃ t pre constants tds,
            Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
            receipt.prepared.preludeFor t = .ok pre ∧
            Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
            Ix.Kernel.Admission.readTier
              (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
                receipt.prepared.blobs receipt.prepared.hints.lookup)
              (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
            ∀ c ∈ receipt.tier,
              Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c) := by
  obtain ⟨hHash, hDec, hBytes, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
    hPins, hPrePin, hModel, hTier⟩ :=
    verifyAddressed_ok_sound V address bytes artifact limits .trustAnchors statement checked h
  exact ⟨hHash, hDec, hBytes, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
    Ix.Kernel.Admission.admitPinnedRoles_trustAnchors hPins, hPrePin, hModel, hTier⟩

/-- Executed-function soundness wrapper for IXHC v2 addressed replay
(`V2.verifyAddressed`). Connects `.ok ⟨statement, checked⟩` directly to the raw
receipt address hash, local policy header prefix match, replayed `V2.issue`
equality, authenticated input records and binding, root/main/spec/closure
bindings, pinned-role and prelude-role admission, `Checked.no_empty_type`,
and `Checked.tierTyped_readTier`. -/
theorem V2.verifyAddressed_ok_sound (V : Type u) [Ix.Kernel.SetTheory V]
    (checker : Address) (expected : Address) (raw : ByteArray) (artifact : Ixon.Env)
    (limits : Ix.Kernel.Admission.Limits) (pins : Ix.Kernel.Admission.RolePins)
    (statement : Statement) (checked : Checked statement artifact limits)
    (h : V2.verifyAddressed checker expected raw artifact limits pins = .ok ⟨statement, checked⟩) :
    Address.admissionHash raw = expected ∧
      (∃ localHeader, V2.header checker limits pins = .ok localHeader ∧
        raw.extract 0 localHeader.size = localHeader) ∧
      V2.issue checker artifact limits pins = .ok (raw, ⟨statement, checked⟩) ∧
      Ix.Kernel.Admission.Authentic Address.admissionHash
        checked.run.prepared.records checked.run.prepared.blobs ∧
      Address.admissionHash checked.run.prepared.binding.bytes = statement.bindingHash ∧
      statement.bindingHash = checked.run.prepared.binding.address ∧
      Merkle.root (checked.run.prepared.records.map (·.1)).toArray =
        .ok (some statement.contentRoot) ∧
      statement.main = artifact.main ∧
      artifact.assumptions.isEmpty = true ∧
      Ix.SpecDigest.specDigest = .ok statement.hostSpecDigest ∧
      Ix.Kernel.Admission.admitPinnedRoles pins checked.run.prepared.table = .ok () ∧
      (∃ committedTable, Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable) ∧
      (∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty) ∧
      (match checked.run with
        | .logical _ => checked.run.typed = []
        | .tiered receipt =>
          ∃ t pre constants tds,
            Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
            receipt.prepared.preludeFor t = .ok pre ∧
            Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
            Ix.Kernel.Admission.readTier
              (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
                receipt.prepared.blobs receipt.prepared.hints.lookup)
              (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
            ∀ c ∈ receipt.tier,
              Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c) := by
  unfold V2.verifyAddressed at h
  cases hAddr : (Address.admissionHash raw == expected) with
  | false =>
    simp [hAddr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    have hHash : Address.admissionHash raw = expected := beq_iff_eq.mp hAddr
    simp only [hAddr, bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
    cases hHdr : V2.header checker limits pins with
    | error e =>
      simp [hHdr] at h
    | ok localHeader =>
      simp only [hHdr] at h
      cases hPref : (raw.extract 0 localHeader.size == localHeader) with
      | false =>
        simp [hPref, throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        have hPrefEq : raw.extract 0 localHeader.size = localHeader := byteArray_eq_of_beq hPref
        simp only [hPref, ↓reduceIte] at h
        cases hIss : V2.issue checker artifact limits pins with
        | error e =>
          simp [hIss] at h
        | ok issued =>
          rcases issued with ⟨actual, ⟨statement', checked'⟩⟩
          simp only [hIss] at h
          cases hRaw : (raw == actual) with
          | false =>
            simp [hRaw, throw, throwThe, MonadExceptOf.throw] at h
          | true =>
            have hRawEq : raw = actual := byteArray_eq_of_beq hRaw
            simp only [hRaw, ↓reduceIte, Except.ok.injEq, Sigma.mk.injEq] at h
            rcases h with ⟨rfl, hEq⟩
            cases eq_of_heq hEq
            subst hRawEq
            obtain ⟨hAuth, hBindHash⟩ := checked'.authentic
            obtain ⟨hBindAddr, hMain⟩ := checked'.bindingAndMain
            obtain ⟨ct, hDef, _, hPrePin⟩ := checked'.preludePinned
            exact ⟨hHash, ⟨localHeader, rfl, hPrefEq⟩, rfl, hAuth, hBindHash, hBindAddr,
              checked'.contentRoot, hMain, checked'.closed.1, checked'.currentSpec,
              V2.issue_admitPins_ok hIss, ⟨ct, hDef, hPrePin⟩, checked'.no_empty_type V,
              checked'.tierTyped_readTier V⟩

/-- Trust-anchor soundness corollary for IXHC v2 addressed replay (`V2.verifyAddressed`
under `.trustAnchors`): exposes `PinnedRoles Role.trustAnchorsPinned d` against
`Reader.defaultTable` directly alongside all soundness guarantees of `V2.verifyAddressed_ok_sound`. -/
theorem V2.verifyAddressed_trustAnchors_sound (V : Type u) [Ix.Kernel.SetTheory V]
    (checker : Address) (expected : Address) (raw : ByteArray) (artifact : Ixon.Env)
    (limits : Ix.Kernel.Admission.Limits)
    (statement : Statement) (checked : Checked statement artifact limits)
    (h : V2.verifyAddressed checker expected raw artifact limits .trustAnchors = .ok ⟨statement, checked⟩) :
    Address.admissionHash raw = expected ∧
      (∃ localHeader, V2.header checker limits .trustAnchors = .ok localHeader ∧
        raw.extract 0 localHeader.size = localHeader) ∧
      V2.issue checker artifact limits .trustAnchors = .ok (raw, ⟨statement, checked⟩) ∧
      Ix.Kernel.Admission.Authentic Address.admissionHash
        checked.run.prepared.records checked.run.prepared.blobs ∧
      Address.admissionHash checked.run.prepared.binding.bytes = statement.bindingHash ∧
      statement.bindingHash = checked.run.prepared.binding.address ∧
      Merkle.root (checked.run.prepared.records.map (·.1)).toArray =
        .ok (some statement.contentRoot) ∧
      statement.main = artifact.main ∧
      artifact.assumptions.isEmpty = true ∧
      Ix.SpecDigest.specDigest = .ok statement.hostSpecDigest ∧
      (∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d) ∧
      (∃ committedTable, Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable) ∧
      (∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty) ∧
      (match checked.run with
        | .logical _ => checked.run.typed = []
        | .tiered receipt =>
          ∃ t pre constants tds,
            Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
            receipt.prepared.preludeFor t = .ok pre ∧
            Ix.Kernel.Admission.decodeRecords limits receipt.prepared.records = .ok constants ∧
            Ix.Kernel.Admission.readTier
              (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
                receipt.prepared.blobs receipt.prepared.hints.lookup)
              (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
            ∀ c ∈ receipt.tier,
              Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c) := by
  obtain ⟨hHash, hHdr, hIss, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
    hPins, hPrePin, hModel, hTier⟩ :=
    V2.verifyAddressed_ok_sound V checker expected raw artifact limits .trustAnchors statement checked h
  exact ⟨hHash, hHdr, hIss, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
    Ix.Kernel.Admission.admitPinnedRoles_trustAnchors hPins, hPrePin, hModel, hTier⟩

/-! ## Non-vacuity and negative-control witnesses -/

/-- Concrete non-vacuity witness for role-pinning separation: a table `t` that
keeps `True` and `True.intro` pinned to a reference table `d` while rebinding
`String` to a custom address satisfies `PinnedRoles Role.trustAnchorsPinned d`
and fails `PinnedTo d`; moving `True` off `d` fails `PinnedRoles Role.trustAnchorsPinned d`
as well. -/
theorem rolePins_trustAnchors_nonvacuous :
    ∃ (d t tBad : Ix.Kernel.RoleTable),
      t.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d ∧
      ¬ t.PinnedTo d ∧
      ¬ tBad.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d := by
  let aTrue : Address := ⟨⟨Array.replicate 64 1⟩⟩
  let aTrueIntro : Address := ⟨⟨Array.replicate 64 2⟩⟩
  let aString : Address := ⟨⟨Array.replicate 64 3⟩⟩
  let aCustomString : Address := ⟨⟨Array.replicate 64 4⟩⟩
  let aBadTrue : Address := ⟨⟨Array.replicate 64 5⟩⟩
  let d : Ix.Kernel.RoleTable :=
    { version := Ix.Kernel.specVersion
      bound := #[(.true, aTrue), (.trueIntro, aTrueIntro), (.string, aString)]
      evidence := #[] }
  let t : Ix.Kernel.RoleTable :=
    { version := Ix.Kernel.specVersion
      bound := #[(.true, aTrue), (.trueIntro, aTrueIntro), (.string, aCustomString)]
      evidence := #[] }
  let tBad : Ix.Kernel.RoleTable :=
    { version := Ix.Kernel.specVersion
      bound := #[(.true, aBadTrue), (.trueIntro, aTrueIntro), (.string, aString)]
      evidence := #[] }
  refine ⟨d, t, tBad, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Ix.Kernel.Role.trustAnchorsPinned, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Or.inr rfl
  · intro hPin
    have hStr := hPin .string (by decide)
    have htStr : t.addressOf? .string = some aCustomString := rfl
    have hdStr : d.addressOf? .string = some aString := rfl
    rw [htStr, hdStr] at hStr
    rcases hStr with hNone | hEq
    · cases hNone
    · have h0 := congrArg (fun a : Address => a.hash.data[0]?) (Option.some.inj hEq)
      simp [aCustomString, aString] at h0
  · intro hPin
    have hTrue := hPin .true (by decide)
    have htTrue : tBad.addressOf? .true = some aBadTrue := rfl
    have hdTrue : d.addressOf? .true = some aTrue := rfl
    rw [htTrue, hdTrue] at hTrue
    rcases hTrue with hNone | hEq
    · cases hNone
    · have h0 := congrArg (fun a : Address => a.hash.data[0]?) (Option.some.inj hEq)
      simp [aBadTrue, aTrue] at h0

/-- Whenever the committed default table loads (`Reader.defaultTable = .ok d`),
`d` itself satisfies both `admitPinnedRoles .committed d = .ok ()` and
`admitPinnedRoles .trustAnchors d = .ok ()`, witnessing satisfiability of the
role-pinning admission premises in `certify_pinned_committed` and
`certify_pinned_trustAnchors`. -/
theorem admitPinnedRoles_defaultTable_nonvacuous {d : Ix.Kernel.RoleTable}
    (hdef : Ix.Kernel.Reader.defaultTable = .ok d) :
    Ix.Kernel.Admission.admitPinnedRoles .committed d = .ok () ∧
      Ix.Kernel.Admission.admitPinnedRoles .trustAnchors d = .ok () := by
  have hPinCommitted : d.unpinned? d = none :=
    (Ix.Kernel.RoleTable.unpinned?_eq_none_iff d d).mpr (fun _ _ => Or.inr rfl)
  have hPinTrust : d.unpinnedIn? Ix.Kernel.Role.trustAnchorsPinned d = none :=
    (Ix.Kernel.RoleTable.unpinnedIn?_eq_none_iff Ix.Kernel.Role.trustAnchorsPinned d d).mpr
      (fun _ _ => Or.inr rfl)
  constructor
  · unfold Ix.Kernel.Admission.admitPinnedRoles
    dsimp only
    rw [hdef]
    simp only [Except.mapError, bind, Except.bind, hPinCommitted, pure, Except.pure]
  · unfold Ix.Kernel.Admission.admitPinnedRoles
    dsimp only
    rw [hdef]
    simp only [Except.mapError, bind, Except.bind, hPinTrust, pure, Except.pure]

/-- Negative-control witness for `Checked.no_empty_type`: no certified `Checked`
host admission can contain a logical constant whose stored type is `False`
(`roleKey .false`). -/
theorem Checked.no_false_constant (V : Type u) [Ix.Kernel.SetTheory V]
    {statement : Statement} {artifact : Ixon.Env} {limits : Ix.Kernel.Admission.Limits}
    (checked : Checked statement artifact limits)
    (ci : Ix.Kernel.ConstantInfo .anon) (hci : ci ∈ checked.run.logicalEnv.consts)
    (hty : ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) []) : False := by
  rcases checked with ⟨run, _⟩
  cases run with
  | logical receipt =>
    exact Ix.Kernel.Admission.checkBytesWith_no_proof_of_False V receipt.checked ci hci hty
  | tiered receipt =>
    obtain ⟨_, _, _, _, _, _, _, hTier⟩ :=
      Ix.Kernel.Admission.checkBytesTieredUsing_ok receipt.checked
    exact (Ix.Kernel.Admission.checkConstantsWith_installed
      (Ix.Kernel.Admission.checkConstantsTiered_ok V hTier).1).no_proof_of_False V ci hci hty

end Ix.HostAdmission
