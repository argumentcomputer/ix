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

private theorem byteArray_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b := by
  cases a; cases b
  exact congrArg ByteArray.mk (eq_of_beq h)

/-- Executed-function soundness wrapper for IXHC v1 addressed replay
(`verifyAddressed`). Connects `.ok ⟨statement, checked⟩` directly to the receipt
address hash, canonical decoding/encoding of `statement`, authenticated input
records and binding, root/main/spec/closure bindings, and `Checked.no_empty_type`. -/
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
      ∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty := by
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
        exact ⟨hHash, rfl, hBytes, hAuth, hBindHash, hBindAddr, checked'.contentRoot, hMain,
          checked'.closed.1, checked'.currentSpec, checked'.no_empty_type V⟩

/-- Executed-function soundness wrapper for IXHC v2 addressed replay
(`V2.verifyAddressed`). Connects `.ok ⟨statement, checked⟩` directly to the raw
receipt address hash, local policy header prefix match, replayed `V2.issue`
equality, authenticated input records and binding, root/main/spec/closure
bindings, and `Checked.no_empty_type`. -/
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
      ∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty := by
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
            exact ⟨hHash, ⟨localHeader, rfl, hPrefEq⟩, rfl, hAuth, hBindHash, hBindAddr,
              checked'.contentRoot, hMain, checked'.closed.1, checked'.currentSpec,
              checked'.no_empty_type V⟩

end Ix.HostAdmission
