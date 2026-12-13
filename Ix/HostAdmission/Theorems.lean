import Ix.HostAdmission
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

end Ix.HostAdmission
