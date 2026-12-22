import Ix.Cert.ReaderStreamsTrace
import Ix.Cert.LayoutsHold

/-! # The certified compiler's correctness, proved

`ReaderStreamsTrace.compileCorrect_of` proves `CompileCorrect` from three statements about the
compile: the closure's record layout (`ReaderStreamsTrace.LayoutsHold`) and the definitions'
hints (`ReaderStreamsTrace.SingletonsHinted`, `ReaderStreamsTrace.BlocksHinted`). This module
discharges them: the layout by `LayoutsHold.layouts_hold`, a singleton definition's hint, read at
its lone record, by `TraceFold.definition_needs`, and the hint of a member of a block of several
definitions, read at its projection record, by `TraceFold.block_compiled`. So `compileCorrect`
proves `CompileCorrect` with no premises, on the standard three axioms. -/

namespace Ix.Cert.ReaderStreamsTrace

universe w

/-- **Every accepted closure's compiled records lie as quotient Source's graph says**
(`LayoutsHold.layouts_hold`). -/
theorem layoutsHold : LayoutsHold :=
  @Ix.Cert.LayoutsHold.layouts_hold

/-- **Every singleton definition compiles alone at the hint quotient Source reads it at**: the
reader reads it at the lone record (`TraceFold.definition_needs`). -/
theorem singletonsHinted : SingletonsHinted := by
  intro _ _ _ _ _ _ _ P scheduled idx _ _ hgr
  exact TraceFold.definition_needs P scheduled idx hgr

/-- **Every block of several definitions compiles with each member at the hint quotient Source
reads it at**: the reader reads it at the member's projection record
(`TraceFold.block_compiled`). -/
theorem blocksHinted : BlocksHinted := by
  intro _ _ _ _ _ _ _ P scheduled idx _ _ hgr two _ order
  exact TraceFold.block_compiled P scheduled idx hgr two order

/-- **The certified compiler is correct** (`CompileCorrect`), with no premises:
`compileCorrect_of` at the closure's record layout and the definitions' hints. -/
theorem compileCorrect : CompileCorrect.{w} :=
  compileCorrect_of layoutsHold singletonsHinted blocksHinted

end Ix.Cert.ReaderStreamsTrace

/--
info: 'Ix.Cert.ReaderStreamsTrace.layoutsHold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.ReaderStreamsTrace.layoutsHold

/--
info: 'Ix.Cert.ReaderStreamsTrace.singletonsHinted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.ReaderStreamsTrace.singletonsHinted

/--
info: 'Ix.Cert.ReaderStreamsTrace.blocksHinted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.ReaderStreamsTrace.blocksHinted

/--
info: 'Ix.Cert.ReaderStreamsTrace.compileCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.ReaderStreamsTrace.compileCorrect

namespace Ix.Cert.ReaderStreamsTrace

/-- **Unconditional display-metadata and `roleBinding` invariance for the certified compiler.** -/
theorem compileCorrect_withDisplayMetadata
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe ixe' : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks)
    (hsame : SameCertifiedPayload ixe ixe') :
    Published ixe' sub ∧ IxonCommutesCovering.{w} ixe' sub t envQ :=
  compileCorrect.withDisplayMetadata table quotient compiled none bound agree evidenceAgrees
    evidence hsame

/-- **Unconditional mutual-block `DeclMatches` alignment for the certified compiler:** every
non-inert member of any mutual definition or mutual inductive block in `sub` is installed in the
Ixon-accepted environment `envA` at its renamed key with exact renamed types, values, proofs,
constructors, and recursors. -/
theorem compileCorrect_mutualBlockAligned
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks)
    (members : List (Ix.Name × Ix.ConstantInfo)) :
    Published ixe sub ∧
      ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
        ∃ limits order envA cx,
          IxonAcceptsRef binding limits ixe (Seed ixe sub) order envA ∧
          admissionContext binding limits ixe order = some cx ∧
          MutualBlockAligned ixe sub t cx envQ envA members :=
  compileCorrect.{0}.mutualBlockAligned table quotient compiled none bound agree evidenceAgrees
    evidence members

/-- **Unconditional `Ix.RoleBinding.Compile.finalize` preservation for the certified compiler.** -/
theorem compileCorrect_finalized
    {env : Ix.Environment} {roots : List Ix.Name} {sub : Ix.Environment}
    {ixe ixeFinal : Ixon.Env} {failures : Failures}
    {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : SourceAcceptsQ blocksOf env roots sub ixe t envQ)
    (compiled : compileReport env = .ok (ixe, failures))
    (none : NoFailure failures sub)
    (bound : PublishedRolesBound t ixe)
    (agree : PublishedAgree ixe)
    (evidenceAgrees : EvidenceCheck.EvidenceAgrees t ixe)
    (evidence : RoleClosure.RoleEvidenceChecks)
    (hf : FinalizedExtends t ixe ixeFinal) :
    Published ixeFinal sub ∧ IxonCommutesCovering.{w} ixeFinal sub t envQ :=
  compileCorrect.finalized table quotient compiled none bound agree evidenceAgrees evidence hf

/-- **Unconditional executable-check `Ix.RoleBinding.Compile.finalize` correctness:** executed
checks (`compileChecked`, `checkSourceCollapsedBundledAt`, `roleEvidenceCheck`, and
`finalizeExtendsCheck`) certify the finalized artifact `ixeFinal`. -/
theorem compileCorrect_finalizedChecked (V : Type w) [Ix.Kernel.SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {env : Ix.Environment} {roots : List Ix.Name} {ixe ixeFinal : Ixon.Env}
    {failures : Failures} {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun n => !failures.failed n) = true)
    (hfin : finalizeExtendsCheck t ixe ixeFinal = .ok ()) :
    Published ixeFinal (closure env roots) ∧
      IxonCommutesCovering.{w} ixeFinal (closure env roots) t envQ :=
  compileCorrect.finalizedChecked V evidence table quotient compiled none hfin

/-- **Full unconditional executable-check `Ix.RoleBinding.Compile.finalize` correctness**,
bundling `Published`, `IxonCommutesCovering`, and `MutualBlockAligned`. -/
theorem compileCorrect_finalizedCheckedFull (V : Type w) [Ix.Kernel.SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {env : Ix.Environment} {roots : List Ix.Name} {ixe ixeFinal : Ixon.Env}
    {failures : Failures} {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun n => !failures.failed n) = true)
    (hfin : finalizeExtendsCheck t ixe ixeFinal = .ok ()) :
    Published ixeFinal (closure env roots) ∧
      IxonCommutesCovering.{w} ixeFinal (closure env roots) t envQ ∧
      ∀ members : List (Ix.Name × Ix.ConstantInfo),
        ∃ binding, Ix.Kernel.Admission.defaultBinding = .ok binding ∧
          ∃ limits order envA cx,
            IxonAcceptsRef binding limits ixeFinal (Seed ixeFinal (closure env roots)) order envA ∧
            admissionContext binding limits ixeFinal order = some cx ∧
            MutualBlockAligned ixeFinal (closure env roots) t cx envQ envA members :=
  compileCorrect.finalizedCheckedFull V evidence table quotient compiled none hfin

/-- **Unconditional finalized alias-fiber audit corollary of `compileCorrect`.** -/
theorem compileCorrect_finalizedAliasFiberAudited (V : Type w) [Ix.Kernel.SetTheory V]
    (evidence : RoleClosure.roleEvidenceCheck = true)
    {env : Ix.Environment} {roots : List Ix.Name} {ixe ixeFinal : Ixon.Env}
    {failures : Failures} {t : Ix.Kernel.RoleTable} {envQ : Ix.Kernel.Env .source}
    {allowed : List (Ix.Name × Ix.Name)}
    (table : Ix.Kernel.Reader.defaultTable = .ok t)
    (quotient : Ix.LeanIngress.checkSourceCollapsedBundledAt ixe t (closure env roots)
      (blocksOf (closure env roots)) = .ok envQ)
    (compiled : compileChecked t env = .ok (ixe, failures))
    (none : ((closure env roots).consts.keys.all fun n => !failures.failed n) = true)
    (hfin : finalizeExtendsCheck t ixe ixeFinal = .ok ())
    (haudit : aliasFiberAuditCheck ixeFinal (closure env roots) allowed = .ok ()) :
    Published ixeFinal (closure env roots) ∧
      IxonCommutesCovering.{w} ixeFinal (closure env roots) t envQ ∧
      AliasFiberAuditContract ixeFinal (closure env roots) allowed ∧
      (∀ n₁ c₁ n₂ c₂,
        (n₁, c₁) ∈ (closure env roots).consts.toList →
        (n₂, c₂) ∈ (closure env roots).consts.toList →
        quotientKey ixeFinal t n₁ ≠ Ix.Kernel.sorryAxName →
        (quotientKey ixeFinal t n₁).isCompilerTrust = false →
        quotientKey ixeFinal t n₁ = quotientKey ixeFinal t n₂ →
        n₁ = n₂ ∨ (n₁, n₂) ∈ allowed ∨ (n₂, n₁) ∈ allowed) :=
  compileCorrect.finalizedAliasFiberAudited V evidence table quotient compiled none hfin haudit

end Ix.Cert.ReaderStreamsTrace

/--
info: 'Ix.Cert.aliasFiberAuditCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.aliasFiberAuditCheck_sound

/--
info: 'Ix.Cert.noAliasFiberCollapse_of_auditCheck_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.noAliasFiberCollapse_of_auditCheck_nil

/--
info: 'Ix.Cert.IxonCommutesCovering.aliasFiberAudited' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.IxonCommutesCovering.aliasFiberAudited

/--
info: 'Ix.Cert.IxonCommutesCovering.quotientKey_injOn_of_noAliasCollapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.IxonCommutesCovering.quotientKey_injOn_of_noAliasCollapse

/--
info: 'Ix.Cert.ReaderStreamsTrace.compileCorrect_finalizedCheckedFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.ReaderStreamsTrace.compileCorrect_finalizedCheckedFull

/--
info: 'Ix.Cert.ReaderStreamsTrace.compileCorrect_finalizedAliasFiberAudited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ix.Cert.ReaderStreamsTrace.compileCorrect_finalizedAliasFiberAudited

/--
info: 'Ix.Cert.SameCertifiedPayload.ixonCommutesCovering_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.SameCertifiedPayload.ixonCommutesCovering_iff

/--
info: 'Ix.Cert.IxonCommutesCovering.mutualBlockAligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.IxonCommutesCovering.mutualBlockAligned

/--
info: 'Ix.Cert.IxonCommutesCovering.finalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.IxonCommutesCovering.finalized

/--
info: 'Ix.Cert.finalizeExtendsCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.finalizeExtendsCheck_sound

/--
info: 'Ix.Cert.ReaderStreamsTrace.compileCorrect_withDisplayMetadata' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ReaderStreamsTrace.compileCorrect_withDisplayMetadata

/--
info: 'Ix.Cert.ReaderStreamsTrace.compileCorrect_mutualBlockAligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ReaderStreamsTrace.compileCorrect_mutualBlockAligned

/--
info: 'Ix.Cert.ReaderStreamsTrace.compileCorrect_finalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ReaderStreamsTrace.compileCorrect_finalized

/--
info: 'Ix.Cert.ReaderStreamsTrace.compileCorrect_finalizedChecked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.ReaderStreamsTrace.compileCorrect_finalizedChecked
