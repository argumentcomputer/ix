import IxCK.Kernel.Audit.ClosureManifest
import IxCCAiur.Compression.PipelineAudit

/-! # Definitional closure of the pipeline statements, pinned

`IxCCAiur.Compression.PipelineAudit` freezes the printed statements of the final pipeline
theorems, which name definitions (the verifiers, the stage arguments, the heuristic assumptions,
the consumer event) by name only. This manifest pins their meaning: every definition, inductive,
constructor, recursor and statement type reachable from the roots below is canonically
serialized and hashed with SHA-256 (`IxCK.Kernel.Audit.ClosureManifest`); theorem proofs are not
entered. Any change to the definitional closure changes the digest and fails the build of this
module.

Updating it (only with a reviewed change to the statements or the definitions they name): build
this module with `IX_PIPELINE_CLOSURE_MANIFEST_WRITE` set to the absolute path of
`Tests/Fixtures/pipeline-closure-manifest.txt`, then update `pinnedDigest` below with the
reported SHA-256 digest and commit both.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.PipelineClosureManifest

/-- The final pipeline statements, the composition theorem they instantiate, and the controls
on their hypotheses. -/
def roots : Array Lean.Name := #[
  ``IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254,
  ``IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_bits,
  ``IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381,
  ``IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_one,
  ``IxCCAiur.Compression.PipelineConsumer.bn254_pipeline_hypotheses_honest,
  ``IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_one,
  ``IxCCAiur.Compression.PipelineConsumer.bls12381_pipeline_hypotheses_honest,
  ``IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_one,
  ``IxCCAiur.Compression.PipelineConsumer.pipeline_new_assumptions_honest,
  ``IxCCAiur.Compression.PipelineConsumer.not_pipeline_new_assumptions_all,
  ``IxCCAiur.Compression.PipelineConsumer.pipeline_old_leaf_closure_contradictory,
  ``IxCCAiur.Compression.PipelineConsumer.pipeline_event_not_trivial,
  ``Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound,
  ``Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/pipeline-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline). -/
def pinnedDigest : String := "aaab290711a1b579ee8eff9568d42b9b872b87819a0bdf37422a88733f1eb7ae"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_PIPELINE_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end IxCCAiur.Compression.PipelineClosureManifest
