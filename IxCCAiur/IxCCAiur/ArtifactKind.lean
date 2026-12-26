/-! # Artifact envelope kind (`IxCCAiur.ArtifactKind`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompiledCert

/-- Envelope format of an emitted `.ixa` artifact. -/
inductive ArtifactKind where
  /-- Reusable compiled program + trace plan (`IXAIURP\0`, `Aiur.Artifact.package`). -/
  | program
  /-- Single-invocation execution package (`IXAIURX\0`, `Aiur.Artifact.execution`). -/
  | execution
  deriving DecidableEq, Repr, Inhabited

def ArtifactKind.label : ArtifactKind → String
  | .program => "program"
  | .execution => "execution"

end IxCC.AiurBackend.CompiledCert
