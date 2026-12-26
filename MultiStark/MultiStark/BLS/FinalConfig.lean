/-! Shared curve-agnostic configuration and claim-header records for narrow
pairing terminal compression (`MultiStark.CompressFinalNarrowBLS`, legacy BLS12-381). -/

namespace MultiStark.Final

structure Configuration where
  policyDigest : List Nat
  anchors : List Nat
  anchorCoordinates : List (List Nat)
  minStage : Nat
  maxStage : Nat
  deriving Repr

end MultiStark.Final

namespace MultiStark.FinalNarrow

/-- Claim chunk header: tag, instance key and value count. -/
structure Header where
  tag : Nat
  key : Nat
  values : Nat
  deriving Repr

end MultiStark.FinalNarrow

namespace MultiStark.CompressGL

/-- Shared `CompressGL` entry point name (`MultiStark.CompressGLBLS.entry`). -/
def entry : String := "CompressGL::verify_root"

end MultiStark.CompressGL
