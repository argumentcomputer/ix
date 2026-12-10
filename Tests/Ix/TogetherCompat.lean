import IxCCAiur.Compression.Refine.H3.Together
import Ix.Cert.IxVMBridge.EndToEnd

/-! # Cross-TCB environment compatibility check (`Tests.Ix.TogetherCompat`)

A build check with no declarations verifying that the compiled `IxVM-C` headline bundle
(`IxCCAiur.Compression.Refine.H3.Together`) and the independent Aiur-authored `IxVM-A` two-run
theorem (`Ix.Cert.IxVMBridge.EndToEnd`) import together into one Lean environment without
declaration name conflicts ("environment already contains").

Separated from `IxCCAiur/IxCCAiur/Compression/Refine/H3/Together.lean` so that `IxCCAiur/IxCCAiur/Compression/`
has zero imports of `Ix.Cert.IxVMBridge.EndToEnd` or `IxVMRefinement.Endpoint.*`. -/
