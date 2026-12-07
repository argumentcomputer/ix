import IxCCAiur.Compression.Refine.H3.CompiledE2E128
import IxCCAiur.Compression.Refine.H3.CompiledIxVM128
import IxCCAiur.Compression.Refine.H3.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMQrom
import IxCCAiur.Compression.Refine.H3.FrontendOuterE2E
import IxCCAiur.Compression.Refine.H3.ConstructiveMultiHopE2E
import IxCCAiur.Compression.Refine.H3.FrontendTiling2E2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMDlcOuterE2E
import IxCCAiur.Compression.Refine.H3.FrontendMultiHopE2E
import IxCCAiur.Compression.Refine.H3.ConstructiveMultiHopAllShapesE2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.H3.CompiledIxVMFullQrom
import IxCCAiur.Compression.Refine.H3.CompiledIxVMDlcWitness
import IxCCAiur.Compression.Refine.H3.CompressWrapMultiHopE2E
import IxCCAiur.Compression.Refine.H3.ShippedCompressWrapMultiHopE2E
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.IxVM.CompiledEndToEnd
import Ix.Cert.IxVMBridge.EndToEnd

/-! # The headline modules in one environment (`Refine.H3.Together`)

A build check with no declarations: the recursion and aggregation headlines
(`Refine.H3.CompiledE2E128`), the compiled IxVM headlines (`Refine.H3.CompiledIxVM128`,
`IxCCAiur.IxVM.CompiledEndToEnd`) and the hand-written IxVM's two-run theorem
(`Ix.Cert.IxVMBridge.EndToEnd`) import together, so that one module can state or compose them.
Their closures reach the kernel kits through two packages (`IxCK` and `IxVMRefinement`); a
declaration made in both fails this module's imports with "environment already contains". -/
