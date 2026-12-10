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
import IxCCAiur.Compression.Refine.H3.CompiledIxVMShippedOuterQrom
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterExtract
import IxCCAiur.Compression.WireBridge.StrictGap
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.IxVM.CompiledEndToEnd

/-! # The headline modules in one environment (`Refine.H3.Together`)

A build check with no declarations verifying that all compiled end-to-end headline modules import
together without environment conflicts:
* recursion and aggregation (`Refine.H3.CompiledE2E128`),
* compiled IxVM leaf, aggregation PCD, 3-stage outer STARK, multi-hop (arbitrary `k`-hop, 4-hop,
  8-hop) `LeanTiling2V1` & `"ix/compress-wrap/v1\0"` `CompressWrap`/`FixedHop`, Shape-17/18 DLC
  outer & concrete `Sq8FibCert` witness, and 4-stage Frontend E2E modules
  (`Refine.H3.{CompiledIxVM128,CompiledIxVMAggrE2E,CompiledIxVMOuterE2E,FrontendOuterE2E,
  ConstructiveMultiHopE2E,FrontendTiling2E2E,CompiledIxVMDlcOuterE2E,FrontendMultiHopE2E,
  ConstructiveMultiHopAllShapesE2E,CompiledIxVMDlcWitness,CompressWrapMultiHopE2E}`),
* post-quantum standard-QRO single-circuit, multi-circuit, and full-stack modules
  (`Refine.H3.{CompiledIxVMQrom,CompiledIxVMOuterQrom,CompiledIxVMFullQrom}`),
* narrow outer refinements (`Refine.Outer.{StarkShrinkNarrowRefines,
  StarkShrinkNarrowCompressWrapRefines,StarkShrinkNarrowFixedHopRefines}`), and
* compiled Frontend and IxVM stacks (`IxCCAiur.Frontend.CompiledEndToEnd`,
  `IxCCAiur.IxVM.CompiledEndToEnd`).

The cross-compatibility check with the Aiur-authored `IxVM-A` two-run theorem
(`Ix.Cert.IxVMBridge.EndToEnd`) lives in `Tests/Ix/TogetherCompat.lean` so that
`IxCCAiur/IxCCAiur/Compression/Refine/H3/Together.lean` stays independent of the `IxVM-A`
endpoint tree. -/
