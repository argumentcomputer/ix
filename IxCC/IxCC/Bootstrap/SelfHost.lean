import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.V3EnvCodec
import IxCC.Bootstrap.SelfHost.LamCodec
import IxCC.Bootstrap.SelfHost.SrcCodec
import IxCC.Bootstrap.SelfHost.HintsCodec
import IxCC.Bootstrap.SelfHost.AnfCodec
import IxCC.Bootstrap.SelfHost.FirCodec
import IxCC.Bootstrap.SelfHost.ShapeCodec
import IxCC.Bootstrap.SelfHost.CfgCodec
import IxCC.Bootstrap.SelfHost.CfgRawCodec
import IxCC.Bootstrap.SelfHost.LirCodec
import IxCC.Bootstrap.SelfHost.XvCodec
import IxCC.Bootstrap.SelfHost.XlCodec
import IxCC.Bootstrap.SelfHost.RelAnnotate
import IxCC.Bootstrap.SelfHost.SrcEqnClean
import IxCC.Bootstrap.SelfHost.EraseClean
import IxCC.Bootstrap.SelfHost.AnfWalkClean
import IxCC.Bootstrap.SelfHost.RtLowerClean
import IxCC.Bootstrap.SelfHost.LirOptClean
import IxCC.Bootstrap.SelfHost.SelectClean
import IxCC.Bootstrap.SelfHost.AllSlotsClean
import IxCC.Bootstrap.SelfHost.AllocClean
import IxCC.Bootstrap.SelfHost.ValidateClean
import IxCC.Bootstrap.SelfHost.StackingClean
import IxCC.Bootstrap.SelfHost.StageIxonDecode
import IxCC.Bootstrap.SelfHost.StageAutoHints
import IxCC.Bootstrap.SelfHost.StageReadConsts
import IxCC.Bootstrap.SelfHost.StageNatLibCheck
import IxCC.Bootstrap.SelfHost.StageSrcTablePrim
import IxCC.Bootstrap.SelfHost.StageSrcTableEqn
import IxCC.Bootstrap.SelfHost.StageSrcRel
import IxCC.Bootstrap.SelfHost.StageErase
import IxCC.Bootstrap.SelfHost.StageAnfConvert
import IxCC.Bootstrap.SelfHost.StageAnfShrink
import IxCC.Bootstrap.SelfHost.StageAnfSpec
import IxCC.Bootstrap.SelfHost.StageDefun
import IxCC.Bootstrap.SelfHost.StageDefunNarrow
import IxCC.Bootstrap.SelfHost.StageFirLower
import IxCC.Bootstrap.SelfHost.StageFirOpt
import IxCC.Bootstrap.SelfHost.StageShapeBox
import IxCC.Bootstrap.SelfHost.StageShapeBoxPacked
import IxCC.Bootstrap.SelfHost.StageOwnPlan
import IxCC.Bootstrap.SelfHost.StageOwnPlanArr
import IxCC.Bootstrap.SelfHost.StagePtrEq
import IxCC.Bootstrap.SelfHost.StageArrConsume
import IxCC.Bootstrap.SelfHost.StageRtLir
import IxCC.Bootstrap.SelfHost.StageLirOptLocal
import IxCC.Bootstrap.SelfHost.StageLirOptStructA
import IxCC.Bootstrap.SelfHost.StageLirOptStructB
import IxCC.Bootstrap.SelfHost.StageSelect
import IxCC.Bootstrap.SelfHost.StageRegAlloc
import IxCC.Bootstrap.SelfHost.StageEmit
import IxCC.Bootstrap.SelfHost.StageExe

/-!
# Self-Hosted 32-Stage `IxCC` Compiler (`IxCC.Bootstrap.SelfHost`)

Decoupled pure-Ix self-hosting compilation pipeline (`Stage 0 .. Stage 31`) compiled by
`ixcc` itself into 32 zero-undefined-symbol relocatable x86-64 ELF64 objects and linked
into a standalone static zero-libc x86-64 ELF64 executable (`ixcc-gen1` → `ixcc-gen2` ==
`ixcc-gen3` bit-for-bit fixpoint).

Built via `lake -d IxCC build IxCCSelfHost` and `IxCC/scripts/selfhost-ixcc.sh`.
-/
