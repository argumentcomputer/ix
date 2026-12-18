module

public import IxCK.Kernel.Model.Inductives.StructRecKit
public import IxCK.Kernel.Model.Inductives.SumIntro
public import IxCK.Kernel.Model.Inductives.SumData
public import IxCK.Kernel.Model.Inductives.SumRecData
public import IxCK.Kernel.Model.Inductives.SumRecFrames
public import IxCK.Kernel.Model.Inductives.SumRecRead
public import IxCK.Kernel.Model.Inductives.SumStageCtor
public import IxCK.Kernel.Model.Inductives.SumStageFormer
public import IxCK.Kernel.Model.Inductives.DeclSum

public section

/-!
# Block library: constructor lists over an indexed family

The single-constructor library at a constructor list over an indexed
family: the sum leaves' bit validity (`SumIntro`), the constructors' data
and the constructor table (`SumData`, `SumRecData`), the recursor's
frames and reads (`SumRecFrames`, `SumRecRead`), the former's and the
constructors' stage walks (`SumStageFormer`, `SumStageCtor`) and the
pending/consed bookkeeping of a block's installs (`DeclSum`),
re-exported under one module.
-/
