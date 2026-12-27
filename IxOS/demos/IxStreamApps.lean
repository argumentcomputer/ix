import IxOS.Stream

/-!
# 100% Pure Ix Typed Zero-Copy Stream Pipeline SIPs (`IxStreamApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `lake -d IxOS env ix compile` ->
`ixcc --ixos` -> `ixos-compile pack` (**ZERO C in any pipeline stage!**).

Imports `IxOS.Stream` (`StreamMsg`, `asciiUpperBytes`, `runFsSource`, `runStreamMap`,
`runStreamPass`, `runStreamStatsSink`, `runFsSink`, `runFsSourceDyn`, `runStreamGrepDyn`,
`runFsSinkDyn`, `runStreamTee`) to define 10 composable pure-Ix stages that run concurrently
across worker cores over Monitor-typed `Chan StreamMsg` channels (pinned by real 256-bit
α-invariant Ixon v5 hash `eab94a63..3c70`):

1. `IxStreamMod.srcHelloStep` (`ix-src-hello`): streams `hello.txt` from attenuated `DirCap` → `StreamOut`.
2. `IxStreamMod.srcBigStep` (`ix-src-big`): streams 10,000B `big_ix.txt` across 3 chunks → `StreamOut`.
3. `IxStreamMod.upperStep` (`ix-upper`): concurrent ASCII-uppercase transform (`StreamIn` → `StreamOut`).
4. `IxStreamMod.passStep` (`ix-pass`): **zero-copy `PF_R` passthrough** (`StreamIn` → `StreamOut`, 0 bytes copied!).
5. `IxStreamMod.wcStep` (`ix-wc`): streaming `TextStats` verifier (`StreamIn` → `tag=631/632/633`).
6. `IxStreamMod.saveStep` (`ix-save`): streaming FS writer (`StreamIn` → `out_stream.txt`, `EACCES` on RO!).
7. `IxStreamMod.catStep` (`ix-cat`): parameterized FS source (`StreamConfig.file path` → `DirCap` → `StreamOut`).
8. `IxStreamMod.grepStep` (`ix-grep`): parameterized chunk-invariant streaming line grep (`StreamConfig.pattern needle`).
9. `IxStreamMod.saveDynStep` (`ix-save-to`): parameterized FS writer (`StreamConfig.file path` → `DirCap`, `EACCES` on RO!).
10. `IxStreamMod.teeStep` (`ix-tee`): **zero-copy `PF_R` 1→2 fan-out** (`StreamIn` → `StreamOut A` & `StreamOut B`).
-/

namespace IxStreamMod

open IxOS.Fs
open IxOS.Stream

/-- Stage 1a: Stream `hello.txt` from `DirCap` (`ch0/ch1`) to `StreamOut` (`ch2`). -/
def srcHelloStep (st : FsSrcState) (ev : BridgeActorEvent) : BridgeActorStep FsSrcState :=
  runFsSource "hello.txt" st ev

/-- Stage 1b: Stream multi-chunk `big_ix.txt` (10,000B, 3 chunks) from `DirCap` to `StreamOut`. -/
def srcBigStep (st : FsSrcState) (ev : BridgeActorEvent) : BridgeActorStep FsSrcState :=
  runFsSource "big_ix.txt" st ev

/-- Stage 2a: Transform `StreamIn` (`ch0`) → uppercase ASCII → `StreamOut` (`ch1`). -/
def upperStep (st : MapState) (ev : StreamActorEvent) : StreamActorStep MapState :=
  runStreamMap asciiUpperBytes st ev

/-- Stage 2b: Zero-copy `PF_R` passthrough `StreamIn` (`ch0`) → `StreamOut` (`ch1`). -/
def passStep (st : PassState) (ev : StreamActorEvent) : StreamActorStep PassState :=
  runStreamPass st ev

/-- Stage 3a: Streaming `TextStats` verifier (`StreamIn` `ch0`, verifies `eof` totals). -/
def wcStep (st : StatsSinkState) (ev : StreamActorEvent) : StreamActorStep StatsSinkState :=
  runStreamStatsSink st ev

/-- Stage 3b: Streaming FS sink (`StreamIn` `ch0`, `DirCap` `ch2=req/ch1=resp` → `out_stream.txt`). -/
def saveStep (st : FsSinkState) (ev : BridgeActorEvent) : BridgeActorStep FsSinkState :=
  runFsSink "out_stream.txt" st ev

/-- Stage 1c: Parameterized FS source (`okCfg (StreamConfig.file path)` → `DirCap` → `StreamOut`). -/
def catStep (st : FsSrcDynState) (ev : BridgeActorEvent) : BridgeActorStep FsSrcDynState :=
  runFsSourceDyn st ev

/-- Stage 2c: Parameterized chunk-invariant streaming line grep (`okCfg (StreamConfig.pattern needle)`). -/
def grepStep (st : GrepDynState) (ev : StreamActorEvent) : StreamActorStep GrepDynState :=
  runStreamGrepDyn st ev

/-- Stage 3c: Parameterized FS sink (`okCfg (StreamConfig.file path)` → `StreamIn` → `DirCap`). -/
def saveDynStep (st : FsSinkDynState) (ev : BridgeActorEvent) : BridgeActorStep FsSinkDynState :=
  runFsSinkDyn st ev

/-- Stage 2d: Zero-copy `PF_R` 1→2 fan-out (`StreamIn` `ch0` → `StreamOut` `ch1` & `ch2`). -/
def teeStep (st : TeeState) (ev : StreamActorEvent) : StreamActorStep TeeState :=
  runStreamTee st ev

end IxStreamMod
