import Lake
open System Lake DSL

/-!
# IxOS Package (`lakefile.lean`)

- `IxOS`, `IxOSTests`, `ixos-tests`, `IxOSCompile`, and `ixos-compile` are **100% pure Lean**
  (`Init`-only for `IxOS` core + proofs; zero C/FFI linkage).
- `ixosd` (multi-core living runtime daemon) and `ixosctl` (Unix-socket control CLI) link the
  minimal POSIX C11 + x86-64 GAS platform tender (`libixos_tender.a`), isolated strictly in
  `IxOS/tender/` so nothing in `IxOS`, `IxCC`, or `Ix` gains any native dependency.
-/

package «ix-os» where
  version := v!"0.1.0"

@[default_target]
lean_lib IxOS where
  roots := #[`IxOS]

lean_lib IxOSTests where
  roots := #[`IxOSTests]

lean_exe «ixos-tests» where
  root := `IxOSTests.Main

lean_lib IxOSCompile where
  roots := #[`IxOS.ElfPack, `IxOS.StandaloneElf, `IxOS.NativeCompile, `IxOS.ElfPackSip, `IxOSCompile.Main]

lean_exe «ixos-compile» where
  root := `IxOSCompile.Main

lean_lib IxOSDaemon where
  roots := #[`IxOSDaemon.TenderFfi, `IxOSDaemon.Main]

lean_lib IxOSCtl where
  roots := #[`IxOSCtl.Main]

/-! ## Minimal Stage 1 Linux Multi-Core Platform Tender (`libixos_tender.a`) -/

target tender_o pkg : FilePath := do
  let oFile := pkg.buildDir / "tender" / "tender.o"
  let srcJob ← inputTextFile <| pkg.dir / "tender" / "tender.c"
  let hdrJob ← inputTextFile <| pkg.dir / "tender" / "ixos_abi.h"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-I", (pkg.dir / "tender").toString]
  let flags := #["-O2", "-fPIC", "-Wall", "-Wextra", "-pthread"]
  buildO oFile (← srcJob.bindM fun s => hdrJob.mapM fun _ => pure s) weakArgs flags "cc"

target blake3_mini_o pkg : FilePath := do
  let oFile := pkg.buildDir / "tender" / "blake3_mini.o"
  let srcJob ← inputTextFile <| pkg.dir / "tender" / "blake3_mini.c"
  buildO oFile srcJob #[] #["-O2", "-fPIC", "-Wall", "-Wextra"] "cc"

target trampoline_o pkg : FilePath := do
  let oFile := pkg.buildDir / "tender" / "trampoline.o"
  let srcJob ← inputTextFile <| pkg.dir / "tender" / "trampoline.S"
  buildO oFile srcJob #[] #["-fPIC"] "cc"

target ixos_tender pkg : FilePath := do
  let libFile := pkg.buildDir / "lib" / nameToStaticLib "ixos_tender"
  let o1 ← tender_o.fetch
  let o2 ← blake3_mini_o.fetch
  let o3 ← trampoline_o.fetch
  buildStaticLib libFile #[o1, o2, o3]

lean_exe ixosd where
  root := `IxOSDaemon.Main
  moreLinkObjs := #[ixos_tender]
  moreLinkArgs := #["-lpthread"]

lean_exe ixosctl where
  root := `IxOSCtl.Main
  moreLinkObjs := #[ixos_tender]
  moreLinkArgs := #["-lpthread"]
