import IxCC.BigNat.Bootstrap
import IxCC.Rt.BigNat.Link
import IxCC.Recheck.BigNatReplayCore

/-! Freeze and pre-compile IxCC's BigNat runtime library once for a session, so
that every `ixcc-bignat` / `ixcc-bignat-opt` row compiles against the same
recorded library instead of re-freezing into `/tmp` and re-compiling
`Rt.BigNat.compileLibrary` on every fixture compile.

Emits both:
- `OUTDIR/bignat-bootstrap.json` (`"ixcc/bignat-bootstrap/1"`): the frozen
  closure of `IxCC/BigNat/Entry.lean` (identical configuration to
  `IxCC.Cli.loadBigNatLib`).
- `OUTDIR/bignat-compiled.json` (`"ixcc/bignat-compiled/1"`): the pre-compiled
  `Rt.BigNat.CompiledBigNatLib` JSON accepted directly by
  `ixcc compile --bignat --bignat-lib OUTDIR/bignat-compiled.json`.

Run from the repository root, with IX the branch's `ix` (`lake build ix`):

    lake -d IxCC env lean --run IxCC/benchmarks/comparisons/FreezeBigNat.lean IX OUTDIR -/

open IxCC.BigNat.Bootstrap System

def main (args : List String) : IO UInt32 := do
  let [ix, out] := args
    | IO.eprintln "usage: FreezeBigNat IX OUTDIR"; return 2
  let ixcc ← IO.FS.realPath "IxCC"
  let outDir := FilePath.mk out
  let lib ← freezeClosure
    { ix := ← IO.FS.realPath ix
    , sourceFile := "IxCC/BigNat/Entry.lean"
    , outDir := outDir
    , cwd := some ixcc
    , includeLimbEqns := false
    , ops := SlowPathOp.numericOps }
  let bootstrapPath := outDir / "bignat-bootstrap.json"
  IO.println s!"froze the BigNat bootstrap library: {lib.closureBytes.size} B closure, ix {lib.ixVersion}, {bootstrapPath}"
  match IxCC.Rt.BigNat.compileLibrary lib with
  | .error e =>
    IO.eprintln s!"FreezeBigNat: Rt.BigNat.compileLibrary failed: {e}"
    return 1
  | .ok compiled =>
    let compiledPath := outDir / "bignat-compiled.json"
    let compiledJson := IxCC.Recheck.BigNatReplay.Codec.compiledLibFileJson compiled
    IO.FS.writeFile compiledPath (compiledJson.compress ++ "\n")
    IO.println s!"pre-compiled the BigNat library ({compiled.funcs.length} LIR funcs): {compiledPath}"
    return 0
