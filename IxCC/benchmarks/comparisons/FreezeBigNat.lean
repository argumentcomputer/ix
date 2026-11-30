import IxCC.BigNat.Bootstrap

/-! Freeze IxCC's BigNat runtime library once for a session, so that every
`ixcc-bignat` row compiles against the same recorded closure
(`ixcc compile --bignat --bignat-lib DIR/bignat-bootstrap.json`) instead of
`ixcc` freezing a fresh one into `/tmp` per compile. It runs the same
freezer, with the same configuration, as `ixcc compile --bignat` does
without a library (`IxCC.Cli.loadBigNatLib`).

    lake -d IxCC env lean --run IxCC/benchmarks/comparisons/FreezeBigNat.lean IX OUTDIR

from the repository root, with IX the branch's `ix` (`lake build ix`). -/

open IxCC.BigNat.Bootstrap System

def main (args : List String) : IO UInt32 := do
  let [ix, out] := args
    | IO.eprintln "usage: FreezeBigNat IX OUTDIR"; return 2
  let ixcc ← IO.FS.realPath "IxCC"
  let lib ← freezeClosure
    { ix := ← IO.FS.realPath ix
    , sourceFile := "IxCC/BigNat/Entry.lean"
    , outDir := out
    , cwd := some ixcc
    , includeLimbEqns := false
    , ops := SlowPathOp.numericOps }
  IO.println s!"froze the BigNat library: {lib.closureBytes.size} B closure, ix {lib.ixVersion}, \
    {(FilePath.mk out) / "bignat-bootstrap.json"}"
  return 0
