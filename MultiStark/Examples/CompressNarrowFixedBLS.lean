import MultiStark.CompressNarrowFixedBLS

/-! Exports the BLS12-381 fixed-key narrow compression stage for one pinned
packed CompressGL key: `compress_narrow_fixed_bls_export GL_KEY ARTIFACT`. -/
def main (args : List String) : IO Unit := do
  let [keyPath, out] := args
    | throw (IO.userError "usage: compress_narrow_fixed_bls_export GL_KEY ARTIFACT")
  let bytes ← MultiStark.NarrowFixedBLS.compilePackage (← IO.FS.readBinFile keyPath)
  Aiur.Artifact.write out bytes
  IO.println s!"Aiur BLS12-381 fixed-key narrow stage package: {bytes.size} bytes"
