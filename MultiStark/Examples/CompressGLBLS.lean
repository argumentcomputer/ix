import MultiStark.CompressGLBLS

def main (args : List String) : IO Unit := do
  let path := args.headD "/tmp/ix-compress-gl-bls12-381.ixa"
  let bytes ← MultiStark.CompressGLBLS.compilePackage (!args.contains "--no-trace")
  Aiur.Artifact.write path bytes
  IO.println s!"CompressGL over BLS12-381: {bytes.size} bytes to {path}"
