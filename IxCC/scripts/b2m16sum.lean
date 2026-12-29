import IxCC.Crypto.B2M16

/-! Compute canonical 64-byte (128 lowercase hex) `B2M16` Merkle root digests (`IxCC.Crypto.B2M16.root`)
for one or more files. -/

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: b2m16sum <file>..."
    return 2
  for path in args do
    let bytes ← IO.FS.readBinFile path
    let digest := IxCC.Crypto.B2M16.root bytes
    IO.println s!"{digest.toHex}  {path}"
  return 0
