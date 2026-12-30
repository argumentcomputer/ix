module
public import Cli
public import Ix.Cli.Compression
public import Ix.Cli.Options

/-! # `ix legacy setup`: Legacy BLS12-381 KZG Parameter Setup CLI

Points to the local Filecoin `challenge_19` cache read by the legacy BLS12-381 (`EP2`)
pairing demonstration (`docs/legacy-pairing.md`). Legacy BN254 (`EP3`) and its Aztec
Ignition SRS path were removed in Ix 0.6.0. -/

public section
namespace Ix.Cli.CompressionCmd

def resolveCurve (p : Cli.Parsed) : Except String String := do
  let explicit? := (p.flag? "curve").map (·.as! String)
  match explicit? with
  | none | some "bls12-381" | some "bls12_381" => pure "bls12-381"
  | some "bn254" =>
    throw "BN254 (EP3) was removed in Ix 0.6.0; use --bls12-381 (or production `ix compress`)"
  | some other =>
    throw s!"unknown compression curve {other}: expected bls12-381"

def runSetup (p : Cli.Parsed) : IO UInt32 := do
  try
    let _ ← IO.ofExcept (resolveCurve p)
    if p.hasFlag "dev-srs" then
      IO.eprintln "PARTIAL (development-only): known-trapdoor development KZG setup; nothing downloaded or verified (not production-secure; exiting 4)"
      return Ix.Cli.Options.exitPartial
    IO.eprintln "parameters: BLS12-381 reads the local Filecoin challenge_19 cache \
      (IX_KZG_FILECOIN_CACHE / IX_KZG_FILECOIN_MANIFEST), which the stages authenticate \
      when they load it; nothing to download"
    return 0
  catch e =>
    IO.eprintln s!"legacy setup: {e}"
    return 1

def setupCmd : Cli.Cmd := `[Cli|
  "setup" VIA runSetup;
  "Legacy BLS12-381 pairing endpoint setup (not supported in production; BN254/EP3 removed in Ix 0.6.0): configure public KZG parameters for BLS12-381 (~113b classical (limited by Cheon on Filecoin setup) / 0b PQ) via the local Filecoin challenge_19 cache. See docs/legacy-pairing.md."

  FLAGS:
    "curve" : String; "Legacy pairing curve backend: bls12-381 (default; ~113b classical (limited by Cheon on Filecoin setup))."
    "bls12-381"; "Select BLS12-381 (Filecoin challenge_19 SRS from local cache)."
    "dev-srs"; "Use a known-trapdoor development setup (not production-secure): nothing to install."
]

end Ix.Cli.CompressionCmd

end
