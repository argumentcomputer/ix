module
public import Cli
public import Ix.Cli.Compression

/-! # `ix compress setup`: Legacy KZG Parameter Setup CLI

Installs and authenticates public KZG parameters read by the legacy pairing Aiur compression
stages (`docs/legacy-pairing.md`): for BN254 downloads and verifies the released Aztec
Ignition SRS against its pinned SHA-256; for BLS12-381 points to the local Filecoin
`challenge_19` cache authenticated by the stages on load. -/

public section
namespace Ix.Cli.CompressionCmd

/-- Download `url` to `path` through a `.part` file, resuming a partial one. -/
private def download (url : String) (path : System.FilePath) : IO Unit := do
  let part := path.toString ++ ".part"
  let status ← (← IO.Process.spawn {
    cmd := "curl"
    args := #["-fL", "--retry", "5", "--retry-all-errors", "-C", "-",
              "--progress-bar", "-o", part, url]
    stdin := .null, stdout := .inherit, stderr := .inherit
  }).wait
  if status != 0 then
    throw <| IO.userError s!"curl exited with {status} downloading {url}"
  IO.FS.rename part path

/-- The published gnark-format SRS selected during release preparation. The
directory and file names are the ones `IX_PARAMS_DIR` lookup expects
(`ix_proof_compression::kzg::setup`). -/
private def ignitionRelease := "bn254-ignition-main-197"
private def ignitionFile := "srs.bin"

/-- `IX_PARAMS_DIR`, else `~/.ix/compression/params`. -/
private def parametersDir : IO System.FilePath := do
  if let some dir ← IO.getEnv "IX_PARAMS_DIR" then return dir
  return (← StoreIO.toIO Store.getHomeDir) / ".ix/compression/params"

private def resolveSetupCurve (p : Cli.Parsed) : Except String String := do
  let hasBn := p.hasFlag "bn254"
  let hasBls := p.hasFlag "bls12-381"
  if hasBn && hasBls then
    throw "choose at most one of --bn254 and --bls12-381"
  let explicit? := (p.flag? "curve").map (·.as! String)
  let normalized? ← match explicit? with
    | none => pure none
    | some "bn254" => pure (some "bn254")
    | some "bls12-381" | some "bls12_381" => pure (some "bls12-381")
    | some other =>
      throw s!"unknown compression curve {other}: expected bn254 or bls12-381"
  match hasBn, hasBls, normalized? with
  | true, false, some "bls12-381" => throw "--bn254 conflicts with --curve bls12-381"
  | false, true, some "bn254" => throw "--bls12-381 conflicts with --curve bn254"
  | false, true, _ => pure "bls12-381"
  | true, false, _ => pure "bn254"
  | false, false, some c => pure c
  | false, false, none => pure "bn254"
  | true, true, _ => throw "choose at most one of --bn254 and --bls12-381"

def runSetup (p : Cli.Parsed) : IO UInt32 := do
  try
    let curve ← IO.ofExcept (resolveSetupCurve p)
    if p.hasFlag "dev-kzg-srs" then
      IO.eprintln "parameters: development setup, nothing to download"
    else if curve == "bls12-381" then
      IO.eprintln "parameters: BLS12-381 reads the local Filecoin challenge_19 cache \
        (IX_KZG_FILECOIN_CACHE / IX_KZG_FILECOIN_MANIFEST), which the stages authenticate \
        when they load it; nothing to download"
    else
      let path ← match ← IO.getEnv "IX_KZG_SRS" with
        | some srs =>
          IO.eprintln "parameters: IX_KZG_SRS is set and replaces the release SRS"
          pure (System.FilePath.mk srs)
        | none =>
          let target := (← parametersDir) / ignitionRelease
          IO.FS.createDirAll target
          let path := target / ignitionFile
          if ← path.pathExists then
            IO.eprintln s!"parameters: {path} present"
          else
            match ← IO.getEnv "IX_KZG_SRS_URL" with
            | some baseUrl =>
              let url := if baseUrl.endsWith "/" then s!"{baseUrl}{ignitionFile}" else s!"{baseUrl}/{ignitionFile}"
              IO.eprintln s!"parameters: downloading {url}"
              download url path
            | none =>
              throw <| IO.userError s!"legacy BN254 Ignition SRS not found at {path}; \
                set IX_KZG_SRS to a local copy or IX_KZG_SRS_URL to a mirror base URL \
                (production proofs use `ix compress --stark` / `--stark-zk` with no SRS)"
          pure path
      IO.eprintln s!"parameters: checking {path} against the pinned Ignition SHA-256"
      Compression.checkIgnitionSrs path.toString
      IO.eprintln s!"parameters: {path} is the released Ignition SRS"
    return 0
  catch e =>
    IO.eprintln s!"compress setup: {e}"
    return 1

def setupCmd : Cli.Cmd := `[Cli|
  "setup" VIA runSetup;
  "Legacy pairing endpoint setup (not supported in production): install the public KZG parameters the legacy Aiur compression stages read. BN254 (~100b classical / 0b PQ): download the released Aztec Ignition SRS (4.3 GB, public) into IX_PARAMS_DIR (default ~/.ix/compression/params) if missing, or use IX_KZG_SRS, and check the file against its pinned SHA-256. BLS12-381 (~113b classical (limited by Cheon on Filecoin setup) / 0b PQ, EIP-2537): the stages read a local Filecoin challenge_19 cache; nothing is downloaded. See docs/legacy-pairing.md."

  FLAGS:
    "curve" : String; "Legacy pairing curve backend (not supported in production): bn254 (default, ~100b classical / 0b PQ) or bls12-381 (~113b classical (limited by Cheon on Filecoin setup) / 0b PQ)."
    "bn254"; "Legacy pairing endpoint (not supported in production): install BN254 parameters (Aztec Ignition SRS)."
    "bls12-381"; "Legacy pairing endpoint (not supported in production): select BLS12-381 (Filecoin challenge_19 SRS, read from a local cache)."
    "dev-kzg-srs"; "Use a known-trapdoor development setup (not production-secure): nothing to install."
]

end Ix.Cli.CompressionCmd

end
