module
public import Aiur.Ixon
import FormalAiurKeys
public import Ix.Address
public import Ix.Address.LegacyBlake3
public import IxCK.Ixon.Codec

/-! Content addressing of compiled Aiur artifacts (review item F3).

Lean's exporters write packages in Ixon serialization (`Aiur.Artifact`); an
artifact's identity is the BLAKE3 digest of its file. `ix` prints the digest of
every artifact it uses, checks it against a pinned digest when one is given
(`--aiur-artifact-digest` or `--aggr-artifact-digest`), and caches exported artifacts by it:
`.lake/aiur/{target}-{digest}.ixa`, with `{target}-{key}.ref` recording the
digest exported for a source key. Rust hosts verify content-addressed names
on load (`aiur::artifact::read`), so a cached artifact that no longer matches
its digest fails closed on both sides. -/

public section
namespace Ix.AiurArtifact

def packageMagic : ByteArray := "IXAIURP\x00".toUTF8
def extension : String := "ixa"

/-- **The release's artifacts**: the BLAKE3 digests of the IxVM and aggregation
artifacts this release's keys are derived from, set when the release keys are
generated, next to the compression constants (`ROOT_VK_BLAKE3`,
`STATEMENT_PREFIX`). An artifact is admitted against them unless the caller pins
another digest explicitly. `none`: a development build, which admits the artifact
it is given and says so. -/
def releaseDigest? : String → Option String
  | "IX_AIUR_ARTIFACT" => none
  | "IX_AGGR_ARTIFACT" => none
  | _ => none

/-- The digest pinned for an artifact: the explicit `--{flag}-digest` CLI flag, else the
release's (`releaseDigest?`). Environment variable `*_DIGEST` overrides are ignored so
environment variables cannot substitute digest pins. -/
def expected (flagDigest : Option String) (env : String) : IO (Option String) := do
  if let some digest := flagDigest then return some digest
  return releaseDigest? env

/-- Report matching embedded identities without granting key admission.
The caller still validates the program, key and entry for the selected route. -/
private def recordedProgram? (target digest : String) : Option String :=
  let programs := match target with
    | "ixvm" => ["ixvm", "ixvm-a", "ixvm-c"]
    | "stark-export" => ["aggregation-v7"]
    | "stark-export-fixed-ixvm" => ["aggregation-v7-c", "aggregation-v7-a"]
    | _ => []
  (Ix.FormalAiurKeys.text.splitOn "\n").findSome? fun line =>
    match line.splitOn " " with
    | program :: identity :: _ =>
      if programs.contains program && identity == digest then some program else none
    | _ => none

/-- The compiler identity and program digest determine the source reference.
Both hash steps use the same 32-byte BLAKE3 as the Rust artifact reader. -/
def sourceKey (compiler : ByteArray) (program : String) : AddressV05 :=
  AddressV05.blake3 ((AddressV05.blake3 compiler).hash ++ program.toUTF8)

private def packageDigest (path : String) : IO AddressV05 := do
  let bytes ← IO.FS.readBinFile path
  unless (bytes.extract 0 packageMagic.size).data == packageMagic.data do
    throw (IO.userError s!"{path} is not a compiled Aiur package")
  return AddressV05.blake3 bytes

private def checkPin (target path : String) (digest : AddressV05)
    (expected : Option String) : IO Unit := do
  IO.eprintln s!"[aiur] {target} artifact {path}: blake3 {digest}"
  match expected with
  | some expected =>
    unless toString digest == expected do
      throw (IO.userError s!"{target} artifact {path} has digest {digest}, but {expected} is pinned")
  | none =>
    match recordedProgram? target (toString digest) with
    | some program => IO.eprintln s!"[aiur] artifact matches {program} in tools/formal-aiur.keys"
    | none => IO.eprintln s!"[aiur] warning: {target} artifact has no matching release digest"

/-- Check the package magic and the optional BLAKE3 pin on the same bytes. -/
def admit (target path : String) (expected : Option String := none) : IO AddressV05 := do
  let digest ← packageDigest path
  checkPin target path digest expected
  return digest

private def writeAtomically (path : System.FilePath) (text : String) : IO Unit := do
  let tmp := System.FilePath.mk s!"{path}.tmp.{← IO.Process.getPID}.{← IO.monoNanosNow}"
  try
    IO.FS.writeFile tmp text
    IO.FS.rename tmp path
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

/-- Read-only lookup of a cached artifact in `directory` for `target` under the
source `key`: resolves `{target}-{key}.ref` → `{target}-{digest}.ixa`, verifies
that the cached file hashes to `digest` (failing closed on corruption or a
malformed ref digest), and admits it against `expected`. Returns `none` on a
genuine cache miss without creating directories or writing files. -/
def cachedReadOnly? (directory : System.FilePath) (target : String) (key : AddressV05)
    (expected : Option String) : IO (Option String) := do
  let ref := directory / s!"{target}-{key}.ref"
  unless ← ref.pathExists do return none
  let digest := (← IO.FS.readFile ref).trimAscii.toString
  unless (AddressV05.fromString digest).map toString == some digest do
    throw (IO.userError s!"cached artifact ref {ref} has invalid BLAKE3 digest")
  let path := directory / s!"{target}-{digest}.{extension}"
  unless ← path.pathExists do return none
  let actual ← packageDigest path.toString
  unless toString actual == digest do
    throw (IO.userError s!"cached artifact {path} hashes to {actual}, not its digest; delete it to export again")
  checkPin target path.toString actual expected
  return some path.toString

/-- The artifact cached in `directory` for `target` under the source `key`,
exported with `exportTo` (which writes the path it is given) when none is cached.
A cached artifact must still hash to the digest it is filed under, or this
fails closed; delete it to export again. The result is admitted against
`expected`. -/
def cached (directory : System.FilePath) (target : String) (key : AddressV05)
    (expected : Option String) (exportTo : System.FilePath → IO Unit) : IO String := do
  IO.FS.createDirAll directory
  if let some path ← cachedReadOnly? directory target key expected then
    return path
  let ref := directory / s!"{target}-{key}.ref"
  let file := fun (digest : String) => directory / s!"{target}-{digest}.{extension}"
  IO.eprintln s!"[aiur] compiling {target} with the verified Aiur compiler and exporting the \
    artifact to {directory}; this runs once per source revision and takes several minutes \
    (`lake build ix` does it ahead of time)"
  let tmp := directory / s!"{target}-{key}.tmp.{← IO.Process.getPID}.{← IO.monoNanosNow}"
  try
    exportTo tmp
    -- Validate the temporary export before publishing either cache name.
    let digest ← packageDigest tmp.toString
    let path := file (toString digest)
    checkPin target path.toString digest expected
    IO.FS.rename tmp path
    writeAtomically ref s!"{digest}\n"
    return path.toString
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

end Ix.AiurArtifact
end
