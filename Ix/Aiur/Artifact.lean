module
public import Aiur.Ixon
import FormalAiurKeys
public import Ix.Address
public import IxCK.Ixon.Codec
meta import IxCK.Ixon.Codec
meta import Aiur.Ixon

/-! Content addressing of compiled Aiur artifacts (review item F3).

Lean's exporters write packages in Ixon serialization (`Aiur.Artifact`); an
artifact's identity is the BLAKE3 digest of its file. `ix` prints the digest of
every artifact it uses, checks it against a pinned digest when one is given
(`--aiur-artifact-digest`, `IX_AIUR_ARTIFACT_DIGEST` and their aggregation
counterparts), and caches exported artifacts by it:
`.lake/aiur/{target}-{digest}.ixa`, with `{target}-{key}.ref` recording the
digest exported for a source key. Rust hosts verify content-addressed names
on load (`aiur::artifact::read`), so a cached artifact that no longer matches
its digest fails closed on both sides. -/

public section
namespace Ix.AiurArtifact

/-- The Aiur package carries its own copy of Ixon's TagN integer code; it must
write exactly the bytes `Ixon.putTagN 0 0` writes. -/
private def tagNSamples : List UInt64 :=
  [0, 1, 127, 128, 129, 16511, 16512, 16513, 82047, 82048, 82049, 16859263,
   16859264, 16859265, 4311826559, 4311826560, 4311826561, 0xFFFFFFFFFFFFFFFE,
   0xFFFFFFFFFFFFFFFF]

#guard tagNSamples.all fun v =>
  (Aiur.Ixon.tagN0 .empty v).data == (Ixon.runPut (Ixon.putTagN 0 0 v)).data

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
    | "ixvm" => ["ixvm", "ixvm-a"]
    | "stark-export" => ["verifier", "aggregation"]
    | "stark-export-fixed-ixvm" => ["aggregation-c", "aggregation-a"]
    | _ => []
  (Ix.FormalAiurKeys.text.splitOn "\n").findSome? fun line =>
    match line.splitOn " " with
    | program :: identity :: _ =>
      if programs.contains program && identity == digest then some program else none
    | _ => none

/-- Admit the compiled package at `path` for use: check that it is one, print
its digest, and refuse it when it differs from the `expected` digest. -/
def admit (target : String) (path : String) (expected : Option String := none) :
    IO Address := do
  let bytes ← IO.FS.readBinFile path
  unless (bytes.extract 0 packageMagic.size).data == packageMagic.data do
    throw (IO.userError s!"{path} is not a compiled Aiur package")
  let digest := Address.blake3 bytes
  IO.eprintln s!"[aiur] {target} artifact {path}: blake3 {digest}"
  match expected with
  | some expected =>
    unless toString digest == expected do
      throw (IO.userError s!"{target} artifact {path} has digest {digest}, but {expected} is pinned")
  | none =>
    match recordedProgram? target (toString digest) with
    | some program => IO.eprintln s!"[aiur] artifact matches {program} in tools/formal-aiur.keys"
    | none => IO.eprintln s!"[aiur] warning: {target} artifact has no matching release digest"
  return digest

private def writeAtomically (path : System.FilePath) (text : String) : IO Unit := do
  let tmp := System.FilePath.mk s!"{path}.tmp.{← IO.Process.getPID}.{← IO.monoNanosNow}"
  try
    IO.FS.writeFile tmp text
    IO.FS.rename tmp path
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

/-- The artifact cached in `directory` for `target` under the source `key`,
exported with `exportTo` (which writes the path it is given) when none is cached.
A cached artifact must still hash to the digest it is filed under, or this
fails closed; delete it to export again. The result is admitted against
`expected`. -/
def cached (directory : System.FilePath) (target : String) (key : Address)
    (expected : Option String) (exportTo : System.FilePath → IO Unit) : IO String := do
  IO.FS.createDirAll directory
  let ref := directory / s!"{target}-{key}.ref"
  let file := fun (digest : String) => directory / s!"{target}-{digest}.{extension}"
  if ← ref.pathExists then
    let digest := (← IO.FS.readFile ref).trimAscii.toString
    let path := file digest
    if ← path.pathExists then
      let actual := Address.blake3 (← IO.FS.readBinFile path)
      unless toString actual == digest do
        throw (IO.userError s!"cached artifact {path} hashes to {actual}, not its digest; delete it to export again")
      let _ ← admit target path.toString expected
      return path.toString
  IO.eprintln s!"[aiur] compiling {target} with the verified Aiur compiler and exporting the \
    artifact to {directory}; this runs once per source revision and takes several minutes \
    (`lake build ix` does it ahead of time)"
  let tmp := directory / s!"{target}-{key}.tmp.{← IO.Process.getPID}.{← IO.monoNanosNow}"
  try
    exportTo tmp
    let digest := Address.blake3 (← IO.FS.readBinFile tmp)
    let path := file (toString digest)
    IO.FS.rename tmp path
    writeAtomically ref s!"{digest}\n"
    let _ ← admit target path.toString expected
    return path.toString
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

end Ix.AiurArtifact
end
