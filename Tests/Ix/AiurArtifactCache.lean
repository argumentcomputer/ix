import Ix.Aiur.Artifact

/-! Public package framing only. The bytes need no executable program because
the artifact cache checks the magic and file digest before program loading. -/

namespace Tests.Ix.AiurArtifactCache

open _root_.Ix.AiurArtifact

private def reject {α : Type} (needle : String) (act : IO α) : IO Unit := do
  match ← act.toBaseIO with
  | .ok _ => throw (IO.userError s!"expected failure containing {needle}")
  | .error e =>
    unless (toString e).contains needle do
      throw (IO.userError s!"expected failure containing {needle}, got {e}")

def run : IO UInt32 := do
  let compiler := "compiler identity".toUTF8
  let program := "program digest"
  let key := sourceKey compiler program
  let keyWant := AddressV05.blake3Pure ((AddressV05.blake3Pure compiler).hash ++ program.toUTF8)
  unless key == keyWant && (toString key).length == 64 do
    throw (IO.userError "artifact reference did not use BLAKE3 for both hash steps")
  let bytes := packageMagic ++ "fixture".toUTF8
  let digest := toString (AddressV05.blake3Pure bytes)
  let wrong := toString AddressV05.zero
  IO.FS.withTempDir fun dir => do
    let cache := dir / "cache"
    let ref := cache / s!"ixvm-{key}.ref"
    let file := cache / s!"ixvm-{digest}.ixa"
    let read := cachedReadOnly? cache "ixvm" key
    let populate := cached cache "ixvm" key
    let emit := fun path => IO.FS.writeBinFile path bytes
    let forbidden : System.FilePath → IO Unit := fun _ =>
      throw (IO.userError "unexpected artifact export")

    unless (← read (some digest)).isNone do
      throw (IO.userError "artifact cache hit in an absent directory")
    if ← cache.pathExists then
      throw (IO.userError "read-only lookup created its directory")
    -- Failed exports must leave no artifact, reference or temporary file.
    reject "is pinned" (populate (some wrong) emit)
    reject "not a compiled Aiur package" (populate none fun tmp =>
      IO.FS.writeBinFile tmp "bad magic".toUTF8)
    unless (← cache.readDir).isEmpty do
      throw (IO.userError "failed artifact admission published files")

    -- A dangling reference cannot authorize a write during verification.
    let old := s!"{wrong}\n"
    IO.FS.writeFile ref old
    unless (← read none).isNone do
      throw (IO.userError "dangling reference was accepted")
    reject "is pinned" (populate (some wrong) emit)
    unless (← IO.FS.readFile ref) == old && (← cache.readDir).size == 1 do
      throw (IO.userError "failed admission changed the old reference or published bytes")

    let path ← populate (some digest) emit
    unless path == file.toString && (← IO.FS.readFile ref) == s!"{digest}\n" do
      throw (IO.userError "artifact or reference is not named by its BLAKE3 digest")
    unless (← admit "ixvm" path (some digest)).hash.size == 32 do
      throw (IO.userError "admitted artifact digest has the wrong width")
    -- Distinct whitespace detects a lookup that rewrites the reference.
    let original := s!" {digest}\n"
    IO.FS.writeFile ref original
    unless (← read (some digest)) == some path &&
        (← populate (some digest) forbidden) == path do
      throw (IO.userError "cache hit did not resolve the reference")
    reject "is pinned" (read (some wrong))
    unless (← IO.FS.readFile ref) == original do
      throw (IO.userError "cache hit rewrote the reference")

    IO.FS.writeBinFile file (packageMagic ++ "changed".toUTF8)
    reject "hashes to" (read none)
    reject "hashes to" (populate none forbidden)
    for malformed in ["not-hex", digest ++ digest, "../not-a-digest"] do
      IO.FS.writeFile ref malformed
      reject "invalid BLAKE3 digest" (read none)
      reject "invalid BLAKE3 digest" (populate none forbidden)
    IO.FS.removeFile ref
    IO.FS.writeBinFile (cache / s!"ixvm-{key}.ixa") bytes
    unless (← read (some digest)).isNone do
      throw (IO.userError "a source-key file was mistaken for a content-addressed cache hit")
  IO.println "[aiur-artifact-cache] ok"
  return 0

end Tests.Ix.AiurArtifactCache
