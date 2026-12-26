import Lake

open Lake DSL

package Blake3

/- Precompiled so the C/Rust FFI symbols are auto-loaded into elaborating
processes -- batch builds and language-server workers alike. Without this,
any consumer that reaches the FFI at elaboration time (`#eval`, or
`native_decide` over a hash) fails outright with "Could not find native
implementation of external declaration", and cannot fix it from their side.
The cost is one shared-library link per lib, measured at ~0.3s on a cold
build of a consumer that links an executable, and nothing on rebuilds. -/
@[default_target]
lean_lib Blake3 where
  precompileModules := true

@[test_driver]
lean_exe Blake3Test

lean_lib Blake3Tests where
  roots := #[`Tests.Pure, `Tests.PureAudit, `Tests.Vectors, `Tests.PureVectors]

-- BLAKE3 C source
abbrev blake3RepoURL := "https://github.com/BLAKE3-team/BLAKE3"
abbrev blake3RepoTag := "1.8.7"

target cloneBlake3 pkg : GitRepo := do
  -- Under `.lake` rather than the package root: it is already untracked, and a
  -- sibling `blake3` directory would collide with `Blake3` on case-insensitive
  -- filesystems (macOS, Windows). `lake clean` only clears `.lake/build`, so the
  -- clone survives.
  let repoDir : GitRepo := pkg.lakeDir / "blake3-source"

  -- Clone if it hasn't already been cloned
  let alreadyCloned ← repoDir.dir.pathExists
  if !alreadyCloned then
    GitRepo.clone blake3RepoURL repoDir

  -- Checkout to a fixed tag only if not already checked out at that exact tag
  let atTag ← do
    let out ← IO.Process.output {
      cmd := "git", args := #["describe", "--tags", "--exact-match", "HEAD"], cwd := repoDir.dir
    }
    pure (out.exitCode == 0 && out.stdout.trimAscii.toString == blake3RepoTag)
  unless atTag do
    GitRepo.execGit #["fetch", "--tags"] repoDir
    GitRepo.execGit #["checkout", blake3RepoTag] repoDir

  return pure repoDir

def blake3CDir (blake3Repo : GitRepo) : System.FilePath :=
  blake3Repo.dir / "c"

abbrev blake3Flags : Array String := #[
    "-DBLAKE3_NO_SSE2",
    "-DBLAKE3_NO_SSE41",
    "-DBLAKE3_NO_AVX2",
    "-DBLAKE3_NO_AVX512",
    "-DBLAKE3_USE_NEON=0"
  ]

abbrev compiler := "cc"

def buildBlake3Obj (pkg : Package) (fileName : String) := do
  let blake3Repo ← cloneBlake3.fetch >>= (·.await)
  let cDir := blake3CDir blake3Repo
  let srcJob ← inputTextFile $ cDir / fileName |>.addExtension "c"
  let oFile := pkg.buildDir / fileName |>.addExtension "o"
  let includeArgs := #["-fPIC", "-I", cDir.toString]
  let weakArgs := includeArgs ++ blake3Flags

  buildO oFile srcJob weakArgs #[] compiler getLeanTrace

-- C FFI
target ffi_c pkg : System.FilePath := do
  let blake3Repo ← cloneBlake3.fetch >>= (·.await)
  let oFile := pkg.buildDir / "ffi_c.o"
  let srcJob ← inputTextFile $ pkg.dir / "ffi.c"
  let leanIncludeDir ← getLeanIncludeDir
  let cDir := blake3CDir blake3Repo
  let weakArgs := #["-fPIC", "-I", leanIncludeDir.toString, "-I", cDir.toString]

  buildO oFile srcJob weakArgs #[] compiler getLeanTrace

target blake3_c pkg : System.FilePath := do
  -- Gather all `.o` file build jobs
  let blake3O ← buildBlake3Obj pkg "blake3"
  let blake3DispatchO ← buildBlake3Obj pkg "blake3_dispatch"
  let blake3PortableO ← buildBlake3Obj pkg "blake3_portable"
  let ffiO ← ffi_c.fetch
  let oFileJobs := #[blake3O, blake3DispatchO, blake3PortableO, ffiO]

  let name := nameToStaticLib "blake3_c"
  buildStaticLib (pkg.staticLibDir / name) oFileJobs

lean_lib Blake3C where
  precompileModules := true
  roots := #[`Blake3.C]
  moreLinkObjs := #[blake3_c]

-- Rust FFI
target blake3_rs pkg : System.FilePath := do
  let rustDir := pkg.dir / "rust"
  let libName := nameToStaticLib "blake3_rs"
  let libFile := rustDir / "target" / "release" / libName
  let srcJob ← inputDir (rustDir / "src") false (fun p => p.extension == some "rs")
  let tomlJob ← inputTextFile (rustDir / "Cargo.toml")
  let lockJob ← inputTextFile (rustDir / "Cargo.lock")
  let deps := srcJob.zipWith (fun _ _ => ()) (tomlJob.zipWith (fun _ _ => ()) lockJob)
  buildFileAfterDep libFile deps fun _ => do
    proc { cmd := "cargo", args := #["build", "--release"], cwd := rustDir } (quiet := true)

lean_lib Blake3Rust where
  precompileModules := true
  roots := #[`Blake3.Rust]
  moreLinkObjs := #[blake3_rs]
