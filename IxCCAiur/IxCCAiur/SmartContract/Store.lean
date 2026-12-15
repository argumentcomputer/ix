import IxCCAiur.SmartContract.Types
import IxCCAiur.SmartContract.FrontendIxe
import IxCCAiur.SmartContract.KeyBridge
import IxCCAiur.SmartContract.Pipeline
import IxCCAiur.SmartContract.Manifest
import Lean.Data.Json

/-! # Local Smart-Contract Store & Trustless Source Re-Verification (`IxCCAiur.SmartContract.Store`)

Manages canonical on-disk smart-contract bundles and the local contract store:

```text
<bundle-dir>/
  source.ix          -- UTF-8 .ix source code (contractId = BLAKE3(source.ix))
  manifest.json      -- canonical ContractManifest JSON
  contract.ixe       -- role-bound anonymous Ixon environment
  fns/<fn>.ixa       -- compiled Formal Aiur execution package per public entry point
  fns/<fn>.vk        -- pinned CertiFRI Multi-STARK verifying key per public entry point
```

`verifyBundleAgainstSource` performs trustless end-to-end verification by reading `source.ix`,
re-running the certified Lean compilation pipeline (`compileContractFunctionsFromString`), and
checking every binding digest, `.ixe` byte, `.ixa` byte, `.vk` byte, `contractKeySafetyOk`,
and `decodeKey` roundtrip bit-for-bit before installation or execution.

Strictly 0/0 TCB-clean (Fence 2c), zero `partial`, zero `unsafe`, zero `sorry`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract.Store

open IxCC.AiurBackend.SmartContract
open IxCC.AiurBackend.SmartContract.Manifest
open Lean (Json toJson fromJson?)

/-! ## Store Location & Path Safety -/

/-- Default local contract store directory:
`$IX_CONTRACT_STORE` if set and non-empty, else `$HOME/.ix/contracts`, else `.ix-contracts`. -/
def defaultStoreDir : IO System.FilePath := do
  match ← IO.getEnv "IX_CONTRACT_STORE" with
  | some p =>
    if !p.trimAscii.toString.isEmpty then
      return System.FilePath.mk p
  | none => pure ()
  match ← IO.getEnv "HOME" with
  | some h =>
    if !h.trimAscii.toString.isEmpty then
      return System.FilePath.mk h / ".ix" / "contracts"
  | none => pure ()
  return System.FilePath.mk ".ix-contracts"

/-- Validate a single filename / path component, rejecting empty strings, `.`, `..`,
`/`, `\`, any `".."` traversal substring, and NUL bytes. -/
def sanitizePathComponent (s : String) : Except String String :=
  if s.isEmpty then
    .error "sanitizePathComponent: empty path component"
  else if s == "." || s == ".." then
    .error s!"sanitizePathComponent: relative traversal component '{s}'"
  else if s.contains '/' then
    .error s!"sanitizePathComponent: '/' not permitted in '{s}'"
  else if s.contains '\\' then
    .error s!"sanitizePathComponent: '\\' not permitted in '{s}'"
  else if (s.splitOn "..").length > 1 then
    .error s!"sanitizePathComponent: '..' not permitted in '{s}'"
  else if s.toList.any (fun c => c.toNat == 0) then
    .error "sanitizePathComponent: NUL byte not permitted"
  else
    .ok s

/-- Validate a bundle-internal relative path (such as `"fns/transfer.ixa"`), ensuring
it cannot escape the bundle directory via absolute prefixes or `..` segments. -/
private def validateBundleRelPath (rel : String) : Except String System.FilePath := do
  if rel.isEmpty then
    throw "bundle path must be non-empty"
  if rel.startsWith "/" || rel.startsWith "\\" then
    throw s!"bundle path must be relative, got '{rel}'"
  if rel.contains '\\' then
    throw s!"bundle path must not contain '\\', got '{rel}'"
  if rel.toList.any (fun c => c.toNat == 0) then
    throw "bundle path must not contain NUL bytes"
  let segs := rel.splitOn "/"
  let safeSegs ← segs.mapM sanitizePathComponent
  match safeSegs with
  | [] => throw "bundle path must be non-empty"
  | first :: rest =>
    .ok (rest.foldl (init := System.FilePath.mk first) fun acc seg => acc / seg)

/-! ## Canonical Bundle Write & Read -/

/-- Write a compiled smart-contract bundle (`source.ix`, `contract.ixe`, `fns/<fn>.{ixa,vk}`,
and pretty-printed `manifest.json`) into `outDir` and return the written `ContractManifest`.

Validates `initialState.length == stateSlots`, non-empty function list, distinct sanitized
function names, consistent source/syntax/env digests across every artifact, and ABI-compatible
`StateMode` resolution before writing. -/
def writeBundle (outDir : System.FilePath) (src : String) (fe : FrontendIxeResult)
    (prelude : PreludeTag) (stateSlots : Nat) (initialState : List Nat)
    (fns : List (FunctionSpec × ContractArtifact)) : IO ContractManifest := do
  unless initialState.length == stateSlots do
    throw <| IO.userError
      s!"writeBundle: initialState length ({initialState.length}) does not match stateSlots ({stateSlots})"
  if fns.isEmpty then
    throw <| IO.userError "writeBundle: contract bundle must export at least one function"
  let srcAddr := blake3Addr src.toUTF8
  unless fe.sourceAddr == srcAddr do
    throw <| IO.userError
      s!"writeBundle: fe.sourceAddr ({fe.sourceAddr}) does not match BLAKE3(source.ix) ({srcAddr})"

  -- Validate every function and resolve its StateMode before touching disk.
  let mut seen : List String := []
  let mut validated : List (FunctionManifest × ContractArtifact) := []
  for (spec, art) in fns do
    let safeName ← IO.ofExcept (sanitizePathComponent spec.name)
    if seen.contains safeName then
      throw <| IO.userError s!"writeBundle: duplicate function name '{safeName}'"
    seen := safeName :: seen
    let b := art.binding
    unless b.targetName == safeName do
      throw <| IO.userError
        s!"writeBundle: function spec name '{safeName}' does not match artifact targetName '{b.targetName}'"
    unless b.sourceAddr == fe.sourceAddr do
      throw <| IO.userError
        s!"writeBundle ({safeName}): binding.sourceAddr ({b.sourceAddr}) != fe.sourceAddr ({fe.sourceAddr})"
    unless b.syntaxAddr == fe.syntaxAddr do
      throw <| IO.userError
        s!"writeBundle ({safeName}): binding.syntaxAddr ({b.syntaxAddr}) != fe.syntaxAddr ({fe.syntaxAddr})"
    unless b.envRoot == fe.envRoot do
      throw <| IO.userError
        s!"writeBundle ({safeName}): binding.envRoot ({b.envRoot}) != fe.envRoot ({fe.envRoot})"
    unless art.ixeBytes == fe.ixeBytes do
      throw <| IO.userError
        s!"writeBundle ({safeName}): artifact .ixe bytes differ from shared FrontendIxeResult"
    unless blake3Addr art.ixaBytes == b.packageDigest do
      throw <| IO.userError
        s!"writeBundle ({safeName}): BLAKE3(.ixa) does not match binding.packageDigest"
    unless blake3Addr art.vkBytes == b.vkDigest do
      throw <| IO.userError
        s!"writeBundle ({safeName}): BLAKE3(.vk) does not match binding.vkDigest"
    let stateMode ← IO.ofExcept (resolveStateMode spec stateSlots b.abi)
    let fnManifest : FunctionManifest := {
      name := safeName
      stateMode
      binding := b
      ixaPath := s!"fns/{safeName}.ixa"
      vkPath := s!"fns/{safeName}.vk"
    }
    validated := validated ++ [(fnManifest, art)]

  let manifest : ContractManifest := {
    version := 1
    contractId := fe.sourceAddr.toHex
    sourceAddr := fe.sourceAddr
    syntaxAddr := fe.syntaxAddr
    envRoot := fe.envRoot
    prelude
    stateSlots
    initialState
    functions := validated.map (·.1)
  }

  IO.FS.createDirAll (outDir / "fns")
  IO.FS.writeFile (outDir / "source.ix") src
  IO.FS.writeBinFile (outDir / "contract.ixe") fe.ixeBytes
  for (fnManifest, art) in validated do
    let ixaRel ← IO.ofExcept (validateBundleRelPath fnManifest.ixaPath)
    let vkRel ← IO.ofExcept (validateBundleRelPath fnManifest.vkPath)
    IO.FS.writeBinFile (outDir / ixaRel) art.ixaBytes
    IO.FS.writeBinFile (outDir / vkRel) art.vkBytes
  IO.FS.writeFile (outDir / "manifest.json") ((toJson manifest).pretty ++ "\n")
  return manifest

/-- Read and parse `manifest.json` from a smart-contract bundle directory. -/
def readManifest (bundleDir : System.FilePath) : IO ContractManifest := do
  let path := bundleDir / "manifest.json"
  let raw ← IO.FS.readFile path
  let json ← IO.ofExcept <|
    (Json.parse raw).mapError fun e => s!"readManifest ({path}): invalid JSON: {e}"
  IO.ofExcept <|
    (fromJson? json : Except String ContractManifest).mapError fun e =>
      s!"readManifest ({path}): invalid ContractManifest: {e}"

/-- Read a function's `.ixa` and `.vk` bytes from `bundleDir`, failing closed if either path
escapes the bundle or fails its BLAKE3 digest check against `fn.binding`. -/
def readFunctionArtifacts (bundleDir : System.FilePath) (fnManifest : FunctionManifest) :
    IO (ByteArray × ByteArray) := do
  let ixaRel ← IO.ofExcept <|
    (validateBundleRelPath fnManifest.ixaPath).mapError fun e =>
      s!"readFunctionArtifacts ({fnManifest.name}): unsafe ixa_path: {e}"
  let vkRel ← IO.ofExcept <|
    (validateBundleRelPath fnManifest.vkPath).mapError fun e =>
      s!"readFunctionArtifacts ({fnManifest.name}): unsafe vk_path: {e}"
  let ixaBytes ← IO.FS.readBinFile (bundleDir / ixaRel)
  let vkBytes ← IO.FS.readBinFile (bundleDir / vkRel)
  let gotPkg := blake3Addr ixaBytes
  unless gotPkg == fnManifest.binding.packageDigest do
    throw <| IO.userError
      s!"readFunctionArtifacts ({fnManifest.name}): .ixa digest mismatch (got {gotPkg}, expected {fnManifest.binding.packageDigest})"
  let gotVk := blake3Addr vkBytes
  unless gotVk == fnManifest.binding.vkDigest do
    throw <| IO.userError
      s!"readFunctionArtifacts ({fnManifest.name}): .vk digest mismatch (got {gotVk}, expected {fnManifest.binding.vkDigest})"
  return (ixaBytes, vkBytes)

/-! ## Store Resolution & Listing -/

private def isBundleDir (dir : System.FilePath) : IO Bool := do
  if !(← dir.isDir) then return false
  (dir / "manifest.json").pathExists

/-- Resolve `target` to a bundle directory:
1. If `target` is an existing directory containing `manifest.json`, returns it directly.
2. Else if `storeDir / target` is a safe-component directory containing `manifest.json`, returns it.
3. Else searches `storeDir` for a unique `contractId` prefix match (failing cleanly on 0 or >1). -/
def resolveContractDir (storeDir : System.FilePath) (target : String) : IO System.FilePath := do
  if target.trimAscii.toString.isEmpty then
    throw <| IO.userError "resolveContractDir: contract target must be non-empty"
  let direct := System.FilePath.mk target
  if ← isBundleDir direct then
    return direct
  if (sanitizePathComponent target).isOk then
    let exact := storeDir / target
    if ← isBundleDir exact then
      return exact
  if !(← storeDir.isDir) then
    throw <| IO.userError
      s!"resolveContractDir: contract '{target}' not found (store '{storeDir}' does not exist)"
  let entries ← storeDir.readDir
  let targetLower := target.toLower
  let mut matched : Array (String × System.FilePath) := #[]
  for entry in entries do
    if ← isBundleDir entry.path then
      let nm := entry.fileName
      if nm.startsWith target || nm.toLower.startsWith targetLower then
        matched := matched.push (nm, entry.path)
  let sorted := matched.qsort fun a b => a.1 < b.1
  match sorted.toList with
  | [(_, p)] => return p
  | [] =>
    throw <| IO.userError
      s!"resolveContractDir: contract '{target}' not found in path or store '{storeDir}'"
  | many =>
    let names := ", ".intercalate (many.map (·.1))
    throw <| IO.userError
      s!"resolveContractDir: ambiguous contract prefix '{target}' in '{storeDir}' ({many.length} matches: {names})"

/-! ## Trustless Source Re-Verification & Store Installation -/

private def checkBindingFieldEq {α : Type} [BEq α] [ToString α]
    (fnName fieldName : String) (got expected : α) : IO Unit := do
  unless got == expected do
    throw <| IO.userError
      s!"verifyBundleAgainstSource ({fnName}): binding.{fieldName} mismatch (manifest={expected}, recompiled={got})"

/-- Trustlessly verify an on-disk smart-contract bundle directly against `source.ix`:
1. Verifies `BLAKE3(source.ix) == manifest.sourceAddr` and `manifest.contractId == manifest.sourceAddr.toHex`.
2. Re-runs certified `compileContractFunctionsFromString` on `source.ix` with `manifest.prelude`.
3. Verifies `sourceAddr`, `syntaxAddr`, `envRoot`, and `contract.ixe` match bit-for-bit.
4. Verifies every function's `ContractBinding` (all fields), `StateMode` ABI compatibility,
   `.ixa` bytes, `.vk` bytes, `KeyBridge.contractKeySafetyOk`, `programKeyBoundsOk`, and
   `CertiFri.P3.Wire.decodeKey` roundtrip match the freshly compiled certified artifacts bit-for-bit. -/
def verifyBundleAgainstSource (bundleDir : System.FilePath) : IO ContractManifest := do
  let src ← IO.FS.readFile (bundleDir / "source.ix")
  let manifest ← readManifest bundleDir
  unless manifest.version == 1 do
    throw <| IO.userError s!"verifyBundleAgainstSource: unsupported manifest version {manifest.version}"
  let computedSourceAddr := blake3Addr src.toUTF8
  unless computedSourceAddr == manifest.sourceAddr do
    throw <| IO.userError
      s!"verifyBundleAgainstSource: source.ix BLAKE3 ({computedSourceAddr}) != manifest.sourceAddr ({manifest.sourceAddr})"
  unless manifest.contractId == manifest.sourceAddr.toHex do
    throw <| IO.userError
      s!"verifyBundleAgainstSource: manifest.contractId '{manifest.contractId}' != sourceAddr.toHex '{manifest.sourceAddr.toHex}'"
  unless manifest.initialState.length == manifest.stateSlots do
    throw <| IO.userError
      s!"verifyBundleAgainstSource: initialState length ({manifest.initialState.length}) != stateSlots ({manifest.stateSlots})"
  if manifest.functions.isEmpty then
    throw <| IO.userError "verifyBundleAgainstSource: manifest has no functions"

  let mut seenNames : List String := []
  for fnManifest in manifest.functions do
    let safeName ← IO.ofExcept (sanitizePathComponent fnManifest.name)
    if seenNames.contains safeName then
      throw <| IO.userError s!"verifyBundleAgainstSource: duplicate function '{safeName}' in manifest"
    seenNames := safeName :: seenNames

  let fnNames := manifest.functions.map (·.name)
  let opts : CompileOptions := { prelude := manifest.prelude.toPreludeMode }
  let (fe, arts) ←
    match compileContractFunctionsFromString src fnNames opts with
    | .ok res => pure res
    | .error e =>
      throw <| IO.userError s!"verifyBundleAgainstSource: recompiling source.ix failed: {e}"

  unless fe.sourceAddr == manifest.sourceAddr do
    throw <| IO.userError
      s!"verifyBundleAgainstSource: recompiled sourceAddr ({fe.sourceAddr}) != manifest.sourceAddr ({manifest.sourceAddr})"
  unless fe.syntaxAddr == manifest.syntaxAddr do
    throw <| IO.userError
      s!"verifyBundleAgainstSource: recompiled syntaxAddr ({fe.syntaxAddr}) != manifest.syntaxAddr ({manifest.syntaxAddr})"
  unless fe.envRoot == manifest.envRoot do
    throw <| IO.userError
      s!"verifyBundleAgainstSource: recompiled envRoot ({fe.envRoot}) != manifest.envRoot ({manifest.envRoot})"

  let diskIxe ← IO.FS.readBinFile (bundleDir / "contract.ixe")
  unless diskIxe == fe.ixeBytes do
    throw <| IO.userError
      "verifyBundleAgainstSource: contract.ixe bytes do not match recompiled .ixe bit-for-bit"

  unless arts.length == manifest.functions.length do
    throw <| IO.userError
      s!"verifyBundleAgainstSource: recompiled {arts.length} functions, manifest lists {manifest.functions.length}"

  for (fnManifest, art) in manifest.functions.zip arts do
    let expected := fnManifest.binding
    let got := art.binding
    checkBindingFieldEq fnManifest.name "sourceAddr" got.sourceAddr expected.sourceAddr
    checkBindingFieldEq fnManifest.name "syntaxAddr" got.syntaxAddr expected.syntaxAddr
    checkBindingFieldEq fnManifest.name "envRoot" got.envRoot expected.envRoot
    checkBindingFieldEq fnManifest.name "targetName" got.targetName expected.targetName
    checkBindingFieldEq fnManifest.name "targetAddr" got.targetAddr expected.targetAddr
    checkBindingFieldEq fnManifest.name "entryName" got.entryName expected.entryName
    checkBindingFieldEq fnManifest.name "entryIdx" got.entryIdx expected.entryIdx
    checkBindingFieldEq fnManifest.name "arity" got.arity expected.arity
    unless got.abi == expected.abi do
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): binding.abi mismatch (manifest={repr expected.abi}, recompiled={repr got.abi})"
    checkBindingFieldEq fnManifest.name "packageDigest" got.packageDigest expected.packageDigest
    checkBindingFieldEq fnManifest.name "vkDigest" got.vkDigest expected.vkDigest
    checkBindingFieldEq fnManifest.name "hasFixedTables" got.hasFixedTables expected.hasFixedTables
    unless got == expected do
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): ContractBinding struct mismatch"

    let _ ← IO.ofExcept <|
      resolveStateMode { name := fnManifest.name, stateMode? := some fnManifest.stateMode }
        manifest.stateSlots got.abi

    let (ixaBytes, vkBytes) ← readFunctionArtifacts bundleDir fnManifest
    unless ixaBytes == art.ixaBytes do
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): .ixa file bytes do not match recompiled .ixa bit-for-bit"
    unless vkBytes == art.vkBytes do
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): .vk file bytes do not match recompiled .vk bit-for-bit"
    unless KeyBridge.contractKeySafetyOk art.key do
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): KeyBridge.contractKeySafetyOk failed on recompiled key"
    unless Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk vkBytes do
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): FixedTables.programKeyBoundsOk failed on .vk bytes"
    unless CertiFri.P3.Wire.encodeKey art.key == vkBytes do
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): encodeKey art.key does not match .vk bytes"
    match CertiFri.P3.Wire.decodeKey vkBytes with
    | none =>
      throw <| IO.userError
        s!"verifyBundleAgainstSource ({fnManifest.name}): CertiFri.P3.Wire.decodeKey returned none"
    | some decodedKey =>
      unless CertiFri.P3.Wire.encodeKey decodedKey == vkBytes do
        throw <| IO.userError
          s!"verifyBundleAgainstSource ({fnManifest.name}): decodeKey/encodeKey roundtrip mismatch"
      unless decodedKey.params == art.key.params &&
             decodedKey.circuits.size == art.key.circuits.size &&
             decodedKey.preprocessedIndices == art.key.preprocessedIndices do
        throw <| IO.userError
          s!"verifyBundleAgainstSource ({fnManifest.name}): decoded key structure mismatch with recompiled art.key"
      unless KeyBridge.contractKeySafetyOk decodedKey do
        throw <| IO.userError
          s!"verifyBundleAgainstSource ({fnManifest.name}): decoded key failed KeyBridge.contractKeySafetyOk"

  return manifest

/-- Verify `srcBundleDir` trustlessly against its `source.ix` via `verifyBundleAgainstSource`,
then copy its verified files (`source.ix`, `manifest.json`, `contract.ixe`, and every manifest
function's `.ixa` and `.vk`) into `storeDir / manifest.contractId`. -/
def installVerifiedBundle (storeDir srcBundleDir : System.FilePath) :
    IO (System.FilePath × ContractManifest) := do
  let manifest ← verifyBundleAgainstSource srcBundleDir
  let safeId ← IO.ofExcept (sanitizePathComponent manifest.contractId)
  let destDir := storeDir / safeId

  -- Read all verified files into memory first so self-install (`srcBundleDir == destDir`) is safe.
  let srcText ← IO.FS.readFile (srcBundleDir / "source.ix")
  let manifestText ← IO.FS.readFile (srcBundleDir / "manifest.json")
  let ixeBytes ← IO.FS.readBinFile (srcBundleDir / "contract.ixe")
  let mut fnFiles : List (System.FilePath × ByteArray × System.FilePath × ByteArray) := []
  for fnManifest in manifest.functions do
    let ixaRel ← IO.ofExcept (validateBundleRelPath fnManifest.ixaPath)
    let vkRel ← IO.ofExcept (validateBundleRelPath fnManifest.vkPath)
    let (ixaBytes, vkBytes) ← readFunctionArtifacts srcBundleDir fnManifest
    fnFiles := fnFiles ++ [(ixaRel, ixaBytes, vkRel, vkBytes)]

  IO.FS.createDirAll (destDir / "fns")
  IO.FS.writeFile (destDir / "source.ix") srcText
  IO.FS.writeFile (destDir / "manifest.json") manifestText
  IO.FS.writeBinFile (destDir / "contract.ixe") ixeBytes
  for (ixaRel, ixaBytes, vkRel, vkBytes) in fnFiles do
    let ixaDst := destDir / ixaRel
    if let some p := ixaDst.parent then IO.FS.createDirAll p
    IO.FS.writeBinFile ixaDst ixaBytes
    let vkDst := destDir / vkRel
    if let some p := vkDst.parent then IO.FS.createDirAll p
    IO.FS.writeBinFile vkDst vkBytes

  return (destDir, manifest)

/-- List all installed smart-contract manifests in `storeDir` (sorted deterministically by
directory name). Returns `[]` if `storeDir` does not yet exist. -/
def listInstalledContracts (storeDir : System.FilePath) : IO (List ContractManifest) := do
  if !(← storeDir.pathExists) then
    return []
  if !(← storeDir.isDir) then
    throw <| IO.userError s!"listInstalledContracts: '{storeDir}' is not a directory"
  let entries ← storeDir.readDir
  let sorted := entries.qsort fun a b => a.fileName < b.fileName
  let mut out : List ContractManifest := []
  for entry in sorted do
    if ← isBundleDir entry.path then
      let m ← readManifest entry.path
      out := out ++ [m]
  return out

/-! ## Pure Path-Sanitization Unit Tests -/

section Tests

#guard sanitizePathComponent "transfer" == .ok "transfer"
#guard sanitizePathComponent "Contract.transfer" == .ok "Contract.transfer"
#guard sanitizePathComponent "0123456789abcdef" == .ok "0123456789abcdef"
#guard (sanitizePathComponent "").isOk == false
#guard (sanitizePathComponent ".").isOk == false
#guard (sanitizePathComponent "..").isOk == false
#guard (sanitizePathComponent "a/b").isOk == false
#guard (sanitizePathComponent "a\\b").isOk == false
#guard (sanitizePathComponent "a..b").isOk == false
#guard (sanitizePathComponent (String.ofList ['a', Char.ofNat 0, 'b'])).isOk == false
#guard (validateBundleRelPath "fns/transfer.ixa").isOk == true
#guard (validateBundleRelPath "/etc/passwd").isOk == false
#guard (validateBundleRelPath "../secret.vk").isOk == false
#guard (validateBundleRelPath "fns/../../secret.vk").isOk == false
#guard (validateBundleRelPath "fns\\transfer.vk").isOk == false

end Tests

end IxCC.AiurBackend.SmartContract.Store
