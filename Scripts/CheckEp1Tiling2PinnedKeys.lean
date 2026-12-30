import Lean.Data.Json
import Ix.Cert.ProgramBridge.OuterTiling2Key
import Ix.Cert.MultiStark.OuterZkCompact
import Ix.Cert.MultiStark.OuterTiling2CompiledPinned

/-! # Pins of the 4-hop key-pinning EP1 verifiers (`Scripts/CheckEp1Tiling2PinnedKeys.lean`, `lake exe ep1-tiling2-pinned-keys`)

`Ix.Cert.MultiStark.OuterTiling2CompiledPinned` hard-codes the plain BLAKE3 digest of four of the
six committed terminal outer keys of the 4-hop `lean-tiling2-v1` ladder
(`tools/ep1-tiling2/outer-<mode>-<profile>.vk`, `compact` and `balanced` in both modes).
`tools/ep1-tiling2/manifest.json` records the same digest of all six, and `tools/formal-aiur.keys`
pins another digest of them, the `shrinker_vk_digest`. This check ties the three to the committed
bytes, and evaluates on those bytes the Boolean hypotheses of the soundness theorems
(`Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound`).

Unlike `ep1-pinned-keys`, nothing is derived: the tiling2 terminal keys come out of the Rust key
generation and are committed, so the key bytes are read from the repository.

For each of the six keys:
1. `Cryptix.CertiFRI.P3.Blake3.hash` of the file equals `entries.<mode>-<profile>.vk_blake3` of the
   manifest;
2. for the four pinned keys, that digest and the verifier's own `blake3KeyDigest32` equal the Lean
   pin (`pinnedTiling2{,Zk}{Compact,Balanced}VkDigest`);
3. the `shrinker_vk_digest` recomputed in Lean from the key bytes, the hop pins and the outer
   binding of `outer-meta.json` (`outerTiling2ShrinkerVkDigest`, `outerZkTiling2ShrinkerVkDigest`)
   equals the `shrinker <mode> <profile> <hops> lean-tiling2-v1` line of the keys file;
4. the pinned-VK key check holds: `OuterCompact.outerKeyCheckPinnedVk profile vkBytes = true`, or
   `outerZkKeyCheckPinnedVk` for a hiding key. This is the first hypothesis of
   `TerminalOuterSoundBits124` / `TerminalOuterZkSoundBits123_7`;
5. for the two transparent pinned keys, the key phase of the compiled verifier accepts the key
   bytes (`readKeyRaw32`, the profile's `KeyParams`, `keyCheck32`, `keyToSystem32`);
6. with `--fixed <mode>-<profile>=FILE`, the key check on fixed-trace bytes holds:
   `OuterCompact.outerKeyCheck false profile vkBytes fixed = true`, or `outerZkKeyCheck` for a
   hiding key, where `FILE` holds the terminal system's fixed traces in the layout of
   `stark_shrinker::fixed_trace_bytes`. This recomputes the root of the fixed traces
   (`FixedKeygen.fixedRoot`, `KeygenZk.fixedRootZk`) and is the second form of the hypothesis.
   **Without `--fixed` the fixed-root hypothesis is not evaluated**, and the run says so: the
   fixed traces are not committed, and the recomputation over the terminal circuit (`2^24` rows
   of 105 fixed columns at blowup 16) has not been attempted in Lean.

Also checked once: `meta_blake3` of the manifest against `outer-meta.json`, and the manifest's hop
count against the hop pins.

A rotation of the tiling2 keys therefore fails here until the Lean pins are re-derived.
`--print-pins` prints the four definitions to paste into
`Ix/Cert/MultiStark/OuterTiling2CompiledPinned.lean`, computed from the key bytes; on a mismatch
the literal of the failing pin is printed as well. The Route D pins of the ELFs
(`Scripts/VerifyEp1Elf.lean --derive-pins`) follow from the Lean pins.

```
lake build ep1-tiling2-pinned-keys
.lake/build/bin/ep1-tiling2-pinned-keys [--keys tools/formal-aiur.keys] [--dir tools/ep1-tiling2]
    [--target <mode>-<profile>]... [--fixed <mode>-<profile>=FILE]... [--print-pins]
```

Exit status `0` when every evaluated check holds, `1` when one fails, `2` on a usage error. -/

set_option autoImplicit false

namespace Scripts.CheckEp1Tiling2PinnedKeys

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.ProgramBridge
open Ix.Cert.MultiStark.OuterCompiled

/-- A word as `0x` and eight hexadecimal digits. -/
def hexWord (w : UInt32) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ String.ofList (List.replicate (8 - s.length) '0') ++ s

/-- The `Digest` literal of a digest, as `OuterTiling2CompiledPinned` writes the pins. -/
def digestLiteral (d : Digest) : String :=
  s!"⟨{hexWord d.w0}, {hexWord d.w1}, {hexWord d.w2}, {hexWord d.w3},\n   " ++
    s!"{hexWord d.w4}, {hexWord d.w5}, {hexWord d.w6}, {hexWord d.w7}⟩"

/-- One committed terminal outer key of the 4-hop `lean-tiling2-v1` ladder. -/
structure Target where
  zk : Bool
  profile : String
  /-- The name and value of the Lean pin, for a key with a pinned verifier. -/
  pin? : Option (String × Digest)
  /-- The key parameters the compiled verifier admits, for a key with a compiled verifier. -/
  params? : Option KeyParams

/-- `stark` or `stark-zk`, as the keys file writes the mode. -/
def Target.mode (t : Target) : String := if t.zk then "stark-zk" else "stark"

/-- `<mode>-<profile>`, the key's name in `manifest.json`. -/
def Target.name (t : Target) : String := s!"{t.mode}-{t.profile}"

/-- The six committed keys (`lb = 5`). Four have a pinned verifier; `fast-lb5` has none. -/
def targets : List Target := [
  ⟨false, "balanced-lb5", some ("pinnedTiling2BalancedVkDigest", pinnedTiling2BalancedVkDigest),
    some balancedLb5KeyParams⟩,
  ⟨false, "compact-lb5", some ("pinnedTiling2CompactVkDigest", pinnedTiling2CompactVkDigest),
    some compactLb5KeyParams⟩,
  ⟨false, "fast-lb5", none, none⟩,
  ⟨true, "balanced-lb5", some ("pinnedTiling2ZkBalancedVkDigest", pinnedTiling2ZkBalancedVkDigest),
    none⟩,
  ⟨true, "compact-lb5", some ("pinnedTiling2ZkCompactVkDigest", pinnedTiling2ZkCompactVkDigest),
    none⟩,
  ⟨true, "fast-lb5", none, none⟩]

/-- A file name without a directory part. -/
def isPlainFileName (s : String) : Bool :=
  !s.isEmpty && !s.contains '/' && !s.contains '\\' && s != "." && s != ".."

/-! ## `manifest.json` and `outer-meta.json` -/

/-- `tools/ep1-tiling2/manifest.json`: the hop count, the metadata file with its digest, and per
key its file and its plain BLAKE3 digest. -/
structure Manifest where
  hops : Nat
  metaFile : String
  metaBlake3 : String
  /-- `(name, vk_file, vk_blake3)`. -/
  entries : List (String × String × String)

def parseManifest (text : String) : Except String Manifest := do
  let j ← (Lean.Json.parse text).mapError fun e => s!"manifest.json: invalid JSON: {e}"
  let hops ← (j.getObjValAs? Nat "hops").mapError fun e => s!"manifest.json: hops: {e}"
  let metaFile ← (j.getObjValAs? String "meta_file").mapError fun e =>
    s!"manifest.json: meta_file: {e}"
  let metaBlake3 ← (j.getObjValAs? String "meta_blake3").mapError fun e =>
    s!"manifest.json: meta_blake3: {e}"
  unless isPlainFileName metaFile do
    throw s!"manifest.json: meta_file `{metaFile}` is not a plain file name"
  let entriesJ ← (j.getObjVal? "entries").mapError fun e => s!"manifest.json: entries: {e}"
  let entries ← targets.mapM fun t => do
    let e ← (entriesJ.getObjVal? t.name).mapError fun _ => s!"manifest.json: no entries.{t.name}"
    let file ← (e.getObjValAs? String "vk_file").mapError fun err =>
      s!"manifest.json: entries.{t.name}.vk_file: {err}"
    let hex ← (e.getObjValAs? String "vk_blake3").mapError fun err =>
      s!"manifest.json: entries.{t.name}.vk_blake3: {err}"
    unless isPlainFileName file do
      throw s!"manifest.json: entries.{t.name}.vk_file `{file}` is not a plain file name"
    pure (t.name, file, hex)
  return { hops, metaFile, metaBlake3, entries }

/-- `tools/ep1-tiling2/outer-meta.json` as the shrinker key digest reads it: the entrypoint of the
terminal circuit, its claim template, and the pins of the hops below it. -/
structure PinnedMeta where
  entrypoint : String
  spec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec
  hopPins : List HopPin

def parseRequestTemplate (label : String) (j : Lean.Json) : Except String (Array (Array Nat)) := do
  let rows ← j.getArr?.mapError fun e => s!"{label}: {e}"
  rows.mapM fun row => do
    let words ← row.getArr?.mapError fun e => s!"{label}: {e}"
    words.mapM fun w => w.getNat?.mapError fun e => s!"{label}: {e}"

def parseClaimSpec (label : String) (j : Lean.Json) :
    Except String Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec := do
  let shardWidth ← (j.getObjValAs? Nat "shard_width").mapError fun e =>
    s!"{label}.shard_width: {e}"
  let template ← (j.getObjVal? "request_template").mapError fun e =>
    s!"{label}.request_template: {e}"
  let requestTemplate ← parseRequestTemplate s!"{label}.request_template" template
  return { shardWidth, requestTemplate }

def parseHopPin (idx : Nat) (j : Lean.Json) : Except String HopPin := do
  let hex ← (j.getObjValAs? String "vk_digest").mapError fun e =>
    s!"hop_pins[{idx}].vk_digest: {e}"
  let some vkDigest := Digest.ofHex? hex
    | throw s!"hop_pins[{idx}].vk_digest: expected 64 hexadecimal digits, got `{hex}`"
  let entryCallChannel ← (j.getObjValAs? Nat "entry_call_channel").mapError fun e =>
    s!"hop_pins[{idx}].entry_call_channel: {e}"
  let entryFnIndex ← (j.getObjValAs? Nat "entry_fn_index").mapError fun e =>
    s!"hop_pins[{idx}].entry_fn_index: {e}"
  let tiling2Spec? ← match j.getObjVal? "tiling2_claim_shape" with
    | .ok Lean.Json.null => pure none
    | .ok shape => some <$> parseClaimSpec s!"hop_pins[{idx}].tiling2_claim_shape" shape
    | .error _ => pure none
  return { vkDigest, entryCallChannel, entryFnIndex, tiling2Spec? }

/-- The fields of `outer-meta.json` (`crates/ffi/src/shrinker.rs::parse_tiling2_pinned_meta`,
`Ix.Cli.StarkShrinker.parseTiling2PinnedMeta`). -/
def parsePinnedMeta (text : String) : Except String PinnedMeta := do
  let j ← (Lean.Json.parse text).mapError fun e => s!"outer-meta.json: invalid JSON: {e}"
  let entrypoint ← (j.getObjValAs? String "entrypoint").mapError fun e =>
    s!"outer-meta.json: entrypoint: {e}"
  let spec ← parseClaimSpec "outer-meta.json" j
  let hopPins ← match j.getObjVal? "hop_pins" with
    | .ok Lean.Json.null => pure []
    | .ok pins => do
      let arr ← pins.getArr?.mapError fun e => s!"outer-meta.json: hop_pins: {e}"
      (List.range arr.size).mapM fun i => parseHopPin i arr[i]!
    | .error _ => pure []
  return { entrypoint, spec, hopPins }

/-! ## The digests -/

/-- `Tiling2ClaimShape::entry_header_words`: words `0` and `1` of the first template row. -/
def entryHeaderWords (spec : Ix.Cert.MultiStark.OuterCompact.Tiling2ClaimSpec) : Nat × Nat :=
  match spec.requestTemplate[0]? with
  | some row => (row.getD 0 0, row.getD 1 0)
  | none => (0, 0)

/-- **The `shrinker_vk_digest` of a committed terminal key**, from its bytes and
`outer-meta.json`, as `Tiling2AiurShrinkerVerifier::from_pinned_vk` computes it: the hop count is
one more than the number of hop pins, and the outer binding is the entrypoint with the claim
template. `none` when the key bytes do not decode. -/
def shrinkerDigestOfBytes (zk : Bool) (vk : ByteArray) (pm : PinnedMeta) : Option Digest :=
  let (e0, e1) := entryHeaderWords pm.spec
  let hops := pm.hopPins.length + 1
  let binding : OuterTiling2Binding := { entrypoint := pm.entrypoint, claimSpec := pm.spec }
  if zk then
    (decodeZkKey vk).map fun k =>
      outerZkTiling2ShrinkerVkDigest k e0 e1 hops pm.hopPins (some binding)
  else
    (decodeKey vk).map fun k => outerTiling2ShrinkerVkDigest k e0 e1 hops pm.hopPins (some binding)

/-- The `shrinker <mode> <profile> <hops> lean-tiling2-v1` digest of the keys file. -/
def keysFilePin (text mode profile : String) (hops : Nat) : Option String :=
  (text.splitOn "\n").findSome? fun raw =>
    match raw.trimAscii.toString.splitOn " " with
    | ["shrinker", m, p, h, "lean-tiling2-v1", digest] =>
      if m == mode && p == profile && h.toNat? == some hops then some digest else none
    | _ => none

/-! ## The Boolean hypotheses -/

/-- The pinned-VK key check of a terminal key, the one `ix verify` runs
(`OuterCompact.outerKeyChecksPinnedVk`): `outerKeyCheckPinnedVk` for a transparent key,
`outerZkKeyCheckPinnedVk` for a hiding one. -/
def pinnedVkCheck (t : Target) (vk : ByteArray) : Bool :=
  if t.zk then Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk t.profile vk
  else Ix.Cert.MultiStark.OuterCompact.outerKeyCheckPinnedVk t.profile vk

/-- The name of `pinnedVkCheck` at `t`. -/
def pinnedVkCheckName (t : Target) : String :=
  if t.zk then s!"outerZkKeyCheckPinnedVk \"{t.profile}\" vkBytes"
  else s!"outerKeyCheckPinnedVk \"{t.profile}\" vkBytes"

/-- The key check on fixed-trace bytes, which recomputes the root of the fixed traces:
`outerKeyCheck false` for a transparent key, `outerZkKeyCheck` for a hiding one. -/
def fixedBytesCheck (t : Target) (vk fixed : ByteArray) : Bool :=
  if t.zk then Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheck t.profile vk fixed
  else Ix.Cert.MultiStark.OuterCompact.outerKeyCheck false t.profile vk fixed

/-- The name of `fixedBytesCheck` at `t`. -/
def fixedBytesCheckName (t : Target) : String :=
  if t.zk then s!"outerZkKeyCheck \"{t.profile}\" vkBytes fixed"
  else s!"outerKeyCheck false \"{t.profile}\" vkBytes fixed"

/-- The key phase of the pinned compiled verifier (`verifyCompactWithParams32Strict` before it
reads the claims and the proof). -/
def keyPhaseOk (want : KeyParams) (vk : ByteArray) : Bool :=
  match readKeyRaw32 vk with
  | none => false
  | some key => keyParamsBeq key.params want && keyCheck32 key && (keyToSystem32 key).isSome

/-! ## Options -/

structure CheckOptions where
  keys : String := "tools/formal-aiur.keys"
  dir : String := "tools/ep1-tiling2"
  targets : List String := []
  /-- `(name, file)`: fixed-trace bytes of a key. -/
  fixed : List (String × String) := []
  printPins : Bool := false

def targetNames : List String := targets.map (·.name)

def parseCheckOptions : List String → CheckOptions → Except String CheckOptions
  | [], o => .ok o
  | "--keys" :: f :: rest, o => parseCheckOptions rest { o with keys := f }
  | "--dir" :: d :: rest, o => parseCheckOptions rest { o with dir := d }
  | "--print-pins" :: rest, o => parseCheckOptions rest { o with printPins := true }
  | "--target" :: t :: rest, o =>
    if targetNames.contains t then parseCheckOptions rest { o with targets := o.targets ++ [t] }
    else .error s!"unknown target `{t}` (expected one of {", ".intercalate targetNames})"
  | "--fixed" :: spec :: rest, o =>
    match spec.splitOn "=" with
    | name :: file :: more =>
      if targetNames.contains name then
        parseCheckOptions rest
          { o with fixed := o.fixed ++ [(name, "=".intercalate (file :: more))] }
      else .error s!"unknown target `{name}` in --fixed (expected one of \
        {", ".intercalate targetNames})"
    | _ => .error s!"--fixed expects <mode>-<profile>=FILE, got `{spec}`"
  | a :: _, _ => .error s!"unexpected argument `{a}`"

def checkUsage : String :=
  "usage: ep1-tiling2-pinned-keys [--keys FILE] [--dir DIR] [--target <mode>-<profile>]... \
    [--fixed <mode>-<profile>=FILE]... [--print-pins]"

/-- Run `act`, report its time, and flush. -/
def timedStage {α : Type} (name : String) (act : Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let v ← IO.lazyPure act
  IO.println s!"  {name}: {(← IO.monoMsNow) - t} ms"
  (← IO.getStdout).flush
  return v

/-! ## The check -/

/-- What one key's check reports: whether every evaluated check held, whether the fixed-root
hypothesis was evaluated, and the digest of the key bytes. -/
structure TargetReport where
  ok : Bool
  fixedEvaluated : Bool
  digest : Digest

/-- Check one committed key. -/
def checkTarget (opts : CheckOptions) (keysText : String) (m : Manifest) (pm : PinnedMeta)
    (t : Target) : IO TargetReport := do
  let some (_, vkFile, manifestHex) := m.entries.find? (·.1 == t.name)
    | throw (IO.userError s!"manifest.json: no entries.{t.name}")
  let vk ← IO.FS.readBinFile (System.FilePath.mk opts.dir / vkFile)
  IO.println s!"{t.mode} {t.profile} {m.hops} lean-tiling2-v1 ({vkFile}, {vk.size} bytes):"
  -- 1. The manifest.
  let digest := Cryptix.CertiFRI.P3.Blake3.hash vk
  let manifestOk := digest.toHex == manifestHex
  IO.println s!"  blake3 {digest.toHex}; manifest {manifestHex}: \
    {if manifestOk then "match" else "MISMATCH"}"
  -- 2. The Lean pin.
  let pinOk ← match t.pin? with
    | some (pinName, pin) => do
      let ok := digest == pin && digestBeq (blake3KeyDigest32 vk) pin
      IO.println s!"  {pinName} {pin.toHex}: {if ok then "match" else "MISMATCH"}"
      unless ok do
        IO.println s!"  re-pin: def {pinName} : Digest :=\n  {digestLiteral digest}"
      pure ok
    | none => do
      IO.println "  no Lean pin (this profile has no pinned verifier)"
      pure true
  -- 3. The keys file.
  let shrinker := (shrinkerDigestOfBytes t.zk vk pm).map (·.toHex)
  let filePin := keysFilePin keysText t.mode t.profile m.hops
  let keysOk := shrinker.isSome && shrinker == filePin
  IO.println s!"  shrinker_vk_digest from the key bytes {shrinker.getD "(undecodable)"}; \
    keys file {filePin.getD "(no line)"}: {if keysOk then "match" else "MISMATCH"}"
  -- 4. The pinned-VK key check.
  let vkCheck ← timedStage "pinned-VK key check" fun _ => pinnedVkCheck t vk
  IO.println s!"  {pinnedVkCheckName t} = {vkCheck}"
  -- 5. The key phase of the compiled verifier.
  let phaseOk ← match t.params? with
    | some want => do
      let ok := keyPhaseOk want vk
      IO.println s!"  pinned verifier key phase (params, keyCheck32, keyToSystem32): {ok}"
      pure ok
    | none => pure true
  -- 6. The fixed root.
  let (fixedOk, fixedEvaluated) ← match opts.fixed.find? (·.1 == t.name) with
    | some (_, file) => do
      let fixed ← IO.FS.readBinFile file
      IO.println s!"  fixed traces {file}: {fixed.size} bytes, blake3 \
        {(Cryptix.CertiFRI.P3.Blake3.hash fixed).toHex}"
      let ok ← timedStage "key check on the fixed traces" fun _ => fixedBytesCheck t vk fixed
      IO.println s!"  {fixedBytesCheckName t} = {ok}"
      pure (ok, true)
    | none => do
      IO.println s!"  fixed root: NOT EVALUATED (no --fixed {t.name}=FILE)"
      pure (true, false)
  let ok := manifestOk && pinOk && keysOk && vkCheck && phaseOk && fixedOk
  unless ok do
    IO.println s!"FAILED {t.name}: manifest {manifestOk}, Lean pin {pinOk}, keys file {keysOk}, \
      pinned-VK key check {vkCheck}, key phase {phaseOk}, fixed traces {fixedOk}"
  return { ok, fixedEvaluated, digest }

/-- The four pin definitions, computed from the key bytes. -/
def printPins (reports : List (Target × TargetReport)) : IO Unit := do
  IO.println "-- Pins computed from the committed key bytes (Ix/Cert/MultiStark/OuterTiling2CompiledPinned.lean):"
  for (t, r) in reports do
    if let some (pinName, _) := t.pin? then
      IO.println s!"-- {t.name}: {r.digest.toHex}\ndef {pinName} : Digest :=\n  {digestLiteral r.digest}"

def run (args : List String) : IO UInt32 := do
  let optsE := parseCheckOptions args {}
  if let .error e := optsE then
    IO.eprintln e
    IO.eprintln checkUsage
    return 2
  let .ok opts := optsE | return 2
  let dir := System.FilePath.mk opts.dir
  let keysText ← IO.FS.readFile opts.keys
  let m ← IO.ofExcept (parseManifest (← IO.FS.readFile (dir / "manifest.json")))
  let metaBytes ← IO.FS.readBinFile (dir / m.metaFile)
  let some metaText := String.fromUTF8? metaBytes
    | throw (IO.userError s!"{m.metaFile}: not UTF-8")
  let pm ← IO.ofExcept (parsePinnedMeta metaText)
  -- The metadata the shrinker digests are computed from.
  let metaHex := (Cryptix.CertiFRI.P3.Blake3.hash metaBytes).toHex
  let metaOk := metaHex == m.metaBlake3
  let hopsOk := m.hops == pm.hopPins.length + 1
  IO.println s!"{m.metaFile}: blake3 {metaHex}; manifest {m.metaBlake3}: \
    {if metaOk then "match" else "MISMATCH"}"
  IO.println s!"hops: manifest {m.hops}, hop pins {pm.hopPins.length} (entrypoint \
    {pm.entrypoint}, claim width {pm.spec.shardWidth}): {if hopsOk then "match" else "MISMATCH"}"
  let selected := if opts.targets.isEmpty then targets
    else targets.filter fun t => opts.targets.contains t.name
  let mut ok := metaOk && hopsOk
  let mut reports : List (Target × TargetReport) := []
  for t in selected do
    let r ← checkTarget opts keysText m pm t
    unless r.ok do ok := false
    reports := reports ++ [(t, r)]
  if opts.printPins then printPins reports
  let notEvaluated := (reports.filter fun (_, r) => !r.fixedEvaluated).map (·.1.name)
  if ok then
    IO.println "ep1-tiling2-pinned-keys: the manifest and the Lean pins are BLAKE3 of the committed \
      keys, their shrinker_vk_digest is the tools/formal-aiur.keys line, and the pinned-VK key \
      check holds on them."
    unless notEvaluated.isEmpty do
      IO.println s!"ep1-tiling2-pinned-keys: the fixed-root hypothesis was NOT evaluated for \
        {", ".intercalate notEvaluated}."
    return 0
  IO.println "ep1-tiling2-pinned-keys: FAILED. After a key rotation re-pin \
    Ix/Cert/MultiStark/OuterTiling2CompiledPinned.lean (--print-pins), then re-derive the Route D \
    pins and ELF digests (Scripts/VerifyEp1Elf.lean)."
  return 1

end Scripts.CheckEp1Tiling2PinnedKeys

def main (args : List String) : IO UInt32 := Scripts.CheckEp1Tiling2PinnedKeys.run args
