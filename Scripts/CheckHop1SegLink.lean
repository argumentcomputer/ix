import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.SegOuterKey
import Ix.Cert.ProgramBridge.SegOuterProfile
import Ix.Cert.ProgramBridge.RootCheck
import Ix.Cert.ProgramBridge.Retained
import Ix.Cert.ProgramBridge.WideCompressWrapProgram
import Lean.Data.Json

/-!
# The runnable hypotheses of the segmented first hop of the shipped ladder (`Scripts/CheckHop1SegLink.lean`)

Hop 1 of the shipped `lean-tiling2-v1` ladder is the wide lowering of `CompressWrap::verify_root`
of `MultiStark.compressWrapProgram` at the `compact` outer profile, as a SEGMENTED BATCH with the
lookup grouping of `LookupGroupPolicy::FriAware`, under a key with stage-1 pinning.
`tools/ep1-tiling2/outer-meta.json` pins that key by the BLAKE3 digest of its bytes
(`hop_pins[0].vk_digest`).

This runner derives the key in Lean with `Ix.Cert.ProgramBridge.segOuterKeyOfCertOf` and evaluates
every Boolean hypothesis of `Refine.EndToEnd.SegFirstHopE2E.ShippedSegPinnedHop` for it:

* `digest_match`: `blake3 (encodeKey key)` is `hop_pins[0].vk_digest`;
* `entry`: the entry has the pinned callable number, the pin has call channel `1` and no tiling2
  claim shape;
* `segOuterLinkChecksB`, `rootChecksOfB`: the hypotheses of
  `Ix.Cert.ProgramBridge.segOuterLink_formalKey_of_checks` (the field `LO`, on the pinned system);
* `wire`: `key.wireOk && key.check` (proved by `segOuterKeyOfPlan_checks`; with it
  `decodeKey (encodeKey key) = some key`, the field `hdec`);
* `shards`: the profile `segHopProfile key sys` has at most `2 ^ 16` shards (the field `hS16`,
  proved by `segHopProfile_shards_le`);
* `keyChecksPinnedImported`: the field `hkc`, at the preset `.ultraZk` (`compact`), no field
  balance, plain constraints, with the fixed traces `T` of the padded tables under the key's
  pinned system. It includes `fixedTraceOk sys T` and the commitment being `fixedRoot sys T`
  (`FixedKeygen.fixedRoot` as written: hop 1 has three fixed traces of 992,256 cells in all);
* `matches`, `retained`: the fields `hm` and `hret` (as `Scripts/CheckWideHopPins.lean`).

Usage: `hop1-seg-link [<outer-meta.json>] [--vk <hop-1 root-vk.bin>] [--out <key bytes file>]`.
With `--vk`, the bytes of the file are also compared with the Lean-derived key bytes. With
`--out`, the derived key bytes are written to the file. Exit code 0 if and only if every check
passes.

It must run compiled (a `lean_exe` with root `Scripts.CheckHop1SegLink`).
-/

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System Profile Preset)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.IxVMBridge (callableIndexFast)
open Ix.Cert.ProgramBridge

namespace CheckHop1SegLink

def hexBytes (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- `hop_pins[0]` of an `outer-meta.json`. -/
structure Pin0 where
  vkDigest : String
  entryCallChannel : Nat
  entryFnIndex : Nat
  /-- The pin has no tiling2 claim shape. -/
  wide : Bool

def readPin0 (metaFile : String) : IO Pin0 := do
  let text ← IO.FS.readFile metaFile
  let j ← IO.ofExcept (Lean.Json.parse text)
  let pins ← IO.ofExcept (j.getObjValAs? (Array Lean.Json) "hop_pins")
  let some p := pins[0]?
    | throw (IO.userError s!"{metaFile}: hop_pins is empty")
  let vkDigest ← IO.ofExcept (p.getObjValAs? String "vk_digest")
  let entryCallChannel ← IO.ofExcept (p.getObjValAs? Nat "entry_call_channel")
  let entryFnIndex ← IO.ofExcept (p.getObjValAs? Nat "entry_fn_index")
  let wide := match p.getObjVal? "tiling2_claim_shape" with
    | .ok .null => true
    | .ok _ => false
    | .error _ => true
  return { vkDigest, entryCallChannel, entryFnIndex, wide }

structure Args where
  metaFile : String := "tools/ep1-tiling2/outer-meta.json"
  vkFile : Option String := none
  outFile : Option String := none

def parseArgs : List String → Args → Option Args
  | [], acc => some acc
  | "--vk" :: f :: rest, acc => parseArgs rest { acc with vkFile := some f }
  | "--out" :: f :: rest, acc => parseArgs rest { acc with outFile := some f }
  | f :: rest, acc => if f.startsWith "--" then none else parseArgs rest { acc with metaFile := f }

def run (a : Args) : IO UInt32 := do
  let out ← IO.getStdout
  let pin ← readPin0 a.metaFile
  IO.println s!"{a.metaFile} hop_pins[0]: vk_digest={pin.vkDigest} \
    entry_call_channel={pin.entryCallChannel} entry_fn_index={pin.entryFnIndex} \
    no_tiling2_claim_shape={pin.wide}"
  let entry := MultiStark.compressWrapEntry
  let fri := OuterProfile.compact.fri
  let t0 ← IO.monoMsNow
  let prepared ← IO.ofExcept (← IO.lazyPure fun _ =>
    Modules.prepare MultiStark.compressWrapProgram [entry])
  let source : Aiur.Generic.Source Fp := prepared.environment.source
  let built ← IO.ofExcept (← IO.lazyPure fun _ =>
    buildExportedOf source entry MultiStark.functionGroups)
  let ex ← IO.ofExcept (← IO.lazyPure fun _ => source.exportExecution [entry])
  let bc := certBytecodeOf built.2 ex
  let idOf := callableIndexFast bc
  let entryIdx := idOf entry
  IO.println s!"prepare + buildExportedOf + exportExecution: {(← IO.monoMsNow) - t0} ms; \
    entry {entry} has callable number {entryIdx}"
  out.flush
  let matchesOk := source.program == MultiStarkSource.WideCW.program &&
    source.tables == IxVM_A.coreTables
  IO.println s!"matches={matchesOk}"
  let retainedOk := retainedOkB retainedNamesRec built.2
  IO.println s!"retained={retainedOk} names={retainedNamesRec.length}"
  out.flush
  let entryOk := entryIdx == pin.entryFnIndex && pin.entryCallChannel == 1 && pin.wide
  IO.println s!"entry={entryOk}"
  let t1 ← IO.monoMsNow
  let key ← IO.ofExcept (← IO.lazyPure fun _ => segOuterKeyOfCertOf fri built.2 ex entryIdx)
  let vkBytes := encodeKey key
  let derived := hexBytes (Cryptix.CertiFRI.P3.blake3 vkBytes)
  let digestMatch := derived == pin.vkDigest
  IO.println s!"segOuterKeyOfCertOf (compact): {(← IO.monoMsNow) - t1} ms; \
    key bytes={vkBytes.size} circuits={key.circuits.size} \
    stage1Pinning={key.params.stage1Pinning}"
  IO.println s!"digest_match={digestMatch} derived={derived} pinned={pin.vkDigest}"
  out.flush
  if let some f := a.outFile then
    IO.FS.writeBinFile f vkBytes
    IO.println s!"wrote {f}"
  let mut vkFileOk := true
  if let some vkFile := a.vkFile then
    let fileBytes ← IO.FS.readBinFile vkFile
    let fileDigest := hexBytes (Cryptix.CertiFRI.P3.blake3 fileBytes)
    vkFileOk := fileBytes.data == vkBytes.data && fileDigest == pin.vkDigest
    IO.println s!"vk_file={vkFileOk} {vkFile}: bytes={fileBytes.size} blake3={fileDigest} \
      equals_lean_key_bytes={fileBytes.data == vkBytes.data}"
    out.flush
  let some sys := key.toPinnedSystem
    | IO.eprintln "FAILED: the key has no pinned system"; return 1
  let t2 ← IO.monoMsNow
  let linkOk := segOuterLinkChecksB fri bc idOf built.2.plan key
  IO.println s!"segOuterLinkChecksB={linkOk} ({(← IO.monoMsNow) - t2} ms)"
  out.flush
  let t3 ← IO.monoMsNow
  let rootOk := rootChecksOfB built.2 [8, 8] idOf entryIdx
  IO.println s!"rootChecksOfB={rootOk} ({(← IO.monoMsNow) - t3} ms)"
  out.flush
  let wireOk := key.wireOk && key.check
  IO.println s!"wire={wireOk}"
  let Pf := segHopProfile key sys
  let shardsOk := decide (Pf.bounds.shards ≤ 2 ^ 16)
  IO.println s!"shards={shardsOk} bounds: shards={Pf.bounds.shards} claims={Pf.bounds.claims} \
    messages={Pf.bounds.messages} len={Pf.bounds.len} rows={Pf.bounds.rows} \
    lookupRows={Pf.bounds.lookupRows}"
  out.flush
  let t4 ← IO.monoMsNow
  let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri bc)
  let sysOk := Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk Pf .ultraZk sys false true
  let gateOk := Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk Pf sys
  let traceOk := Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T
  IO.println s!"pinnedSysOk={sysOk} pinnedGateOk={gateOk} fixedTraceOk={traceOk}"
  out.flush
  let rootEq := decide (key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
  IO.println s!"fixedRoot={rootEq} ({(← IO.monoMsNow) - t4} ms)"
  out.flush
  let keyOk := Pf.keyChecksPinnedImported .ultraZk vkBytes T false true
  IO.println s!"keyChecksPinnedImported={keyOk} ({(← IO.monoMsNow) - t4} ms)"
  out.flush
  let ok := matchesOk && retainedOk && entryOk && digestMatch && vkFileOk && linkOk && rootOk &&
    wireOk && shardsOk && keyOk
  IO.println (if ok then "hop1-seg-link: all checks passed"
    else "hop1-seg-link: FAILED (see the lines above)")
  return if ok then 0 else 1

end CheckHop1SegLink

def main (args : List String) : IO UInt32 :=
  match CheckHop1SegLink.parseArgs args {} with
  | some a => CheckHop1SegLink.run a
  | none => do
    IO.eprintln "usage: hop1-seg-link [<outer-meta.json>] [--vk <hop-1 root-vk.bin>] \
      [--out <key bytes file>]"
    return 2
