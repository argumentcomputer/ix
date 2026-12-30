import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.OuterLinkCheck
import Ix.Cert.ProgramBridge.RootCheck
import Ix.Cert.ProgramBridge.Retained
import Ix.Cert.ProgramBridge.WideCompressWrapProgram
import Lean.Data.Json

/-!
# The runnable hypotheses of the wide first hop of the shipped ladder (`Scripts/CheckWideHopPins.lean`)

Hop 1 of the shipped `lean-tiling2-v1` ladder is the wide lowering of `CompressWrap::verify_root`
of `MultiStark.compressWrapProgram` at the `compact` outer profile, under a key with stage-1
pinning. `tools/ep1-tiling2/outer-meta.json` pins that key by the BLAKE3 digest of its bytes
(`hop_pins[0].vk_digest`).

This runner derives the key in Lean and evaluates the Boolean hypotheses that
`Refine.EndToEnd.WideFirstHopMultiHopE2E.CompressWrapWidePinnedHop` needs for it:

* `digest_match`: `blake3 (encodeKey keyP)` is `hop_pins[0].vk_digest`, where `keyP` is the key of
  `outerKeyOfCertOf OuterProfile.compact.fri` for the compress-wrap entry with the stage-1 pinning
  flag set (the key `formalKeyOf (outerPinnedParams fri) …` that `outerKeyOfPlan` unpins);
* `entry`: the entry has the pinned callable number, the pin has call channel `1` and no tiling2
  claim shape;
* `outerLinkChecksB`, `rootChecksOfB`: the hypotheses of
  `Ix.Cert.ProgramBridge.outerLink_formalKey_of_checks` (the link at the unpinned system);
* `pinnedBounds`: `outerBoundsOkB` and the two-adicity bound at the pinned system (the hypotheses
  of `OuterLink.transport`);
* `wire`: `keyP.wireOk && keyP.check` (so that `decodeKey (encodeKey keyP) = some keyP`,
  `CryptixProofs.CertiFRI.P3.WireRoundTrip.decodeKey_encodeKey`);
* `keyChecksPinnedImported`: the key check of
  `Ix.Cert.ProgramBridge.outerVerify_pinned_source_sound_bits_124` at the preset `.ultraZk`
  (`compact`), field balance, plain constraints, for the one-shard pinned profile whose row
  budgets are the largest the pinned system allows.

It also evaluates the two hypotheses that
`Refine.EndToEnd.ShippedWideFirstHopE2E.ShippedWidePinnedHop` has in place of the provider
`WideStatementRootMirrorProvider` (the source refinement of the wide `CompressWrap::verify_root`,
proved in `IxCCAiur.Compression.Refine.Outer.WideCompressWrapRefines`):

* `matches`: `MultiStarkSource.WideCW.Matches`, that is, the program of
  `Aiur.Modules.prepare MultiStark.compressWrapProgram` is `MultiStarkSource.WideCW.program` and
  its tables are `IxVM_A.coreTables` (the derived `BEq` of the two structures);
* `retained`: `retainedOkB retainedNamesRec` on the certificate.

Usage: `wide-hop-pins [<outer-meta.json>] [--vk <hop-1 root-vk.bin>]`. With `--vk`, the bytes of
the file (the hop-1 verifying key of a bundle build, `stage1-compact/hop1/root-vk.bin`) are also
compared with the Lean-derived key bytes, and the decoded file key is described next to the Lean
key. Exit code 0 if and only if every check passes.

When the digest does not match, the runner also prints the digests of the variants of the
derivation (`candidateKey`: fixed tables padded or not, ROM circuits segmented or not, pinning
flag set or cleared), for diagnosis only.

It must run compiled: `lake exe wide-hop-pins` (the `lean_exe «wide-hop-pins»` target of
`lakefile.lean`).
-/

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System Profile Preset)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.IxVMBridge (callableIndexFast)
open Ix.Cert.ProgramBridge

namespace CheckWideHopPins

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

/-- The one-shard pinned multi-arity profile at the `compact` preset with the row budgets
`rows`, `lookupRows` (the fields of `outerPinnedIntermediateProfile false false rows lookupRows
"compact"` of `Refine.EndToEnd.CompressWrapMultiHopE2E`). -/
def pinnedCompactProfile (rows lookupRows : Nat) : Profile where
  fri := FriParams.ultraCompact400KBZk
  bounds := { Ix.Cert.MultiStark.OuterCompact.outerBounds with
    rows := rows, lookupRows := lookupRows }
  listSize := Preset.ultraZk.listBound
  zk := false
  stage1Pinning := true
  statementChecks := false
  rejectInactivePreprocessed := false

/-- One line describing a key: its flags, its size and the digest of its circuits. -/
def describeKey (k : Key) : String :=
  s!"stage1Pinning={k.params.stage1Pinning} logBlowup={k.params.logBlowup} \
    numQueries={k.params.numQueries} circuits={k.circuits.size} \
    fixed={k.preprocessedCommit.isSome} \
    vkDigest={hexBytes ⟨(Cryptix.CertiFRI.P3.Wire.encDigest k.vkDigest).toArray⟩}"

/-- **A variant of the pinned outer key derivation**, for diagnosing a digest mismatch: the
plan's function circuits, the fixed tables (padded to the outer profile's least trace height
with `pad`, as `outerInputs` does), and the vectorized ROM circuits with or without
segmentation. `pad = true, segmented = false` is the key of `outerKeyOfPlan` before it clears the
pinning flag. Only the variant of `outerKeyOfPlan` has a link theorem. -/
def candidateKey (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (pad segmented : Bool) : Except String Key := do
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOfPlan bc plan
  if pad then
    formalKeyOf (outerPinnedParams fri)
      (lowerPlanFunctionsOrdered callableId plan ++
        outerFixedTables (F := Fp) fixedMaps fri.logBlowup (2 ^ outerMinLogHeight fri) ++
        lowerRomCircuitsWithLayout (F := Fp) romWidths segmented .vectorized)
      (outerTables fri bc)
  else
    formalKeyOf (outerPinnedParams fri)
      (lowerFullInputs callableId plan fixedMaps romWidths fri.logBlowup segmented .vectorized)
      (fixedSourceOf ZMod.val bc).fixedTables

def run (metaFile : String) (vkFile? : Option String) : IO UInt32 := do
  let out ← IO.getStdout
  let pin ← readPin0 metaFile
  IO.println s!"{metaFile} hop_pins[0]: vk_digest={pin.vkDigest} \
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
  IO.println s!"matches={matchesOk} functions={source.program.functions.length} \
    (recursive verifier {MultiStarkSource.Recursion.program.functions.length})"
  let retainedOk := retainedOkB retainedNamesRec built.2
  IO.println s!"retained={retainedOk} names={retainedNamesRec.length}"
  out.flush
  let entryOk := entryIdx == pin.entryFnIndex && pin.entryCallChannel == 1 && pin.wide
  IO.println s!"entry={entryOk}"
  let t1 ← IO.monoMsNow
  let keyU ← IO.ofExcept (← IO.lazyPure fun _ => outerKeyOfCertOf fri built.2 ex entryIdx)
  let keyP : Key := { keyU with params := { keyU.params with stage1Pinning := true } }
  let vkBytes := encodeKey keyP
  let derived := hexBytes (Cryptix.CertiFRI.P3.blake3 vkBytes)
  let digestMatch := derived == pin.vkDigest
  IO.println s!"outerKeyOfCertOf (compact): {(← IO.monoMsNow) - t1} ms; \
    key bytes={vkBytes.size} circuits={keyP.circuits.size}"
  IO.println s!"digest_match={digestMatch} derived={derived} pinned={pin.vkDigest}"
  IO.println s!"lean key: {describeKey keyP}"
  out.flush
  unless digestMatch do
    -- Diagnosis only: which variant of the derivation, if any, has the pinned digest.
    for pad in [true, false] do
      for segmented in [false, true] do
        let tc ← IO.monoMsNow
        match ← IO.lazyPure fun _ => candidateKey fri bc idOf built.2.plan pad segmented with
        | .ok k =>
          let dPinned := hexBytes (Cryptix.CertiFRI.P3.blake3 (encodeKey k))
          let dUnpinned := hexBytes (Cryptix.CertiFRI.P3.blake3 (encodeKey (unpinKey k)))
          IO.println s!"candidate pad={pad} segmented={segmented}: \
            match={dPinned == pin.vkDigest || dUnpinned == pin.vkDigest} \
            blake3={dPinned} blake3_flag_cleared={dUnpinned} {describeKey k} \
            ({(← IO.monoMsNow) - tc} ms)"
        | .error e => IO.println s!"candidate pad={pad} segmented={segmented}: error: {e}"
        out.flush
  let mut vkFileOk := true
  if let some vkFile := vkFile? then
    let fileBytes ← IO.FS.readBinFile vkFile
    let fileDigest := hexBytes (Cryptix.CertiFRI.P3.blake3 fileBytes)
    vkFileOk := fileBytes.data == vkBytes.data && fileDigest == pin.vkDigest
    IO.println s!"vk_file={vkFileOk} {vkFile}: bytes={fileBytes.size} blake3={fileDigest} \
      equals_lean_key_bytes={fileBytes.data == vkBytes.data}"
    match decodeKey fileBytes with
    | some kf => IO.println s!"file key: {describeKey kf}"
    | none => IO.println "file key: decodeKey fails"
    out.flush
  let t2 ← IO.monoMsNow
  let linkOk := outerLinkChecksB fri bc idOf built.2.plan keyU
  IO.println s!"outerLinkChecksB={linkOk} ({(← IO.monoMsNow) - t2} ms)"
  out.flush
  let t3 ← IO.monoMsNow
  let rootOk := rootChecksOfB built.2 [8, 8] idOf entryIdx
  IO.println s!"rootChecksOfB={rootOk} ({(← IO.monoMsNow) - t3} ms)"
  out.flush
  let some sysU := keyU.toSystem
    | IO.eprintln "FAILED: the unpinned key has no system"; return 1
  let some sysP := keyP.toPinnedSystem
    | IO.eprintln "FAILED: the pinned key has no pinned system"; return 1
  let romWidths := romWidthsOfPlan bc built.2.plan
  let boundsOk := outerBoundsOkB sysP romWidths &&
    decide (sysP.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
  let rows := sysP.circuits.size * 2 ^ sysP.maxLogDegree
  let lookupRows := sysLookups sysP * 2 ^ sysP.maxLogDegree
  IO.println s!"pinnedBounds={boundsOk} circuits={sysP.circuits.size} \
    maxLogDegree={sysP.maxLogDegree} (unpinned {sysU.maxLogDegree}) \
    romLanes={romLanesSum romWidths} lookups={sysLookups sysP} numQueries={sysP.fri.numQueries}"
  out.flush
  let wireOk := keyP.wireOk && keyP.check
  IO.println s!"wire={wireOk}"
  let t4 ← IO.monoMsNow
  let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sysU (outerTables fri bc)
  let Pf := pinnedCompactProfile rows lookupRows
  let sysOk := Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk Pf .ultraZk sysP false true
  let gateOk := Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk Pf sysP
  IO.println s!"pinnedSysOk={sysOk} pinnedGateOk={gateOk} rows={rows} lookupRows={lookupRows}"
  out.flush
  let keyOk := Pf.keyChecksPinnedImported .ultraZk vkBytes T false true
  IO.println s!"keyChecksPinnedImported={keyOk} ({(← IO.monoMsNow) - t4} ms)"
  out.flush
  let ok := matchesOk && retainedOk && entryOk && digestMatch && vkFileOk && linkOk && rootOk &&
    boundsOk && wireOk && keyOk
  IO.println (if ok then "wide-hop-pins: all checks passed"
    else "wide-hop-pins: FAILED (see the lines above)")
  return if ok then 0 else 1

end CheckWideHopPins

def main (args : List String) : IO UInt32 :=
  match args with
  | [] => CheckWideHopPins.run "tools/ep1-tiling2/outer-meta.json" none
  | [metaFile] => CheckWideHopPins.run metaFile none
  | ["--vk", vkFile] => CheckWideHopPins.run "tools/ep1-tiling2/outer-meta.json" (some vkFile)
  | [metaFile, "--vk", vkFile] => CheckWideHopPins.run metaFile (some vkFile)
  | _ => do
    IO.eprintln "usage: wide-hop-pins [<outer-meta.json>] [--vk <hop-1 root-vk.bin>]"
    return 2
