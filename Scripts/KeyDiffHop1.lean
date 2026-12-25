import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.ProgramBridge.OuterKey
import Lean.Data.Json

/-!
# Which derivation has the pinned hop-1 key of the shipped ladder (`Scripts/KeyDiffHop1.lean`)

A diagnosis experiment, no proofs. Hop 1 of the shipped `lean-tiling2-v1` ladder is the wide
lowering of `CompressWrap::verify_root` of `MultiStark.compressWrapProgram` at the `compact` outer
profile; `tools/ep1-tiling2/outer-meta.json` pins its key by the BLAKE3 digest of the key bytes
(`hop_pins[0].vk_digest`). The key of `outerKeyOfPlan` with the pinning flag set does not have
that digest.

The Rust builder of that key (`Wrapper::new_with_fri_and_entry`,
`crates/stark-verifier/src/compress_wrap.rs`) makes a batch backend with a segmented ROM and
retunes every circuit's lookup grouping with `LookupGroupPolicy::FriAware` at the profile's query
count (`build_system_with_fri`, `crates/aiur/src/trace/stark.rs`). `formalKeyOf` retunes with
`Aiur.MultiStarkSpec.retune`, the mirror of `LookupGroupPolicy::FftDominance`. This runner derives
the key with the grouping of either policy (`retuneWithPolicy` for `FriAware`), with the ROM
circuits segmented or not, and with the fixed tables padded to the profile's least trace height
or not, and compares the digest of each variant with the pin.

For each variant it prints the BLAKE3 digest of the key bytes with the pinning flag set and
cleared and the digest of the circuits (the `vk_digest` field). It then prints, for every circuit
of the variant `fri-seg-pad` (the derivation read off the Rust builder), the sizes that enter the
digest of the circuits (`Cryptix.CertiFRI.P3.Wire.vkDigestPreimage`) and how the grouping differs from
that of `fft-seg-pad`, so that one run shows where a remaining difference is.

Usage: `key-diff-hop1 [<outer-meta.json>] [--out-dir DIR] [--vk FILE] [--all] [--only TAG]`.

* `--out-dir DIR` writes the key bytes of each variant to `DIR/hop1-lean-<variant>.vk` and the
  circuit names, one per line, to `DIR/hop1-names.txt` (the inputs of `Scripts/KeyDiff.lean`).
* `--vk FILE` compares the bytes of `FILE` (the hop-1 verifying key of a bundle build,
  `stage1-compact/hop1/root-vk.bin`) with each variant: byte equality, and per component of the
  decoded keys.
* `--all` also derives the three `FftDominance` variants that the wide-hop runner already tried
  (`Scripts/CheckWideHopPins.lean`); `fft-seg-pad` is always derived, as a control.
* `--only TAG` derives the one variant `TAG` (`fri-seg-pad`, `fft-unseg-nopad`, …), without the
  per-circuit comparison of the two policies.

Exit code `0` if and only if some variant has the pinned digest (and, with `--vk`, the file has
the bytes of that variant).

It must run compiled (`lean_exe «key-diff-hop1»`).
-/

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.IxVMBridge (callableIndexFast)
open Ix.Cert.ProgramBridge

namespace KeyDiffHop1

def hexList (l : List UInt8) : String :=
  String.join (l.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

def hexBytes (b : ByteArray) : String := hexList b.toList

/-- `hop_pins[0].vk_digest` of an `outer-meta.json`. -/
def readPin0 (metaFile : String) : IO String := do
  let text ← IO.FS.readFile metaFile
  let j ← IO.ofExcept (Lean.Json.parse text)
  let pins ← IO.ofExcept (j.getObjValAs? (Array Lean.Json) "hop_pins")
  let some p := pins[0]?
    | throw (IO.userError s!"{metaFile}: hop_pins is empty")
  IO.ofExcept (p.getObjValAs? String "vk_digest")

/-- A variant of the hop-1 key derivation. -/
structure Variant where
  /-- Lookup grouping of `LookupGroupPolicy::FriAware` at the profile's query count
  (`retuneWithPolicy`); otherwise that of `FftDominance` (`retune`, as `formalKeyOf`). -/
  friAware : Bool
  /-- The ROM circuits carry their segment boundary lookups (a batch backend). -/
  segmented : Bool
  /-- The fixed tables are padded to the profile's least trace height. -/
  pad : Bool

def Variant.tag (v : Variant) : String :=
  (if v.friAware then "fri" else "fft") ++ "-" ++ (if v.segmented then "seg" else "unseg") ++ "-"
    ++ (if v.pad then "pad" else "nopad")

/-- The derivation read off the Rust builder of the shipped hop-1 key. -/
def predicted : Variant := ⟨true, true, true⟩

/-- The same derivation with the grouping of `formalKeyOf`. -/
def control : Variant := ⟨false, true, true⟩

/-- The digests the wide-hop runner printed for the `FftDominance` variants
(`plans/release-0.5/fix-1214/notes/widehop.md`, section 4.2), by tag. -/
def knownFft : List (String × String) :=
  [("fft-unseg-pad", "a3d47d530ae77091bb9c8a7888466aa657b0ebd0b84c40018b8868dcb1c2525e"),
   ("fft-seg-pad", "e1fe9c1464af5d3b18c020d4794d5b81aa0b0a7de70b70d19ef96d0798199329"),
   ("fft-unseg-nopad", "1681402b1f576f1f751d3ec00999d69aa0bc332dcc4855732a220196841babbf"),
   ("fft-seg-nopad", "ca7f839816c8a607b932de87fb4484152195b5e06c2aa62b29671e1c184a81aa")]

/-- The circuit inputs of a variant: the plan's function circuits, the fixed tables, the
vectorized ROM circuits. -/
def variantInputs (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (segmented pad : Bool) :
    Except String (List (CircuitInput Fp)) := do
  let fixedMaps ← fixedMapsOf bc
  let romWidths := romWidthsOfPlan bc plan
  let tables : List (CircuitInput Fp) :=
    if pad then outerFixedTables (F := Fp) fixedMaps fri.logBlowup (2 ^ outerMinLogHeight fri)
    else lowerFixedTables (F := Fp) fixedMaps fri.logBlowup
  pure (lowerPlanFunctionsOrdered callableId plan ++ tables ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths segmented .vectorized)

/-- The lowered circuit of an input under a grouping policy: `KeyGraph.lowerInput` for
`FftDominance`; for `FriAware`, `retuneWithPolicy` at the profile's blowup and query count,
transparent (`build_system_with_fri` passes `is_zk = false`). -/
def lowerWith (fri : FriParams) (friAware : Bool) (inp : CircuitInput Fp) : CompiledCircuit Fp :=
  if friAware then
    retuneWithPolicy (compileCircuit inp goldilocksExtDegree) (2 ^ fri.logBlowup)
      goldilocksExtDegree false fri.numQueries .friAware
  else lowerInput fri.logBlowup goldilocksExtDegree inp

/-- The key of a variant: `formalKeyOf` with the variant's lowering in place of
`KeyGraph.lowerInput`, under the outer parameters with the pinning flag set. -/
def variantKey (fri : FriParams) (friAware : Bool) (inputs : List (CircuitInput Fp))
    (tables : Array Ix.Cert.MultiStark.FixedTables.Table) : Except String Key := do
  let cs ← inputs.mapM fun inp => keyCircuitOf toFelt inp (lowerWith fri friAware inp)
  if cs.toArray.all (·.preprocessedHeight == 0) then
    assembleKey (outerPinnedParams fri) cs.toArray none
  else
    let template ← assembleKey (outerPinnedParams fri) cs.toArray (some #[default])
    withFixedRoot template tables

/-- The circuit names and the key of a variant. -/
def deriveVariant (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (v : Variant) : Except String (Array String × Key) := do
  let inputs ← variantInputs fri bc callableId plan v.segmented v.pad
  let tables :=
    if v.pad then outerTables fri bc else (fixedSourceOf ZMod.val bc).fixedTables
  let k ← variantKey fri v.friAware inputs tables
  pure ((inputs.map (·.name)).toArray, k)

/-- The first eight bytes of the BLAKE3 digest of a circuit record's encoding. -/
def recordTag (c : KeyCircuit) : String :=
  hexList ((blake3 ⟨(encKeyCircuit c).toArray⟩).toList.take 8)

/-- The sizes of a circuit record that enter the digest of the circuits. -/
def circuitLine (logBlowup : Nat) (name : String) (i : Nat) (c : KeyCircuit) : String :=
  let um := match KeyCircuit.validate logBlowup c with
    | some d => toString d
    | none => "?"
  s!"circuit[{i}] {name}: main_width={c.mainWidth} \
    prep={c.preprocessedWidth}x{c.preprocessedHeight} lookups={c.graph.lookups.size} \
    lookup_group_size={c.lookupGroupSize} stage2_width={c.stage2Width} \
    constraint_count={c.constraintCount} max_constraint_degree={c.maxConstraintDegree} \
    lookup_prefix_len={c.lookupPrefixLen} user_max={um} nodes={c.graph.nodes.size} \
    zeros={c.graph.zeros.size} record={recordTag c}"

/-- How the record of a circuit under `FriAware` differs from the one under `FftDominance`. -/
def policyNote (a b : KeyCircuit) : String :=
  if encKeyCircuit a == encKeyCircuit b then "same as fft"
  else
    let la := a.graph.lookups.toList.map encLookup
    let lb := b.graph.lookups.toList.map encLookup
    s!"fft: lookup_group_size={b.lookupGroupSize} stage2_width={b.stage2Width} \
      max_constraint_degree={b.maxConstraintDegree} record={recordTag b}; \
      lookups_reordered={la != lb}"

/-- The circuits of the common prefix of two keys whose records differ. -/
def differingCircuits (a b : Key) : List Nat :=
  (List.range (min a.circuits.size b.circuits.size)).filter fun i =>
    match a.circuits[i]?, b.circuits[i]? with
    | some x, some y => encKeyCircuit x != encKeyCircuit y
    | _, _ => true

/-- One line comparing a variant with the decoded key of a file. -/
def fileLine (tag : String) (k : Key) (fileBytes : ByteArray) (fk : Option Key) : String :=
  let bytesEq := (encodeKey k).data == fileBytes.data
  match fk with
  | none => s!"vk file vs {tag}: bytes_equal={bytesEq} (the file is not a layout-7 key)"
  | some f =>
    let dc := differingCircuits k f
    s!"vk file vs {tag}: bytes_equal={bytesEq} params_equal={k.params == f.params} \
      vk_digest_equal={k.vkDigest == f.vkDigest} circuits={k.circuits.size}/{f.circuits.size} \
      differing_circuits={dc.length} {dc} \
      commit_equal={k.preprocessedCommit == f.preprocessedCommit} \
      indices_equal={k.preprocessedIndices == f.preprocessedIndices}"

structure Args where
  metaFile : String := "tools/ep1-tiling2/outer-meta.json"
  outDir : Option String := none
  vkFile : Option String := none
  all : Bool := false
  only : Option String := none

def parseArgs : List String → Args → Option Args
  | [], acc => some acc
  | "--out-dir" :: d :: rest, acc => parseArgs rest { acc with outDir := some d }
  | "--vk" :: f :: rest, acc => parseArgs rest { acc with vkFile := some f }
  | "--all" :: rest, acc => parseArgs rest { acc with all := true }
  | "--only" :: t :: rest, acc => parseArgs rest { acc with only := some t }
  | f :: rest, acc =>
    if f.startsWith "--" then none else parseArgs rest { acc with metaFile := f }

def run (args : Args) : IO UInt32 := do
  let out ← IO.getStdout
  let pinned ← readPin0 args.metaFile
  IO.println s!"{args.metaFile} hop_pins[0].vk_digest={pinned}"
  let entry := MultiStark.compressWrapEntry
  let fri := OuterProfile.compact.fri
  IO.println s!"profile compact: log_blowup={fri.logBlowup} \
    log_final_poly_len={fri.logFinalPolyLen} max_log_arity={fri.maxLogArity} \
    num_queries={fri.numQueries} commit_pow={fri.commitPowBits} query_pow={fri.queryPowBits}; \
    least fixed-table height={2 ^ outerMinLogHeight fri}"
  let t0 ← IO.monoMsNow
  let prepared ← IO.ofExcept (← IO.lazyPure fun _ =>
    Modules.prepare MultiStark.compressWrapProgram [entry])
  let source : Aiur.Generic.Source Fp := prepared.environment.source
  let built ← IO.ofExcept (← IO.lazyPure fun _ =>
    buildExportedOf source entry MultiStark.functionGroups)
  let ex ← IO.ofExcept (← IO.lazyPure fun _ => source.exportExecution [entry])
  let bc := certBytecodeOf built.2 ex
  let idOf := callableIndexFast bc
  let romWidths := romWidthsOfPlan bc built.2.plan
  IO.println s!"prepare + buildExportedOf + exportExecution: {(← IO.monoMsNow) - t0} ms; \
    entry {entry} has callable number {idOf entry}; rom_widths={romWidths}"
  out.flush
  if let some dir := args.outDir then IO.FS.createDirAll dir
  let allVariants : List Variant :=
    [predicted, ⟨true, false, true⟩, ⟨true, true, false⟩, ⟨true, false, false⟩, control,
      ⟨false, false, true⟩, ⟨false, true, false⟩, ⟨false, false, false⟩]
  let variants : List Variant :=
    match args.only with
    | some t => allVariants.filter (·.tag == t)
    | none => if args.all then allVariants else allVariants.take 5
  if variants.isEmpty then
    IO.eprintln s!"no variant has the tag given to --only; the tags are \
      {allVariants.map (·.tag)}"
    return 2
  let mut keys : Array (Variant × Key) := #[]
  let mut names : Array String := #[]
  let mut matching : Option Variant := none
  let mut controlsOk := true
  for v in variants do
    let tc ← IO.monoMsNow
    let result ← IO.lazyPure fun _ => deriveVariant fri bc idOf built.2.plan v
    match result with
    | .error e => IO.println s!"variant {v.tag}: error: {e}"
    | .ok (ns, k) =>
      let bytes := encodeKey k
      let dPinned := hexBytes (blake3 bytes)
      let dCleared := hexBytes (blake3 (encodeKey (unpinKey k)))
      let isMatch := dPinned == pinned
      let clearedMatch := dCleared == pinned
      IO.println s!"variant {v.tag}: match={isMatch} blake3={dPinned} \
        flag_cleared_match={clearedMatch} blake3_flag_cleared={dCleared} \
        vk_digest={hexList (encDigest k.vkDigest)} bytes={bytes.size} \
        circuits={k.circuits.size} ({(← IO.monoMsNow) - tc} ms)"
      match knownFft.lookup v.tag with
      | some d =>
        let same := d == dPinned
        controlsOk := controlsOk && same
        IO.println s!"  control: {v.tag} has the digest the wide-hop runner printed: {same}"
      | none => pure ()
      if isMatch && matching.isNone then matching := some v
      if names.isEmpty then names := ns
      if let some dir := args.outDir then
        IO.FS.writeBinFile (System.FilePath.mk dir / s!"hop1-lean-{v.tag}.vk") bytes
      keys := keys.push (v, k)
    out.flush
  match matching with
  | some v => IO.println s!"digest_match=true variant={v.tag} pinned={pinned}"
  | none => IO.println s!"digest_match=false (no variant has the pinned digest) pinned={pinned}"
  -- The sizes of every circuit that enter the digest of the circuits, for the predicted variant.
  let keyOf (v : Variant) : Option Key := (keys.find? (·.1.tag == v.tag)).map (·.2)
  if let some dir := args.outDir then
    unless names.isEmpty do
      IO.FS.writeFile (System.FilePath.mk dir / "hop1-names.txt")
        (String.intercalate "\n" names.toList ++ "\n")
  match keyOf predicted, keyOf control with
  | some kp, some kc =>
    let dc := differingCircuits kp kc
    IO.println s!"{predicted.tag} against {control.tag}: {dc.length} of {kp.circuits.size} \
      circuit records differ: {dc}"
    for (c, i) in kp.circuits.toList.zipIdx do
      let note := match kc.circuits[i]? with
        | some c' => policyNote c c'
        | none => "no fft record"
      IO.println s!"  {circuitLine fri.logBlowup (names.getD i "?") i c} [{note}]"
  | _, _ => IO.println "per-circuit table skipped: the predicted or the control variant failed"
  out.flush
  let mut fileOk := true
  if let some vkFile := args.vkFile then
    let fileBytes ← IO.FS.readBinFile vkFile
    let fileDigest := hexBytes (blake3 fileBytes)
    let fk := Decoder.run Wire.key fileBytes
    IO.println s!"vk file {vkFile}: bytes={fileBytes.size} blake3={fileDigest} \
      has_pinned_digest={fileDigest == pinned}"
    for (v, k) in keys do
      IO.println s!"  {fileLine v.tag k fileBytes fk}"
    fileOk := match matching with
      | some v => (keyOf v).any fun k => (encodeKey k).data == fileBytes.data
      | none => false
    out.flush
  let ok := matching.isSome && fileOk && controlsOk
  IO.println (if ok then "key-diff-hop1: a variant has the pinned digest"
    else "key-diff-hop1: FAILED (see the lines above)")
  return if ok then 0 else 1

end KeyDiffHop1

def main (args : List String) : IO UInt32 :=
  match KeyDiffHop1.parseArgs args {} with
  | some a => KeyDiffHop1.run a
  | none => do
    IO.eprintln "usage: key-diff-hop1 [<outer-meta.json>] [--out-dir DIR] [--vk FILE] [--all] \
      [--only TAG]"
    return 2
