import MultiStark
import MultiStark.FunctionGroups
import MultiStark.Package
import MultiStark.Modules.V7.AggregateV7Package
import MultiStark.Modules.V7.FixedHopV7Full
import MultiStark.Modules.V7.PureVerifierV7
import MultiStark.FixedIxvmKey
import MultiStark.FixedIxvmKeyV7
import MultiStark.CompressGLBLS
import MultiStark.StarkShrink
import MultiStark.StarkShrinkNarrow
import Aiur.Artifact
import Aiur.Trace.Export
import Aiur.Optimized.Grouping.Snapshot
import Blake3.Rust

open Aiur Lean

private def blake3Hex (bytes : ByteArray) : String :=
  String.join ((Blake3.Rust.hash bytes).val.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    if digits.length == 1 then s!"0{String.ofList digits}" else String.ofList digits)

private instance : ToJson MultiStark.F := ⟨fun x => toJson x.val⟩
private instance : ToJson MultiStark.CompressGLBLS.F := ⟨fun x => toJson x.val⟩

/-- The function groups: none with `--ungrouped`, those of the JSON file after
`--groups` (`[[name, [function, …]], …]`, as the wrap policies under
`crates/stark-verifier/compress-wrap/` store them), else `defaultGroups`. -/
def readGroups (args : List String)
    (defaultGroups : List (String × List String) := MultiStark.functionGroups) :
    IO (List (String × List String)) := do
  if args.contains "--ungrouped" then return []
  match args.dropWhile (· != "--groups") with
  | _ :: path :: _ =>
    IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile path))))
  | [_] => throw (IO.userError "--groups needs a file")
  | [] => return defaultGroups

/-- Optional `IxVM` verifying-key file after `--ixvm-vk` for fixed-`kind=0` aggregation. -/
def readIxvmVkArg (args : List String) : IO (Option String) := do
  match args.dropWhile (· != "--ixvm-vk") with
  | _ :: path :: _ => return some path
  | [_] => throw (IO.userError "--ixvm-vk needs a file")
  | [] => return none

/-- Optional curve name after `--curve` (`bls12-381`; legacy BN254 removed in 0.6.0). -/
def readCurveArg (args : List String) : IO (Option String) := do
  match args.dropWhile (· != "--curve") with
  | _ :: curve :: _ =>
    if curve == "bls12-381" || curve == "bls12_381" then
      return some "bls12-381"
    else
      throw (IO.userError s!"unsupported --curve {curve}; expected bls12-381 (BN254/EP3 was removed in Ix 0.6.0)")
  | [_] => throw (IO.userError "--curve needs a value (bls12-381)")
  | [] => return none

/-- Optional predecessor verifying-key file after `--fixed-hop` for
`MultiStark.StarkShrinkNarrow.FixedHopKey`. -/
def readFixedHopArg (args : List String) : IO (Option String) := do
  match args.dropWhile (· != "--fixed-hop") with
  | _ :: path :: _ => return some path
  | [_] => throw (IO.userError "--fixed-hop needs a predecessor verifying-key file")
  | [] => return none

/-- Optional inner Protocol `v7` verifying-key file for `--fixed-hop-v7`:
accepts either `--fixed-hop-v7 --inner-vk <vk>` (in either flag order) or
shorthand `--fixed-hop-v7 <vk>`. -/
def readInnerVkArg (args : List String) : IO (Option String) := do
  match args.dropWhile (· != "--inner-vk") with
  | _ :: path :: _ => return some path
  | [_] => throw (IO.userError "--inner-vk needs a Protocol v7 verifying-key file")
  | [] =>
    match args.dropWhile (· != "--fixed-hop-v7") with
    | _ :: path :: _ =>
      if path.startsWith "--" then return none else return some path
    | _ => return none

/-- Optional positional output path after the subcommand, skipping flags,
`--groups FILE`, `--ixvm-vk FILE`, `--fixed-hop FILE`, `--inner-vk FILE`,
`--fixed-hop-v7 [FILE]`, and `--curve CURVE`. -/
def readOutputArg (args : List String) : Option String :=
  let rec go : List String → Option String
    | [] => none
    | "--groups" :: _ :: rest => go rest
    | "--ixvm-vk" :: _ :: rest => go rest
    | "--fixed-hop" :: _ :: rest => go rest
    | "--inner-vk" :: _ :: rest => go rest
    | "--fixed-hop-v7" :: next :: rest =>
      if next.startsWith "--" then go (next :: rest)
      else if args.contains "--inner-vk" then go (next :: rest)
      else go rest
    | "--curve" :: _ :: rest => go rest
    | arg :: rest => if arg.startsWith "--" then go rest else some arg
  go (args.drop 1)

unsafe def main (args : List String) : IO Unit := do
  let mode := args.headD "check"
  if mode == "verify-v7" then
    let rest := args.drop 1
    let isZk := rest.contains "--zk"
    let tamperTest := rest.contains "--tamper-test"
    let positional := rest.filter fun a => !a.startsWith "--"
    match positional with
    | [vkPath, claimsPath, envPath] =>
      let vk ← IO.FS.readBinFile vkPath
      let claims ← IO.FS.readBinFile claimsPath
      let env ← IO.FS.readBinFile envPath
      let t0 ← IO.monoNanosNow
      match MultiStark.V7.PureVerifierV7.verifyV7EnvelopeBytes isZk vk claims env with
      | .ok () =>
        let dtMs := ((← IO.monoNanosNow) - t0) / 1000000
        IO.println s!"ACCEPT (zk={isZk}, {dtMs} ms, env={env.size} B)"
      | .error e =>
        throw (IO.userError s!"REJECT (zk={isZk}): {e}")
      if tamperTest then
        let flipBit (bs : ByteArray) (idx : Nat) : ByteArray :=
          bs.set! idx ((bs.get! idx) ^^^ 1)
        let expectReject (tag : String) (zk' : Bool) (c' e' : ByteArray) : IO Unit := do
          match MultiStark.V7.PureVerifierV7.verifyV7EnvelopeBytes zk' vk c' e' with
          | .ok () => throw (IO.userError s!"TAMPER UNEXPECTED ACCEPT: {tag}")
          | .error _ => pure ()
        expectReject "header-1bit" isZk claims (flipBit env 20)
        expectReject "body-1bit" isZk claims (flipBit env (141 + (env.size - 141) / 2))
        expectReject "claim-1bit" isZk (flipBit claims (claims.size - 1)) env
        expectReject "cross-mode" (!isZk) claims env
        IO.println "TAMPER-SUITE: 4/4 REJECT (header-1bit, body-1bit, claim-1bit, cross-mode)"
      return
    | _ =>
      throw (IO.userError "usage: stark-export verify-v7 [--zk] [--tamper-test] <vk.bin> <claims.bin> <envelope.bin>")
  let ixvmVkPath? ← readIxvmVkArg args
  let fixedHopPath? ← readFixedHopArg args
  let fixedHopV7 := args.contains "--fixed-hop-v7"
  let innerVkPath? ← readInnerVkArg args
  let starkShrinkNarrow := args.contains "--stark-shrink-narrow"
  let aggregateV7 := args.contains "--aggregate-v7"
  let defaultGroups := if starkShrinkNarrow || fixedHopPath?.isSome || fixedHopV7 then
      []
    else if aggregateV7 && ixvmVkPath?.isSome then
      MultiStark.FixedIxvmKey.fixedIxvmV7FunctionGroups
    else if aggregateV7 then
      MultiStark.aggregateV7FunctionGroups
    else if ixvmVkPath?.isSome then
      MultiStark.FixedIxvmKey.fixedIxvmFunctionGroups
    else MultiStark.functionGroups
  let groups ← readGroups args defaultGroups
  let curve ← readCurveArg args
  unless ["check", "digest", "export", "export-trace", "grouping-snapshot", "verify-v7"].contains mode do
    throw (IO.userError "usage: stark-export check|digest|export|export-trace|grouping-snapshot [output] [--aggregate-v7 [--ixvm-vk FILE] | --fixed-hop-v7 --inner-vk FILE | --compress-gl-bls12-381 [--curve bls12-381]] [--ungrouped|--groups FILE] | verify-v7 [--zk] [--tamper-test] <vk.bin> <claims.bin> <envelope.bin>")
  let aggregate := args.contains "--aggregate"
  let compressWrap := args.contains "--compress-wrap"
  let starkShrink := args.contains "--stark-shrink"
  let compressGLBLSFlag := args.contains "--compress-gl-bls12-381" || args.contains "--compress-gl"
  let selectedCount :=
    (if aggregate then 1 else 0) + (if aggregateV7 then 1 else 0) + (if fixedHopV7 then 1 else 0) +
    (if compressWrap then 1 else 0) + (if starkShrink then 1 else 0) +
    (if starkShrinkNarrow then 1 else 0) + (if fixedHopPath?.isSome then 1 else 0) +
    (if compressGLBLSFlag then 1 else 0)
  if selectedCount > 1 then
    throw (IO.userError "--aggregate-v7, --fixed-hop-v7, and --compress-gl-bls12-381 select different programs")
  if aggregate || compressWrap || starkShrink || starkShrinkNarrow || fixedHopPath?.isSome then
    throw (IO.userError "Protocol v6 MultiStark export modes (--aggregate, --compress-wrap, --stark-shrink, --stark-shrink-narrow, --fixed-hop) were retired in Ix 0.6.0; use --aggregate-v7 [--ixvm-vk FILE], --fixed-hop-v7 --inner-vk FILE, verify-v7, or quarantined --compress-gl-bls12-381")
  if ixvmVkPath?.isSome && !aggregateV7 then
    throw (IO.userError "--ixvm-vk requires --aggregate-v7")
  if args.contains "--inner-vk" && !fixedHopV7 then
    throw (IO.userError "--inner-vk requires --fixed-hop-v7")
  if !compressGLBLSFlag && curve.isSome then
    throw (IO.userError "--curve is only supported with --compress-gl-bls12-381")
  if !aggregateV7 && !fixedHopV7 && !compressGLBLSFlag then
    throw (IO.userError "Protocol v6 bare recursion export was retired in Ix 0.6.0; pass --aggregate-v7 [--ixvm-vk FILE], --fixed-hop-v7 --inner-vk FILE, verify-v7, or quarantined --compress-gl-bls12-381")
  if fixedHopV7 then
    let some vkPath := innerVkPath?
      | throw (IO.userError "--fixed-hop-v7 requires --inner-vk <aggregation-v7.vk> (or --fixed-hop-v7 <vk>)")
    let vkBytes ← IO.FS.readBinFile vkPath
    let digest ← IO.ofExcept (MultiStark.V7.FixedHopV7Full.digestWithInnerVk vkBytes)
    if mode == "digest" then
      IO.println digest
      return
    let stats ← IO.ofExcept (MultiStark.V7.FixedHopV7Full.innerVkTableStats vkBytes)
    IO.eprintln s!"MultiStark fixed-hop-v7 (inner VK {blake3Hex vkBytes}, vk64={stats.vkDigest64Hex}, circuits={stats.circuits}, nodes={stats.totalNodes} -> {stats.packedNodeRows} packed rows, lookups={stats.totalLookups}) program {digest}"
    if mode == "export" || mode == "export-trace" then
      let trace := mode == "export-trace"
      IO.eprintln (if trace
        then "Compiling FixedHopV7Full (narrow-tiling v7 shrinker) bytecode, circuits and witness population plans..."
        else "Compiling FixedHopV7Full (narrow-tiling v7 shrinker) bytecode...")
      let package ← MultiStark.V7.FixedHopV7Full.compilePackage vkBytes trace groups
      let path := (readOutputArg args).getD "/tmp/ix-fixed-hop-v7.ixa"
      Artifact.write path package
      IO.eprintln s!"Wrote {path}"
      return
    let source ← IO.ofExcept (MultiStark.V7.FixedHopV7Full.programWithInnerVk vkBytes)
    let prepared ← IO.ofExcept (Modules.prepareWithKey ZMod.val source [MultiStark.V7.FixedHopV7Full.rootEntry])
    IO.eprintln "Compiling FixedHopV7Full (narrow-tiling v7 shrinker) bytecode..."
    let specialized ← IO.ofExcept
      (Generic.specializeWithKey ZMod.val prepared.environment.source prepared.entries)
    let inlined ← IO.ofExcept
      (Inlining.prepareChecked specialized.program specialized.valid.1
        specialized.inlineNames prepared.entries)
    let exported ← IO.ofExcept (prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
    IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
    if mode == "check" then return
    let compiled ← IO.ofExcept (prepared.compileOptimized {})
    let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
    let (cfg, _) ← IO.ofExcept
      (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
    let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
      (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
    let path := (readOutputArg args).getD "/tmp/fixed-hop-v7-grouping.json"
    IO.FS.writeFile path (toJson snapshot).compress
    IO.eprintln s!"Wrote grouping snapshot {path}"
    return
  if aggregateV7 then
    if let some vkPath := ixvmVkPath? then
      let vkBytes ← IO.FS.readBinFile vkPath
      let digest ← IO.ofExcept (MultiStark.FixedIxvmKey.aggregateV7DigestWithIxvmKey vkBytes)
      if mode == "digest" then
        IO.println digest
        return
      IO.eprintln s!"MultiStark aggregate-v7 (fixed IxVM VK {blake3Hex vkBytes}) program {digest}"
      if mode == "export" || mode == "export-trace" then
        let trace := mode == "export-trace"
        IO.eprintln (if trace
          then "Compiling Protocol v7 fixed-IxVM-VK aggregator bytecode, circuits and witness population plans..."
          else "Compiling Protocol v7 fixed-IxVM-VK aggregator bytecode...")
        let package ← MultiStark.FixedIxvmKey.compileAggregateV7WithIxvmKeyPackage vkBytes groups trace
        let path := (readOutputArg args).getD "/tmp/ix-aggr-v7-fixed-ixvm.ixa"
        Artifact.write path package
        IO.eprintln s!"Wrote {path}"
        return
      let source ← IO.ofExcept (MultiStark.FixedIxvmKey.aggregateV7ProgramWithIxvmKey vkBytes)
      let prepared ← IO.ofExcept (Modules.prepareWithKey ZMod.val source [MultiStark.aggregateV7Entry])
      IO.eprintln "Compiling Protocol v7 fixed-IxVM-VK aggregator bytecode..."
      let specialized ← IO.ofExcept
        (Generic.specializeWithKey ZMod.val prepared.environment.source prepared.entries)
      let inlined ← IO.ofExcept
        (Inlining.prepareChecked specialized.program specialized.valid.1
          specialized.inlineNames prepared.entries)
      let exported ← IO.ofExcept (prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
      IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
      if mode == "check" then return
      let compiled ← IO.ofExcept (prepared.compileOptimized {})
      let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
      let (cfg, _) ← IO.ofExcept
        (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
      let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
        (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
      let path := (readOutputArg args).getD "/tmp/aggregate-v7-fixed-ixvm-grouping.json"
      IO.FS.writeFile path (toJson snapshot).compress
      IO.eprintln s!"Wrote grouping snapshot {path}"
      return
    if mode == "digest" then
      IO.println MultiStark.V7.aggregateV7CompactDigest
      return
    IO.eprintln s!"MultiStark aggregate-v7 program {MultiStark.V7.aggregateV7CompactDigest}"
    if mode == "export" || mode == "export-trace" then
      let trace := mode == "export-trace"
      IO.eprintln (if trace
        then "Compiling Protocol v7 recursive aggregator bytecode, circuits and witness population plans..."
        else "Compiling Protocol v7 recursive aggregator bytecode...")
      let package ← MultiStark.V7.compileAggregateV7Package groups trace
      let path := (readOutputArg args).getD "/tmp/ix-aggr-v7.ixa"
      Artifact.write path package
      IO.eprintln s!"Wrote {path}"
      return
    let prepared ← IO.ofExcept (Modules.prepare MultiStark.V7.aggregateV7CompactProgram [MultiStark.aggregateV7Entry])
    IO.eprintln "Compiling Protocol v7 recursive aggregator bytecode..."
    let exported ← IO.ofExcept prepared.exportExecution
    IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
    if mode == "check" then return
    let compiled ← IO.ofExcept (prepared.compileOptimized {})
    let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
    let (cfg, _) ← IO.ofExcept
      (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
    let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
      (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
    let path := (readOutputArg args).getD "/tmp/aggregate-v7-grouping.json"
    IO.FS.writeFile path (toJson snapshot).compress
    IO.eprintln s!"Wrote grouping snapshot {path}"
    return
  if let some vkPath := fixedHopPath? then
    let vkBytes ← IO.FS.readBinFile vkPath
    let program := MultiStark.StarkShrinkNarrow.FixedHopKey.program vkBytes
    let entry := MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
    let digest := MultiStark.hexDigest (reprStr program)
    if mode == "digest" then
      IO.println digest
      return
    IO.eprintln s!"MultiStark fixed-hop (pred VK {blake3Hex vkBytes}) program {digest}"
    if mode == "export" || mode == "export-trace" then
      let trace := mode == "export-trace"
      IO.eprintln (if trace
        then "Compiling FixedHop (narrow-tiling) bytecode, circuits and witness population plans..."
        else "Compiling FixedHop (narrow-tiling) bytecode...")
      let package ← MultiStark.StarkShrinkNarrow.FixedHopKey.compilePackage vkBytes trace groups
      let path := (readOutputArg args).getD "/tmp/ix-fixed-hop.ixa"
      Artifact.write path package
      IO.eprintln s!"Wrote {path}"
      return
    let prepared ← IO.ofExcept (Modules.prepare program [entry])
    IO.eprintln "Compiling FixedHop (narrow-tiling) bytecode..."
    let exported ← IO.ofExcept prepared.exportExecution
    IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
    if mode == "check" then return
    let compiled ← IO.ofExcept (prepared.compileOptimized {})
    let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
    let (cfg, _) ← IO.ofExcept
      (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
    let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
      (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
    let path := (readOutputArg args).getD "/tmp/fixed-hop-grouping.json"
    IO.FS.writeFile path (toJson snapshot).compress
    IO.eprintln s!"Wrote grouping snapshot {path}"
    return
  if starkShrinkNarrow then
    if mode == "digest" then
      IO.println MultiStark.StarkShrinkNarrow.compressWrapDigest
      return
    IO.eprintln s!"MultiStark stark-shrink-narrow program {MultiStark.StarkShrinkNarrow.compressWrapDigest}"
    if mode == "export" || mode == "export-trace" then
      let trace := mode == "export-trace"
      IO.eprintln (if trace
        then "Compiling StarkShrinkNarrow bytecode, circuits and witness population plans..."
        else "Compiling StarkShrinkNarrow bytecode...")
      let package ← MultiStark.StarkShrinkNarrow.compilePackage trace groups
      let path := (readOutputArg args).getD "/tmp/ix-stark-shrink-narrow.ixa"
      Artifact.write path package
      IO.eprintln s!"Wrote {path}"
      return
    let prepared ← IO.ofExcept (Modules.prepare MultiStark.StarkShrinkNarrow.compressWrapProgram [MultiStark.StarkShrinkNarrow.compressWrapEntry])
    IO.eprintln "Compiling StarkShrinkNarrow bytecode..."
    let exported ← IO.ofExcept prepared.exportExecution
    IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
    if mode == "check" then return
    let compiled ← IO.ofExcept (prepared.compileOptimized {})
    let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
    let (cfg, _) ← IO.ofExcept
      (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
    let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
      (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
    let path := (readOutputArg args).getD "/tmp/stark-shrink-narrow-grouping.json"
    IO.FS.writeFile path (toJson snapshot).compress
    IO.eprintln s!"Wrote grouping snapshot {path}"
    return
  if let some vkPath := ixvmVkPath? then
    let vkBytes ← IO.FS.readBinFile vkPath
    let digest ← IO.ofExcept (MultiStark.FixedIxvmKey.aggregateDigestWithIxvmKey vkBytes)
    if mode == "digest" then
      IO.println digest
      return
    IO.eprintln s!"MultiStark aggregate (fixed IxVM VK {blake3Hex vkBytes}) program {digest}"
    if mode == "export" || mode == "export-trace" then
      let trace := mode == "export-trace"
      IO.eprintln (if trace
        then "Compiling fixed-IxVM-VK aggregator bytecode, circuits and witness population plans..."
        else "Compiling fixed-IxVM-VK aggregator bytecode...")
      let package ← MultiStark.FixedIxvmKey.compileAggregateWithIxvmKeyPackage vkBytes groups trace
      let path := (readOutputArg args).getD "/tmp/ix-aggregate-fixed-ixvm.ixa"
      Artifact.write path package
      IO.eprintln s!"Wrote {path}"
      return
    let source ← IO.ofExcept (MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKey vkBytes)
    let prepared ← IO.ofExcept (Modules.prepareWithKey ZMod.val source [MultiStark.aggregateEntry])
    IO.eprintln "Compiling fixed-IxVM-VK aggregator bytecode..."
    let specialized ← IO.ofExcept
      (Generic.specializeWithKey ZMod.val prepared.environment.source prepared.entries)
    let inlined ← IO.ofExcept
      (Inlining.prepareChecked specialized.program specialized.valid.1
        specialized.inlineNames prepared.entries)
    let exported ← IO.ofExcept (prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
    IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
    if mode == "check" then return
    let compiled ← IO.ofExcept (prepared.compileOptimized {})
    let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
    let (cfg, _) ← IO.ofExcept
      (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
    let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
      (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
    let path := (readOutputArg args).getD "/tmp/aggregate-fixed-ixvm-grouping.json"
    IO.FS.writeFile path (toJson snapshot).compress
    IO.eprintln s!"Wrote grouping snapshot {path}"
    return
  if compressGLBLSFlag then
    if mode == "digest" then
      IO.println MultiStark.CompressGLBLS.digest
      return
    IO.eprintln s!"MultiStark compress-gl-bls12-381 program {MultiStark.CompressGLBLS.digest}"
    if mode == "export" || mode == "export-trace" then
      let trace := mode == "export-trace"
      IO.eprintln (if trace
        then "Compiling CompressGL (BLS12-381) bytecode, circuits and witness population plans..."
        else "Compiling CompressGL (BLS12-381) bytecode...")
      let package ← MultiStark.CompressGLBLS.compilePackage trace groups
      let path := (readOutputArg args).getD "/tmp/ix-compress-gl-bls12-381.ixa"
      Artifact.write path package
      IO.eprintln s!"Wrote {path}"
      return
    let prepared ← IO.ofExcept (Modules.prepare MultiStark.CompressGLBLS.program [MultiStark.CompressGLBLS.entry])
    IO.eprintln "Compiling CompressGL (BLS12-381) bytecode..."
    let exported ← IO.ofExcept prepared.exportExecution
    IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
    if mode == "check" then return
    let compiled ← IO.ofExcept (prepared.compileOptimized {})
    let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
    let (cfg, _) ← IO.ofExcept
      (Trace.depthConfig MultiStark.CompressGLBLS.modulus compiled.circuit.inlined.program physical)
    let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
      (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
    let path := (readOutputArg args).getD "/tmp/compress-gl-bls12-381-grouping.json"
    IO.FS.writeFile path (toJson snapshot).compress
    IO.eprintln s!"Wrote grouping snapshot {path}"
    return
  if starkShrink then
    if mode == "digest" then
      IO.println MultiStark.starkShrinkDigest
      return
    IO.eprintln s!"MultiStark stark-shrink program {MultiStark.starkShrinkDigest}"
    if mode == "export" || mode == "export-trace" then
      let trace := mode == "export-trace"
      IO.eprintln (if trace
        then "Compiling StarkShrink (FRI-grouped CompressWrap) bytecode, circuits and witness population plans..."
        else "Compiling StarkShrink (FRI-grouped CompressWrap) bytecode...")
      let package ← MultiStark.compileStarkShrinkPackage trace
      let path := (readOutputArg args).getD "/tmp/ix-stark-shrink.ixa"
      Artifact.write path package
      IO.eprintln s!"Wrote {path}"
      return
    let prepared ← IO.ofExcept (Modules.prepare MultiStark.compressWrapProgram [MultiStark.compressWrapEntry])
    IO.eprintln "Compiling StarkShrink bytecode..."
    let exported ← IO.ofExcept prepared.exportExecution
    IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
    if mode == "check" then return
    let compiled ← IO.ofExcept (prepared.compileOptimized {})
    let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
    let (cfg, _) ← IO.ofExcept
      (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
    let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
      (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name))
      MultiStark.starkShrinkFunctionGroups
    let path := (readOutputArg args).getD "/tmp/stark-shrink-grouping.json"
    IO.FS.writeFile path (toJson snapshot).compress
    IO.eprintln s!"Wrote grouping snapshot {path}"
    return
  let (source, entry, digest) := if compressWrap then
      (MultiStark.compressWrapProgram, MultiStark.compressWrapEntry, MultiStark.compressWrapDigest)
    else MultiStark.selected aggregate
  if mode == "digest" then
    IO.println digest
    return
  let label := if compressWrap then "compress-wrap" else if aggregate then "aggregate" else "recursion"
  IO.eprintln s!"MultiStark {label} program {digest}"
  if mode == "export" || mode == "export-trace" then
    let trace := mode == "export-trace"
    IO.eprintln (if trace
      then "Compiling recursive verifier bytecode, circuits and witness population plans..."
      else "Compiling recursive verifier bytecode...")
    let package ← if compressWrap then MultiStark.compileCompressWrapPackage groups trace
      else MultiStark.compilePackage aggregate groups trace
    let path := (readOutputArg args).getD (if compressWrap then "/tmp/ix-compress-wrap.ixa" else "/tmp/ix-recursion.ixa")
    Artifact.write path package
    IO.eprintln s!"Wrote {path}"
    return
  let prepared ← IO.ofExcept (Modules.prepare source [entry])
  IO.eprintln "Compiling recursive verifier bytecode..."
  let exported ← IO.ofExcept prepared.exportExecution
  IO.eprintln s!"Exported {exported.bytecode.functions.length} functions."
  if mode == "check" then return
  let compiled ← IO.ofExcept (prepared.compileOptimized {})
  let physical ← IO.ofExcept (Optimized.Physical.prepare compiled.circuit.artifact)
  let (cfg, _) ← IO.ofExcept
    (Trace.depthConfig MultiStark.modulus compiled.circuit.inlined.program physical)
  let snapshot := Optimized.Grouping.Snapshot.capture compiled.circuit.artifact physical cfg
    (exported.bytecode.functions.map (·.name) ++ exported.bytecode.maps.map (·.name)) groups
  let path := (readOutputArg args).getD "/tmp/verifier-grouping.json"
  IO.FS.writeFile path (toJson snapshot).compress
  IO.eprintln s!"Wrote grouping snapshot {path}"
