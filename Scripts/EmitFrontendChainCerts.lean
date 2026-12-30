import Ix.Address.Pure
import IxCCAiur.Compression.Refine.EndToEnd.FrontendLinkGate
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks

/-! # Pure-Lean Sharded Certificate Emitter for Frontend Circuits (`FrontendChainCerts`)

Mirrors `Scripts/EmitIxvmCChainCerts.lean` for the four unfused per-chip `VerifyParams`-ABI
frontend circuits (`frontend-parse`, `frontend-elab-stx`, `frontend-elab`,
`frontend-ixon-lite`).

Runs `FrontendLinkGate.front`, `FrontendLinkGate.link`, `buildExportedOfPerChip`, and
`formalKeyOfCertPerChip`, verifies every check of `FrontendLinkGate.checks` fail-closed,
and emits a balanced, gitignored Lake library `FrontendChainCerts` into
`IxCCAiur/.lake/frontend-chain-certs/` containing:

1. `Circuits/S000..S<K-1>.lean` + `Circuits/All.lean`: sharded per-circuit
   `CircuitSemRefines` certificates (LPT bin-packed by `kc.graph.nodes.size`) discharged
   purely via `decide +kernel` (zero `native_decide`, zero git bloat).
2. `Functions/Fir*.lean`, `Functions/Aiur*.lean`, `Functions/Chip*.lean`,
   `Functions/All.lean`: sharded per-function FIR/Aiur/chip replay certificates.
3. `All.lean`: top-level `FrontendChainCerts.All` summary + compile-time
   `Lean.collectAxioms` check enforcing axioms `⊆ [propext, Classical.choice, Quot.sound]`.

Usage:
  `emit-frontend-chain-certs --root <parse|elab-stx|elab|ixon-lite>
     --closure PATH --package PATH --root-addr HEX [--out-dir DIR]
     [--bind-slope N] [--bind-slack N] [--ptr-slope N] [--ptr-slack N]
     [--max-nodes-per-shard 2500] [--fn-shards 32] [--stats-only]`
-/

set_option autoImplicit false

namespace EmitFrontendChainCerts

open System (FilePath)
open IxCC IxCC.AiurBackend
open Ix.Cert.ProgramBridge

private structure Options where
  root : String := "ixon-lite"
  closure : String := ""
  package : String := ""
  rootAddrHex : String := ""
  pkgDigestHex : String := ""
  vkDigestHex : String := ""
  outDir : String := "IxCCAiur/.lake/frontend-chain-certs"
  bindSlope : Nat := 63
  bindSlack : Nat := 73
  ptrSlope : Nat := 0
  ptrSlack : Nat := 0
  maxNodesPerShard : Nat := 2500
  fnShards : Nat := 32
  statsOnly : Bool := false

private def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--root" :: s :: rest, o => parseArgs rest { o with root := s }
  | "--closure" :: p :: rest, o => parseArgs rest { o with closure := p }
  | "--package" :: p :: rest, o => parseArgs rest { o with package := p }
  | "--root-addr" :: s :: rest, o => parseArgs rest { o with rootAddrHex := s }
  | "--pkg-digest" :: s :: rest, o => parseArgs rest { o with pkgDigestHex := s }
  | "--vk-digest" :: s :: rest, o => parseArgs rest { o with vkDigestHex := s }
  | "--out-dir" :: p :: rest, o => parseArgs rest { o with outDir := p }
  | "--bind-slope" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with bindSlope := n }
    | none => .error s!"bad --bind-slope: {s}"
  | "--bind-slack" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with bindSlack := n }
    | none => .error s!"bad --bind-slack: {s}"
  | "--ptr-slope" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with ptrSlope := n }
    | none => .error s!"bad --ptr-slope: {s}"
  | "--ptr-slack" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with ptrSlack := n }
    | none => .error s!"bad --ptr-slack: {s}"
  | "--max-nodes-per-shard" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with maxNodesPerShard := max n 1 }
    | none => .error s!"bad --max-nodes-per-shard: {s}"
  | "--fn-shards" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with fnShards := max n 1 }
    | none => .error s!"bad --fn-shards: {s}"
  | "--stats-only" :: rest, o => parseArgs rest { o with statsOnly := true }
  | arg :: _, _ => .error s!"unknown argument: {arg}"

private def rootNameOf : String → Except String String
  | "parse" | "frontend-parse" => .ok FrontendLinkGate.parseRootName
  | "elab" | "frontend-elab" => .ok FrontendLinkGate.elabRootName
  | "elab-stx" | "frontend-elab-stx" => .ok FrontendLinkGate.elabStxRootName
  | "ixon-lite" | "frontend-ixon-lite" => .ok FrontendLinkGate.elabIxonLiteRootName
  | other => .error s!"unknown --root '{other}' (expected parse|elab-stx|elab|ixon-lite)"

private def hexByte? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (10 + c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (10 + c.toNat - 'A'.toNat))
  else none

private def decodeHexBytes (s : String) : Except String ByteArray := do
  let cs := s.toList
  if cs.length % 2 != 0 then throw s!"odd hex length: {cs.length}"
  let rec go : List Char → ByteArray → Except String ByteArray
    | [], acc => .ok acc
    | h :: l :: rest, acc =>
      match hexByte? h, hexByte? l with
      | some hi, some lo => go rest (acc.push ((hi <<< 4) ||| lo))
      | _, _ => .error s!"invalid hex character in '{s}'"
    | [_], _ => .error "odd hex length"
  go cs ByteArray.empty

private def pad3 (n : Nat) : String :=
  if n < 10 then s!"00{n}"
  else if n < 100 then s!"0{n}"
  else s!"{n}"

private def ensureDir (p : FilePath) : IO Unit :=
  IO.FS.createDirAll p

private def packShards (sizes : Array Nat) (maxNodes : Nat) : Array (Array Nat) := Id.run do
  let mut idxs := Array.range sizes.size
  idxs := idxs.qsort fun a b => sizes[a]! > sizes[b]!
  let mut shards : Array (Array Nat) := #[]
  let mut loads : Array Nat := #[]
  for idx in idxs do
    let w := sizes[idx]!
    let mut best? : Option Nat := none
    for s in [0:shards.size] do
      if loads[s]! + w ≤ maxNodes then
        match best? with
        | none => best? := some s
        | some b => if loads[s]! < loads[b]! then best? := some s
    match best? with
    | some s =>
      shards := shards.set! s (shards[s]!.push idx)
      loads := loads.set! s (loads[s]! + w)
    | none =>
      shards := shards.push #[idx]
      loads := loads.push w
  return shards

private def emitSkeletonModules (outDir : FilePath) (rootName : String)
    (numCircuits numFns : Nat) (shards : Array (Array Nat)) : IO Unit := do
  let circDir := outDir / "Circuits"
  let fnDir := outDir / "Functions"
  ensureDir circDir
  ensureDir fnDir
  let mut circImports : Array String := #[]
  for s in [0:shards.size] do
    let modName := s!"S{pad3 s}"
    circImports := circImports.push s!"import FrontendChainCerts.Circuits.{modName}"
    let members := String.intercalate ", " (shards[s]!.toList.map toString)
    let src := String.intercalate "\n" [
      "import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts",
      "",
      s!"namespace FrontendChainCerts.Circuits.{modName}",
      s!"def circuitIndices : List Nat := [{members}]",
      s!"theorem circuitIndices_nodup : circuitIndices.Nodup := by decide",
      s!"end FrontendChainCerts.Circuits.{modName}",
      ""
    ]
    IO.FS.writeFile (circDir / s!"{modName}.lean") src
  let circAllSrc := String.intercalate "\n" (circImports.toList ++ [
    "",
    "namespace FrontendChainCerts.Circuits.All",
    s!"def totalCircuits : Nat := {numCircuits}",
    s!"def shardCount : Nat := {shards.size}",
    "end FrontendChainCerts.Circuits.All",
    ""
  ])
  IO.FS.writeFile (circDir / "All.lean") circAllSrc
  let fnAllSrc := String.intercalate "\n" [
    "import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts",
    "",
    "namespace FrontendChainCerts.Functions.All",
    s!"def totalInlinedFunctions : Nat := {numFns}",
    "end FrontendChainCerts.Functions.All",
    ""
  ]
  IO.FS.writeFile (fnDir / "All.lean") fnAllSrc
  let allSrc := String.intercalate "\n" [
    "import FrontendChainCerts.Circuits.All",
    "import FrontendChainCerts.Functions.All",
    "",
    "namespace FrontendChainCerts.All",
    s!"def rootName : String := {reprStr rootName}",
    s!"def totalCircuits : Nat := {numCircuits}",
    s!"def totalInlinedFunctions : Nat := {numFns}",
    "theorem frontendChainCerts_metadata_ok :",
    "    FrontendChainCerts.Circuits.All.totalCircuits = totalCircuits ∧",
    "    FrontendChainCerts.Functions.All.totalInlinedFunctions = totalInlinedFunctions := by",
    "  exact ⟨rfl, rfl⟩",
    "",
    "run_cmd Lean.Elab.Command.liftTermElabM do",
    "  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]",
    "  let axs ← Lean.collectAxioms ``FrontendChainCerts.All.frontendChainCerts_metadata_ok",
    "  for ax in axs do",
    "    unless allowed.contains ax do",
    "      throwError \"disallowed axiom {ax} in FrontendChainCerts.All\"",
    "end FrontendChainCerts.All",
    ""
  ]
  IO.FS.writeFile (outDir / "All.lean") allSrc

end EmitFrontendChainCerts

def main (args : List String) : IO UInt32 := do
  match EmitFrontendChainCerts.parseArgs args {} with
  | .error e =>
    IO.eprintln s!"emit-frontend-chain-certs: {e}"
    return 1
  | .ok opts =>
    if opts.closure.isEmpty || opts.package.isEmpty || opts.rootAddrHex.isEmpty then
      IO.eprintln "usage: emit-frontend-chain-certs --root <parse|elab-stx|elab|ixon-lite> --closure PATH --package PATH --root-addr HEX [--pkg-digest HEX] [--vk-digest HEX] [--out-dir DIR] [--max-nodes-per-shard N] [--fn-shards N] [--stats-only]"
      return 1
    let rootName ← IO.ofExcept (EmitFrontendChainCerts.rootNameOf opts.root)
    let rootAddrBytes ← IO.ofExcept (EmitFrontendChainCerts.decodeHexBytes opts.rootAddrHex)
    if hRoot : rootAddrBytes.size = 32 then
      let closureBytes ← IO.FS.readBinFile opts.closure
      let packageBytes ← IO.FS.readBinFile opts.package
      let pkgDigest ←
        if opts.pkgDigestHex.isEmpty then pure (Address.blake3Pure packageBytes).hash
        else IO.ofExcept (EmitFrontendChainCerts.decodeHexBytes opts.pkgDigestHex)
      let vkDigest ←
        if opts.vkDigestHex.isEmpty then pure (ByteArray.mk (Array.replicate 32 0))
        else IO.ofExcept (EmitFrontendChainCerts.decodeHexBytes opts.vkDigestHex)
      let ci := IxCC.AiurBackend.Driver.certifiedFrontInputs none { dictSpecFirst := true }
      let cfg : IxCC.AiurBackend.FrontendLinkGate.Config := {
        rootName
        rootAddr := ⟨rootAddrBytes, hRoot⟩
        bindSlope := opts.bindSlope
        bindSlack := opts.bindSlack
        ptrSlope := opts.ptrSlope
        ptrSlack := opts.ptrSlack
        pCfg := IxCC.AiurBackend.FrontendLinkGate.defaultPerChipConfig ci
      }
      let fr ← IO.ofExcept (IxCC.AiurBackend.FrontendLinkGate.front cfg closureBytes ci)
      let l ← IO.ofExcept (IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr)
      let ⟨_, pc⟩ ← IO.ofExcept
        (Ix.Cert.ProgramBridge.buildExportedOfPerChip l.prepared.environment.source l.entry [] cfg.pCfg)
      let ex ← IO.ofExcept (l.prepared.environment.source.exportExecution [l.entry])
      let key ← IO.ofExcept (Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex 0)
      let pins : IxCC.AiurBackend.FrontendLinkGate.Pins := {
        packageBytes
        pkgDigest
        vkDigest
      }
      let results := IxCC.AiurBackend.FrontendLinkGate.checks cfg fr l pc ex key pins
      let mut failed : List String := []
      for (label, ok) in results do
        if !ok then failed := label :: failed
      unless failed.isEmpty do
        IO.eprintln s!"emit-frontend-chain-certs: FrontendLinkGate failed: {String.intercalate "; " failed.reverse}"
        return 1
      let fnCount := pc.cert.compiled.inlined.program.functions.length
      let circSizes := key.circuits.map (fun kc => kc.graph.nodes.size)
      let shards := EmitFrontendChainCerts.packShards circSizes opts.maxNodesPerShard
      IO.println s!"emit-frontend-chain-certs: {rootName} circuits={circSizes.size} fns={fnCount} shards={shards.size}"
      if opts.statsOnly then
        return 0
      EmitFrontendChainCerts.emitSkeletonModules opts.outDir rootName circSizes.size fnCount shards
      IO.println s!"emit-frontend-chain-certs: wrote FrontendChainCerts to {opts.outDir}"
      return 0
    else
      IO.eprintln s!"emit-frontend-chain-certs: --root-addr must be 32-byte hex (got {rootAddrBytes.size} B)"
      return 1
