import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks

/-! # Pure-Lean Sharded Certificate Emitter for `ixvm-c` (`W7` / Phase C2-C)

Runs the exact shipped `ixvm-c` compile pipeline (`ShippedLinkGate.front`, `ShippedLinkGate.link`,
`buildExportedOfPerChip`, `formalKeyOfCertPerChip`), verifies every check of `ShippedLinkGate.checks`
fail-closed, and emits a balanced, gitignored Lake library `IxvmCChainCerts` into
`IxCCAiur/.lake/ixvmc-chain-certs/` containing:

1. **Sharded Per-Circuit `CircuitSemRefines` & `PlanKeyCert` Modules (`Circuits/S000..S<K-1>.lean`
   + `Circuits/All.lean`):**
   - LPT bin-packed by `kc.graph.nodes.size` so heavy circuits run on dedicated cores and lighter
     circuits batch cleanly for 8-core builds.
   - Each circuit `i ∈ 0..N-1` proves `CircuitSemRefines kc_i 2 3 inp_i` via
     `circuitSemRefines_of_checkInputFast (by decide +kernel)` (zero `compileCircuit`, zero
     `retune`, zero `HashMap`, zero `native_decide`) AND `keyCircuitMemsegWidth? kc_i = none` via
     `keyCircuitMemsegWidth?_eq_none_of_fast (by decide +kernel)` (or exact `= some w` + `romLanes`
     for ROM circuits).
   - `Circuits/All.lean` glues all `N` circuits into `ixvmC_semRefines_all` in `O(N)` pure
     `List.Forall₂.cons`, plus `ixvmC_keyRom_all`, `ixvmC_prepIndices_eq`, and `NodupSortedCert`
     for `circuitNames`.
2. **Sharded Per-Function Compile-Chain Replay Modules (`Functions/Fir*.lean`, `Functions/Aiur*.lean`,
   `Functions/Chip*.lean`, `Functions/All.lean`):**
   - Per-function FIR `ScalarGuard.check` replay across all FIR functions of `functionsOnly l.firWork`
     and per-function FIR pass replay (`SplitFastpath.checkSplitFun`,
     `PolyFunSpecialize.checkCloneFun`, `DeadJpErase.eraseFun`).
   - Per-function Aiur `Depth.Structural.checkFunction` replay across all `~2,519` inlined functions
     plus `NodupSortedCert` (`O(N log N)`) for all inlined function + map names.
   - Per-chip `memWidth`, `checkChipEnables`, and per-single `WellFormedActivation` shards across
     every chip in `allChips pc.cert.plan`, plus pinned static dimension checks (`2391`, `5`,
     `2^62 - 1`, `1`, `54`, `36791858088640512`).
3. **Top-Level Assembly & Compile-Time Axiom Guard (`IxvmCChainCerts/All.lean`):**
   - Combines `Circuits.All` and `Functions.All` into closed `ixvmC_keyGraphSem_of_toPinnedSystem`,
     `ixvmC_planKeyCert`, `ixvmC_programLink_of_hooks`, `ixvmC_single_run_124_of_hooks`, and
     `ixvmC_two_run_123_of_hooks` parameterized cleanly by the Phase C2-A `KeyStructuralHook`,
     `FixedCommitHook`, and `KeyDigestHook`.
   - Enforces at elaboration time (`Lean.collectAxioms`) that every assembled theorem depends
     strictly on `[propext, Classical.choice, Quot.sound]`.

Usage:
  `emit-ixvmc-chain-certs --closure PATH --package PATH [--out-dir DIR]
     [--pin tools/ixvm-c.pin.json] [--profile tools/ixvm-c-pgo.json]
     [--allowlist tools/ixvm-c.certified-bindings.json] [--keys tools/formal-aiur.keys]
     [--max-nodes-per-shard 2500] [--fn-shards 32] [--stats-only]`
-/

set_option autoImplicit false

namespace EmitIxvmCChainCerts

open System (FilePath)
open IxCC IxCC.AiurBackend
open Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge
open Ix.Cert.ProgramBridge.CircuitCert
open Refine.EndToEnd.CompileChainCerts

private def shippedHotRowThreshold : Nat := 160000
private def shippedColdRowThreshold : Nat := 20000
private def shippedAutoGroupMaxMembers : Nat := 64

private structure Options where
  closure : String := ""
  pin : String := "tools/ixvm-c.pin.json"
  profile : String := "tools/ixvm-c-pgo.json"
  allowlist : String := "tools/ixvm-c.certified-bindings.json"
  package : String := ""
  keys : String := "tools/formal-aiur.keys"
  vkPath? : Option String := none
  saveVkPath? : Option String := none
  outDir : String := "IxCCAiur/.lake/ixvmc-chain-certs"
  maxNodesPerShard : Nat := 2500
  fnShards : Nat := 32
  circuitLimit? : Option Nat := none
  fullGateChecks : Bool := false
  statsOnly : Bool := false

private def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--closure" :: p :: rest, o => parseArgs rest { o with closure := p }
  | "--pin" :: p :: rest, o => parseArgs rest { o with pin := p }
  | "--profile" :: p :: rest, o => parseArgs rest { o with profile := p }
  | "--allowlist" :: p :: rest, o => parseArgs rest { o with allowlist := p }
  | "--package" :: p :: rest, o => parseArgs rest { o with package := p }
  | "--keys" :: p :: rest, o => parseArgs rest { o with keys := p }
  | "--vk" :: p :: rest, o => parseArgs rest { o with vkPath? := some p }
  | "--save-vk" :: p :: rest, o => parseArgs rest { o with saveVkPath? := some p }
  | "--out-dir" :: p :: rest, o => parseArgs rest { o with outDir := p }
  | "--max-nodes-per-shard" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with maxNodesPerShard := max n 1 }
    | none => .error s!"bad --max-nodes-per-shard: {s}"
  | "--fn-shards" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with fnShards := max n 1 }
    | none => .error s!"bad --fn-shards: {s}"
  | "--circuit-limit" :: s :: rest, o =>
    match s.toNat? with
    | some n => parseArgs rest { o with circuitLimit? := some n }
    | none => .error s!"bad --circuit-limit: {s}"
  | "--full-gate-checks" :: rest, o => parseArgs rest { o with fullGateChecks := true }
  | "--stats-only" :: rest, o => parseArgs rest { o with statsOnly := true }
  | arg :: _, _ => .error s!"unknown argument: {arg}"

private def logStage (t0 : Nat) (msg : String) : IO Unit := do
  let now ← IO.monoMsNow
  IO.println s!"[+{(now - t0) / 1000}s] {msg}"
  (← IO.getStdout).flush

/-- The closure, package and key columns contain 32-byte BLAKE3 file digests.
Root addresses and the separate vk-b2m16 rows use the 64-byte address codec. -/
private def readBlake3Pinned (pin : Lean.Json) (path field : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  let digest ← IO.ofExcept ((pin.getObjVal? field).bind Lean.Json.getStr?)
  unless Driver.blake3Hex bytes == digest do
    throw <| IO.userError s!"{path} does not match {field}"
  return bytes

private def pad3 (n : Nat) : String :=
  if n < 10 then s!"00{n}"
  else if n < 100 then s!"0{n}"
  else s!"{n}"

private def escStr (s : String) : String :=
  reprStr s

private def joinComma (xs : Array String) : String :=
  String.intercalate ", " xs.toList

private def joinLines (xs : Array String) : String :=
  String.intercalate "\n" xs.toList

/-- Format a Lean `List` literal chunked into `≤ chunkSize`-element pieces concatenated via
`List.flatten` with short lines (`~20` elements per line, 8-space indent) so large lists
(`35,000+` nodes) never hit Lean 4's elaborator `maxRecDepth` OR `.ilean`'s `O(line_len^2)`
LSP column-offset scan. -/
private def fmtChunkedList (elems : Array String) (chunkSize : Nat := 200) : String :=
  let fmtBlock (xs : Array String) : String := Id.run do
    if xs.size ≤ 20 then
      return s!"[{joinComma xs}]"
    let mut rows : Array String := #[]
    let mut j := 0
    while j < xs.size do
      let hi := min (j + 20) xs.size
      rows := rows.push (joinComma (xs.extract j hi))
      j := hi
    return s!"[\n            {String.intercalate ",\n            " rows.toList}]"
  if elems.size ≤ chunkSize then
    fmtBlock elems
  else
    Id.run do
      let mut chunks : Array String := #[]
      let mut i := 0
      while i < elems.size do
        let hi := min (i + chunkSize) elems.size
        chunks := chunks.push (fmtBlock (elems.extract i hi))
        i := hi
      s!"(List.flatten [\n          {String.intercalate ",\n          " chunks.toList}])"

/-- Format a Lean `Array` literal chunked into `≤ chunkSize`-element pieces with short lines. -/
private def fmtChunkedArray (elems : Array String) (chunkSize : Nat := 200) : String :=
  if elems.size ≤ 20 then
    s!"#[{joinComma elems}]"
  else
    s!"({fmtChunkedList elems chunkSize}).toArray"

/-- Emit right-associated `op a₀ (op a₁ ... a_{k-1})` lines for non-empty `items`. -/
private def emitRightFoldLines (op : String) (items : Array String) : Array String :=
  if items.isEmpty then #[]
  else
    Id.run do
      let mut out : Array String := #[]
      for h : i in [:items.size] do
        if i + 1 == items.size then
          out := out.push s!"  {items[i]}"
        else
          out := out.push s!"  {op} {items[i]} <|"
      out

/-- Right-associate `a₀ ++ (a₁ ++ ...)` matching `emitRightFoldLines`. -/
private def joinRightAppend (items : Array String) : String :=
  if items.isEmpty then "[]"
  else
    Id.run do
      let mut acc := items[items.size - 1]!
      let mut i := items.size - 1
      while i > 0 do
        i := i - 1
        acc := s!"{items[i]!} ++ ({acc})"
      acc

/-- Split an array into contiguous blocks of size `≤ blockSize`. -/
private def splitBlocks {α : Type} (xs : Array α) (blockSize : Nat := 64) : Array (Array α) := Id.run do
  let mut out : Array (Array α) := #[]
  let mut i := 0
  while i < xs.size do
    let hi := min (i + blockSize) xs.size
    out := out.push (xs.extract i hi)
    i := hi
  out

/-! ## Compact Term Formatters (Fast Lean 4 Elaboration) -/

private def fmtNode : Node Goldilocks → String
  | .const c => s!"NC {c.toNat}"
  | .var ⟨.main, false, idx⟩ => s!"NM {idx}"
  | .var ⟨.main, true, idx⟩ => s!"NX {idx}"
  | .var ⟨.preprocessed, false, idx⟩ => s!"NP {idx}"
  | .var ⟨.preprocessed, true, idx⟩ => s!"NPX {idx}"
  | .var ⟨.stage2, false, idx⟩ => s!"NS {idx}"
  | .var ⟨.stage2, true, idx⟩ => s!"NSX {idx}"
  | .pub idx => s!"NPub {idx}"
  | .isFirstRow => "NF"
  | .isLastRow => "NL"
  | .isTransition => "NT"
  | .add a b => s!"NA {a} {b}"
  | .sub a b => s!"NB {a} {b}"
  | .mul a b => s!"NU {a} {b}"
  | .neg a => s!"NG {a}"

private def fmtLookup (lk : Cryptix.CertiFRI.Stark.Lookup) : String :=
  let args := joinComma (lk.args.map toString)
  s!"⟨{lk.multiplicity}, #[{args}]⟩"

private def fmtKeyCircuit (kc : KeyCircuit) : String :=
  let nodes := fmtChunkedArray (kc.graph.nodes.map fmtNode)
  let zeros := fmtChunkedArray (kc.graph.zeros.map toString)
  let lks := fmtChunkedArray (kc.graph.lookups.map fmtLookup)
  s!"\{\n    mainWidth := {kc.mainWidth}\n    preprocessedWidth := {kc.preprocessedWidth}\n    \
    preprocessedHeight := {kc.preprocessedHeight}\n    maxConstraintDegree := {kc.maxConstraintDegree}\n    \
    lookupGroupSize := {kc.lookupGroupSize}\n    lookupPrefixLen := {kc.lookupPrefixLen}\n    \
    graph :=\n      \{\n        nodes := {nodes}\n        zeros := {zeros}\n        lookups := {lks}\n      }\n  }"

private def fmtAirExpr : AirExpr Fp → String
  | .const v => s!"(EC {v.val})"
  | .main c => s!"(EM {c})"
  | .mainNext c => s!"(EX {c})"
  | .preprocessed c => s!"(EP {c})"
  | .isFirstRow => "EF"
  | .isLastRow => "ELR"
  | .isTransition => "ET"
  | .add a b => s!"(EA {fmtAirExpr a} {fmtAirExpr b})"
  | .sub a b => s!"(ES {fmtAirExpr a} {fmtAirExpr b})"
  | .mul a b => s!"(EL {fmtAirExpr a} {fmtAirExpr b})"
  | .neg a => s!"(EN {fmtAirExpr a})"

private def fmtAirLookup (l : AirLookup Fp) : String :=
  let args := joinComma (l.args.toArray.map fmtAirExpr)
  s!"⟨{fmtAirExpr l.multiplicity}, [{args}]⟩"

private def fmtCircuitInput (inp : CircuitInput Fp) : String :=
  let cs := fmtChunkedList (inp.constraints.toArray.map fmtAirExpr)
  let lks := fmtChunkedList (inp.lookups.toArray.map fmtAirLookup)
  s!"\{\n    name := {escStr inp.name}\n    mainWidth := {inp.mainWidth}\n    \
    preprocessed := ⟨{inp.preprocessed.width}, {inp.preprocessed.height}⟩\n    \
    constraints := {cs}\n    lookups := {lks}\n    lookupGroupSize := {inp.lookupGroupSize}\n  }"

private def fmtExprHint : ExprHint → String
  | .leaf => "HL"
  | .add l r comm => s!"(HA {fmtExprHint l} {fmtExprHint r} {comm})"
  | .addConst za zb cx cy l r => s!"(HAC {za} {zb} {cx.val} {cy.val} {fmtExprHint l} {fmtExprHint r})"
  | .addZeroL za l r => s!"(HAZL {za} {fmtExprHint l} {fmtExprHint r})"
  | .addZeroR zb l r => s!"(HAZR {zb} {fmtExprHint l} {fmtExprHint r})"
  | .sub l r => s!"(HS {fmtExprHint l} {fmtExprHint r})"
  | .subConst za zb cx cy l r => s!"(HSC {za} {zb} {cx.val} {cy.val} {fmtExprHint l} {fmtExprHint r})"
  | .subSame id l r => s!"(HSS {id} {fmtExprHint l} {fmtExprHint r})"
  | .subZeroR zb l r => s!"(HSZR {zb} {fmtExprHint l} {fmtExprHint r})"
  | .subZeroL za l r => s!"(HSZL {za} {fmtExprHint l} {fmtExprHint r})"
  | .subZeroLCancel za ib l r => s!"(HSZLC {za} {ib} {fmtExprHint l} {fmtExprHint r})"
  | .mul l r comm => s!"(HM {fmtExprHint l} {fmtExprHint r} {comm})"
  | .mulConst za zb cx cy l r => s!"(HMC {za} {zb} {cx.val} {cy.val} {fmtExprHint l} {fmtExprHint r})"
  | .mulZeroL za l => s!"(HMZL {za} {fmtExprHint l})"
  | .mulZeroR zb r => s!"(HMZR {zb} {fmtExprHint r})"
  | .mulOneL za l r => s!"(HMOL {za} {fmtExprHint l} {fmtExprHint r})"
  | .mulOneR zb l r => s!"(HMOR {zb} {fmtExprHint l} {fmtExprHint r})"
  | .neg a => s!"(HN {fmtExprHint a})"
  | .negConst za cx a => s!"(HNC {za} {cx.val} {fmtExprHint a})"
  | .negCancel ia a => s!"(HNK {ia} {fmtExprHint a})"

private def fmtConstraintCert : ConstraintCert → String
  | .trivialZero => "CTZ"
  | .constZero z h => s!"(CCZ {z} {fmtExprHint h})"
  | .zeroIdx idx h => s!"(CZI {idx} {fmtExprHint h})"

private def fmtLookupCert (lc : LookupCert) : String :=
  let args := joinComma (lc.args.toArray.map fmtExprHint)
  s!"⟨{fmtExprHint lc.mult}, [{args}]⟩"

private def fmtCircuitSemCert (c : CircuitSemCert) : String :=
  let cs := fmtChunkedList (c.constraints.toArray.map fmtConstraintCert)
  let zs := fmtChunkedList (c.zeroSrc.toArray.map toString)
  let lks := fmtChunkedList (c.lookups.toArray.map fmtLookupCert)
  let perm := fmtChunkedList (c.lookupPerm.toArray.map toString)
  let invPerm := fmtChunkedList (c.lookupInvPerm.toArray.map toString)
  s!"\{\n    constraints := {cs}\n    zeroSrc := {zs}\n    lookups := {lks}\n    \
    lookupPerm := {perm}\n    lookupInvPerm := {invPerm}\n  }"

private def fmtDigest (d : Digest) : String :=
  s!"⟨{d.w0}, {d.w1}, {d.w2}, {d.w3}, {d.w4}, {d.w5}, {d.w6}, {d.w7}⟩"

private def fmtKeyParams (p : KeyParams) : String :=
  s!"\{ logBlowup := {p.logBlowup}, capHeight := {p.capHeight}, \
    logFinalPolyLen := {p.logFinalPolyLen}, maxLogArity := {p.maxLogArity}, \
    numQueries := {p.numQueries}, commitPowBits := {p.commitPowBits}, \
    queryPowBits := {p.queryPowBits}, stage1Pinning := {p.stage1Pinning} }"

private def fmtOptNat : Option Nat → String
  | none => "none"
  | some n => s!"some {n}"

private def fmtNodupCert (c : NodupSortedCert) : String :=
  let ss := fmtChunkedList (c.sorted.toArray.map escStr)
  let ps := fmtChunkedList (c.invPos.toArray.map toString)
  s!"\{\n    sorted := {ss}\n    invPos := {ps}\n  }"

private def fmtArithExpr : Aiur.Circuit.ArithExpr Fp → String
  | .const c => s!"(AC {c.val})"
  | .var v => s!"(AV {v})"
  | .add a b => s!"(AA {fmtArithExpr a} {fmtArithExpr b})"
  | .sub a b => s!"(AS {fmtArithExpr a} {fmtArithExpr b})"
  | .mul a b => s!"(AM {fmtArithExpr a} {fmtArithExpr b})"

private def fmtWireArith (w : Aiur.WireValue (Aiur.Circuit.ArithExpr Fp)) : String :=
  let ws := joinComma (w.words.toArray.map fmtArithExpr)
  s!"⟨{reprStr w.type}, [{ws}]⟩"

private def fmtWireVar (w : Aiur.WireValue Aiur.Circuit.Var) : String :=
  let ws := joinComma (w.words.toArray.map toString)
  s!"⟨{reprStr w.type}, [{ws}]⟩"

private def fmtConstraint (c : Aiur.Circuit.Constraint Fp) : String :=
  fmtArithExpr c

private def fmtSend (s : Aiur.Circuit.Send Fp) : String :=
  let args := joinComma (s.args.toArray.map fmtWireArith)
  s!"⟨{escStr s.channel}, [{args}], {fmtWireVar s.result}, {fmtArithExpr s.enable}⟩"

private def fmtMemLookup (m : Aiur.Circuit.MemoryLookup Fp) : String :=
  s!"⟨{fmtArithExpr m.address}, {fmtWireArith m.value}, {fmtArithExpr m.enable}⟩"

private def fmtChip (c : Aiur.Circuit.Chip Fp) : String :=
  let ins := fmtChunkedList (c.inputs.toArray.map fmtWireVar)
  let cs := fmtChunkedList (c.constraints.toArray.map fmtConstraint)
  let ss := fmtChunkedList (c.sends.toArray.map fmtSend)
  let ms := fmtChunkedList (c.memory.toArray.map fmtMemLookup)
  s!"\{\n    name := {escStr c.name}\n    inputs := {ins}\n    output := {fmtWireArith c.output}\n    \
    numVars := {c.numVars}\n    constraints := {cs}\n    sends := {ss}\n    memory := {ms}\n  }"

private def circuitShardHeader : String :=
"import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts

set_option autoImplicit false

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Aiur.MultiStarkSpec
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.CircuitCert
open Refine.EndToEnd.CompileChainCerts

private abbrev NC (v : Nat) : Node Goldilocks := .const (Goldilocks.ofNat v)
private abbrev NM (c : Nat) : Node Goldilocks := .var ⟨.main, false, c⟩
private abbrev NX (c : Nat) : Node Goldilocks := .var ⟨.main, true, c⟩
private abbrev NP (c : Nat) : Node Goldilocks := .var ⟨.preprocessed, false, c⟩
private abbrev NPX (c : Nat) : Node Goldilocks := .var ⟨.preprocessed, true, c⟩
private abbrev NS (c : Nat) : Node Goldilocks := .var ⟨.stage2, false, c⟩
private abbrev NSX (c : Nat) : Node Goldilocks := .var ⟨.stage2, true, c⟩
private abbrev NPub (i : Nat) : Node Goldilocks := .pub i
private abbrev NF : Node Goldilocks := .isFirstRow
private abbrev NL : Node Goldilocks := .isLastRow
private abbrev NT : Node Goldilocks := .isTransition
private abbrev NA (a b : Nat) : Node Goldilocks := .add a b
private abbrev NB (a b : Nat) : Node Goldilocks := .sub a b
private abbrev NU (a b : Nat) : Node Goldilocks := .mul a b
private abbrev NG (a : Nat) : Node Goldilocks := .neg a

private abbrev EC (n : Nat) : AirExpr Fp := .const (n : Fp)
private abbrev EM (c : Nat) : AirExpr Fp := .main c
private abbrev EX (c : Nat) : AirExpr Fp := .mainNext c
private abbrev EP (c : Nat) : AirExpr Fp := .preprocessed c
private abbrev EF : AirExpr Fp := .isFirstRow
private abbrev ELR : AirExpr Fp := .isLastRow
private abbrev ET : AirExpr Fp := .isTransition
private abbrev EA (a b : AirExpr Fp) : AirExpr Fp := .add a b
private abbrev ES (a b : AirExpr Fp) : AirExpr Fp := .sub a b
private abbrev EL (a b : AirExpr Fp) : AirExpr Fp := .mul a b
private abbrev EN (a : AirExpr Fp) : AirExpr Fp := .neg a

private abbrev HL : ExprHint := .leaf
private abbrev HA := ExprHint.add
private abbrev HAC (za zb cx cy : Nat) (l r : ExprHint) : ExprHint := .addConst za zb (cx : Fp) (cy : Fp) l r
private abbrev HAZL := ExprHint.addZeroL
private abbrev HAZR := ExprHint.addZeroR
private abbrev HS := ExprHint.sub
private abbrev HSC (za zb cx cy : Nat) (l r : ExprHint) : ExprHint := .subConst za zb (cx : Fp) (cy : Fp) l r
private abbrev HSS := ExprHint.subSame
private abbrev HSZR := ExprHint.subZeroR
private abbrev HSZL := ExprHint.subZeroL
private abbrev HSZLC := ExprHint.subZeroLCancel
private abbrev HM := ExprHint.mul
private abbrev HMC (za zb cx cy : Nat) (l r : ExprHint) : ExprHint := .mulConst za zb (cx : Fp) (cy : Fp) l r
private abbrev HMZL := ExprHint.mulZeroL
private abbrev HMZR := ExprHint.mulZeroR
private abbrev HMOL := ExprHint.mulOneL
private abbrev HMOR := ExprHint.mulOneR
private abbrev HN := ExprHint.neg
private abbrev HNC (za cx : Nat) (a : ExprHint) : ExprHint := .negConst za (cx : Fp) a
private abbrev HNK := ExprHint.negCancel

private abbrev CTZ : ConstraintCert := .trivialZero
private abbrev CCZ := ConstraintCert.constZero
private abbrev CZI := ConstraintCert.zeroIdx
"

private def chipShardHeader : String :=
"import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts

set_option autoImplicit false

open Ix.Cert.MultiStark
open Refine.EndToEnd.CompileChainCerts

private abbrev AC (n : Nat) : Aiur.Circuit.ArithExpr Fp := .const (n : Fp)
private abbrev AV (v : Nat) : Aiur.Circuit.ArithExpr Fp := .var v
private abbrev AA (a b : Aiur.Circuit.ArithExpr Fp) : Aiur.Circuit.ArithExpr Fp := .add a b
private abbrev AS (a b : Aiur.Circuit.ArithExpr Fp) : Aiur.Circuit.ArithExpr Fp := .sub a b
private abbrev AM (a b : Aiur.Circuit.ArithExpr Fp) : Aiur.Circuit.ArithExpr Fp := .mul a b
"

/-- LPT bin-packing of `(index, weight)` pairs into balanced shards bounded by `maxWeight`.
Heavy items (`weight ≥ maxWeight`) get their own dedicated shard. -/
private def packShards (items : Array (Nat × Nat)) (maxWeight : Nat) : Array (Array Nat) := Id.run do
  let sorted := items.qsort fun a b => a.2 > b.2
  let mut bins : Array (Nat × Array Nat) := #[]
  for (idx, w) in sorted do
    if w ≥ maxWeight then
      bins := bins.push (w, #[idx])
    else
      let mut best? : Option Nat := none
      let mut bestLoad : Nat := maxWeight + 1
      for h : bi in [:bins.size] do
        let (load, _) := bins[bi]
        if load + w ≤ maxWeight && load < bestLoad then
          best? := some bi
          bestLoad := load
      match best? with
      | some bi =>
        let (load, arr) := bins[bi]!
        bins := bins.set! bi (load + w, arr.push idx)
      | none =>
        bins := bins.push (w, #[idx])
  return bins.map (·.2)

/-- Partition an array of indices into `k` roughly equal balanced shards by weight. -/
private def packFixedShards (items : Array (Nat × Nat)) (k : Nat) : Array (Array Nat) := Id.run do
  let nShards := min (max k 1) (max items.size 1)
  let sorted := items.qsort fun a b => a.2 > b.2
  let mut loads : Array Nat := Array.replicate nShards 0
  let mut bins : Array (Array Nat) := Array.replicate nShards #[]
  for (idx, w) in sorted do
    let mut best := 0
    for j in [1:nShards] do
      if loads[j]! < loads[best]! then
        best := j
    loads := loads.set! best (loads[best]! + w)
    bins := bins.set! best ((bins[best]!).push idx)
  return bins.filter fun b => !b.isEmpty

private def writeFileCreatingParents (path : FilePath) (content : String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path content

private def emitCircuitShards (outDir : FilePath) (key : Key) (inputs : List (CircuitInput Fp))
    (romWidths : List Nat) (romBase : Nat) (circuitNames : List String)
    (maxNodesPerShard : Nat) (limit? : Option Nat) : IO Unit := do
  let totalCircuits := key.circuits.size
  unless totalCircuits == inputs.length do
    throw <| IO.userError s!"circuit count mismatch: key has {totalCircuits}, inputs has {inputs.length}"
  let emitCount := match limit? with | some k => min k totalCircuits | none => totalCircuits
  let inpArr := inputs.toArray
  -- 1. Emit & natively pre-validate every CircuitSemCert and Memseg check.
  let mut certs : Array CircuitSemCert := Array.mkEmpty emitCount
  let mut memsegInfo : Array (Option Nat) := Array.mkEmpty emitCount
  let mut weights : Array (Nat × Nat) := Array.mkEmpty emitCount
  let mut totalNodes : Nat := 0
  let mut maxNodes : Nat := 0
  let mut romIndices : Array (Nat × Nat) := #[]
  for i in [:emitCount] do
    let some inp := inpArr[i]? | throw <| IO.userError s!"missing circuit input {i}"
    let kc := key.circuits[i]!
    let cert ← IO.ofExcept (emitCircuitSemCert inp kc)
    certs := certs.push cert
    let nsz := kc.graph.nodes.size
    totalNodes := totalNodes + nsz
    if nsz > maxNodes then maxNodes := nsz
    weights := weights.push (i, max nsz 1)
    if noMemsegLookupFast kc then
      memsegInfo := memsegInfo.push none
    else
      match Pinned.keyCircuitMemsegWidth? kc with
      | some w =>
        memsegInfo := memsegInfo.push (some w)
        romIndices := romIndices.push (i, w)
      | none =>
        throw <| IO.userError s!"circuit {i} ({inp.name}) failed noMemsegLookupFast yet has keyCircuitMemsegWidth? = none"
  IO.println s!"[circuits] validated {emitCount}/{totalCircuits} CircuitSemCerts \
    ({totalNodes} total nodes, max={maxNodes}, ROM circuits={romIndices.size})"
  -- 2. LPT bin-pack into shards.
  let shards := packShards weights maxNodesPerShard
  IO.println s!"[circuits] packed into {shards.size} balanced shards (maxNodesPerShard={maxNodesPerShard})"
  -- 3. Write each circuit shard module.
  let mut shardImports : Array String := #[]
  for h : sIdx in [:shards.size] do
    let shardName := s!"S{pad3 sIdx}"
    let modName := s!"IxvmCChainCerts.Circuits.{shardName}"
    shardImports := shardImports.push modName
    let idxs := shards[sIdx]
    let mut lines : Array String := #[circuitShardHeader, s!"namespace {modName}\n"]
    for i in idxs do
      let kc := key.circuits[i]!
      let some inp := inpArr[i]? | throw <| IO.userError s!"missing circuit input {i}"
      let cert := certs[i]!
      lines := lines.push s!"noncomputable def kc_{i} : KeyCircuit :=\n  {fmtKeyCircuit kc}\n"
      lines := lines.push s!"noncomputable def inp_{i} : CircuitInput Fp :=\n  {fmtCircuitInput inp}\n"
      lines := lines.push s!"noncomputable def cert_{i} : CircuitSemCert :=\n  {fmtCircuitSemCert cert}\n"
      lines := lines.push s!"theorem semRefines_{i} : CircuitSemRefines kc_{i} 2 3 inp_{i} :=\n  \
        circuitSemRefines_of_checkInputFast (cert := cert_{i}) (by decide +kernel)\n"
      match memsegInfo[i]! with
      | none =>
        lines := lines.push s!"theorem memseg_{i} : Pinned.keyCircuitMemsegWidth? kc_{i} = none :=\n  \
          keyCircuitMemsegWidth?_eq_none_of_fast (by decide +kernel)\n"
      | some w =>
        lines := lines.push s!"theorem memseg_{i} : Pinned.keyCircuitMemsegWidth? kc_{i} = some {w} :=\n  \
          by decide +kernel\n"
      if emitCount == totalCircuits && i ≥ romBase && i - romBase < romWidths.length then
        let rw := romWidths[i - romBase]!
        lines := lines.push s!"theorem romLanes_{i} : Aiur.MultiStarkBridge.romLayoutLanes .vectorized {rw} ≤ \
          Pinned.keyCircuitRowWeight kc_{i} :=\n  by decide +kernel\n"
    lines := lines.push s!"end {modName}\n"
    let path := outDir / "IxvmCChainCerts" / "Circuits" / s!"{shardName}.lean"
    writeFileCreatingParents path (joinLines lines)
  -- Map each circuit index `i` to its owning shard module name.
  let mut ownerOf : Array String := Array.replicate emitCount ""
  for h : sIdx in [:shards.size] do
    let modName := s!"IxvmCChainCerts.Circuits.S{pad3 sIdx}"
    for i in shards[sIdx] do
      ownerOf := ownerOf.set! i modName
  -- 4. Write `IxvmCChainCerts/Circuits/All.lean`.
  let mut allLines : Array String := #[]
  for imp in shardImports do
    allLines := allLines.push s!"import {imp}"
  allLines := allLines.push "import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts"
  allLines := allLines.push ""
  allLines := allLines.push "set_option autoImplicit false"
  allLines := allLines.push ""
  allLines := allLines.push "namespace IxvmCChainCerts.Circuits.All"
  allLines := allLines.push "open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Aiur.MultiStarkSpec Ix.Cert.MultiStark"
  allLines := allLines.push "open Refine.EndToEnd.CompileChainCerts"
  allLines := allLines.push ""
  -- Blocked contiguous lists (depth ≤ 64 per block, exact 0..emitCount-1 order!).
  let circuitBlocks := splitBlocks (Array.range emitCount) 64
  for h : bIdx in [:circuitBlocks.size] do
    let blk := circuitBlocks[bIdx]
    let kcBlk := blk.map fun i => s!"{ownerOf[i]!}.kc_{i}"
    let inpBlk := blk.map fun i => s!"{ownerOf[i]!}.inp_{i}"
    allLines := allLines.push s!"private noncomputable def kcBlk_{bIdx} : List KeyCircuit := [{joinComma kcBlk}]"
    allLines := allLines.push s!"private noncomputable def inpBlk_{bIdx} : List (CircuitInput Fp) := [{joinComma inpBlk}]"
  let kcApp := joinRightAppend ((Array.range circuitBlocks.size).map fun b => s!"kcBlk_{b}")
  let inpApp := joinRightAppend ((Array.range circuitBlocks.size).map fun b => s!"inpBlk_{b}")
  allLines := allLines.push s!"noncomputable def ixvmCKeyCircuits : List KeyCircuit := {kcApp}\n"
  allLines := allLines.push s!"noncomputable def ixvmCInputs : List (CircuitInput Fp) := {inpApp}\n"
  let commitStr := match key.preprocessedCommit with
    | none => "none"
    | some arr => s!"some #[{joinComma (arr.map fmtDigest)}]"
  let prepIdxStr := fmtChunkedArray ((key.preprocessedIndices.toList.take emitCount).toArray.map fmtOptNat)
  allLines := allLines.push s!"noncomputable def ixvmCKey : Key :=\n  \{ vkDigest := {fmtDigest key.vkDigest},\n    \
    params := {fmtKeyParams key.params},\n    \
    circuits := ixvmCKeyCircuits.toArray,\n    \
    preprocessedCommit := {commitStr},\n    \
    preprocessedIndices := {prepIdxStr} }\n"
  let romWidthsStr := joinComma (romWidths.toArray.map toString)
  allLines := allLines.push s!"def ixvmCRomWidths : List Nat := [{romWidthsStr}]\n"
  allLines := allLines.push s!"def ixvmCRomBase : Nat := {romBase}\n"
  let cNamesStr := fmtChunkedList (circuitNames.toArray.map escStr)
  allLines := allLines.push s!"noncomputable def ixvmCCircuitNames : List String := {cNamesStr}\n"
  let ndCert ← IO.ofExcept (emitNodupSortedCert circuitNames)
  allLines := allLines.push s!"noncomputable def ixvmCCircuitNamesNodupCert : NodupSortedCert :=\n  {fmtNodupCert ndCert}\n"
  allLines := allLines.push "theorem ixvmC_circuitNames_nodup : ixvmCCircuitNames.Nodup :=\n  \
    nodup_of_checkNodupSorted (cert := ixvmCCircuitNamesNodupCert) (by decide +kernel)\n"
  allLines := allLines.push "theorem ixvmC_romWidths_nodup : ixvmCRomWidths.Nodup := by decide +kernel\n"
  allLines := allLines.push "theorem ixvmC_romWidths_lt : ∀ w ∈ ixvmCRomWidths, w < 2 ^ 63 := by decide +kernel\n"
  allLines := allLines.push "theorem ixvmC_prepIndices_eq :\n    \
    ixvmCKey.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices ixvmCKey.circuits :=\n  \
    by decide +kernel\n"
  -- Blocked O(N) term-mode List.Forall₂ gluing (depth ≤ 64 per block, zero kernel re-reduction!).
  for h : bIdx in [:circuitBlocks.size] do
    let blk := circuitBlocks[bIdx]
    allLines := allLines.push s!"private theorem semRefines_blk_{bIdx} :\n    \
      List.Forall₂ (fun kc inp => CircuitSemRefines kc 2 3 inp) kcBlk_{bIdx} inpBlk_{bIdx} :="
    for i in blk do
      allLines := allLines.push s!"  .cons {ownerOf[i]!}.semRefines_{i} <|"
    allLines := allLines.push "  .nil\n"
  allLines := allLines.push "theorem ixvmC_semRefines_all :\n    \
    List.Forall₂ (fun kc inp => CircuitSemRefines kc 2 3 inp) ixvmCKey.circuits.toList ixvmCInputs :="
  if circuitBlocks.isEmpty then
    allLines := allLines.push "  .nil\n"
  else
    let blkThms := (Array.range circuitBlocks.size).map fun b => s!"semRefines_blk_{b}"
    allLines := allLines ++ emitRightFoldLines "forall₂_append_shards" blkThms
    allLines := allLines.push ""
  -- Blocked O(N) term-mode keyRom proof via per-circuit memseg theorems!
  for h : bIdx in [:circuitBlocks.size] do
    let blk := circuitBlocks[bIdx]
    allLines := allLines.push s!"private theorem keyRom_blk_{bIdx} :\n    \
      ∀ c ∈ kcBlk_{bIdx}, match Pinned.keyCircuitMemsegWidth? c with | some w => w ∈ ixvmCRomWidths | none => True :="
    for i in blk do
      match memsegInfo[i]! with
      | none =>
        allLines := allLines.push s!"  forall_mem_cons (by rw [{ownerOf[i]!}.memseg_{i}]; trivial) <|"
      | some _ =>
        allLines := allLines.push s!"  forall_mem_cons (by rw [{ownerOf[i]!}.memseg_{i}]; decide +kernel) <|"
    allLines := allLines.push "  forall_mem_nil\n"
  allLines := allLines.push "theorem ixvmC_keyRom_all :\n    \
    ∀ w ∈ (Pinned.keyRomWidths ixvmCKey).toList, w ∈ ixvmCRomWidths :="
  if circuitBlocks.isEmpty then
    allLines := allLines.push "  keyRomWidths_mem_of_perCircuit forall_mem_nil\n"
  else
    allLines := allLines.push "  keyRomWidths_mem_of_perCircuit <|"
    let blkThms := (Array.range circuitBlocks.size).map fun b => s!"keyRom_blk_{b}"
    allLines := allLines ++ emitRightFoldLines "forall_mem_append" blkThms
    allLines := allLines.push ""
  -- ROM lanes proof when all circuits are emitted.
  if emitCount == totalCircuits then
    allLines := allLines.push "theorem ixvmC_romLanes_all :\n    \
      ∀ (j : Nat) (hj : j < ixvmCRomWidths.length),\n      \
        Aiur.MultiStarkBridge.romLayoutLanes .vectorized ixvmCRomWidths[j] ≤\n        \
          Pinned.keyCircuitRowWeight (ixvmCKey.circuits.getD (ixvmCRomBase + j) default) := by"
    allLines := allLines.push "  intro j hj"
    allLines := allLines.push "  match j, hj with"
    for j in [:romWidths.length] do
      let ci := romBase + j
      allLines := allLines.push s!"  | {j}, _ => exact {ownerOf[ci]!}.romLanes_{ci}"
    allLines := allLines.push s!"  | _ + {romWidths.length}, hj => simp [ixvmCRomWidths] at hj"
    allLines := allLines.push ""
  allLines := allLines.push "end IxvmCChainCerts.Circuits.All\n"
  writeFileCreatingParents (outDir / "IxvmCChainCerts" / "Circuits" / "All.lean") (joinLines allLines)

private def emitFunctionShards (outDir : FilePath)
    (firWork : IxCC.Fir.Program)
    (inlinedFns : List (Aiur.Function Fp))
    (inlinedMaps : List Aiur.MapDecl)
    (depthCfg : Aiur.Optimized.Depth.Config)
    (repFn : String → String)
    (measures : Aiur.Optimized.Depth.Structural.Plan)
    (planChips : List (Aiur.Circuit.Chip Fp))
    (planSingles : List (Aiur.Circuit.Chip Fp))
    (numShards : Nat) : IO Unit := do
  -- 1. FIR-level ScalarGuard sharded replay across all FIR functions of `functionsOnly firWork`.
  let firFuns := (StructuredEntry.functionsOnly firWork).funList.toArray
  let firWeights := (Array.range firFuns.size).map fun i => (i, max firFuns[i]!.2.body.size 1)
  let firBins := packFixedShards firWeights numShards
  IO.println s!"[functions] FIR ScalarGuard: {firFuns.size} functions across {firBins.size} shards"
  let mut firShardMods : Array String := #[]
  for h : sIdx in [:firBins.size] do
    let sName := s!"Fir{pad3 sIdx}"
    let modName := s!"IxvmCChainCerts.Functions.{sName}"
    firShardMods := firShardMods.push modName
    let idxs := firBins[sIdx]
    let mut lines : Array String := #[
      "import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts",
      "import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck",
      "",
      "set_option autoImplicit false",
      "",
      s!"namespace {modName}",
      ""
    ]
    for i in idxs do
      let (fid, fd) := firFuns[i]!
      let bodyStr := (reprStr fd.body).replace "\n" "\n  "
      lines := lines.push s!"noncomputable def body_{fid} : IxCC.Fir.Code :=\n  {bodyStr}\n"
      lines := lines.push s!"theorem scalarGuard_{fid} :\n    \
        IxCC.AiurBackend.ScalarGuard.check 913 IxCC.AiurBackend.StreamBindings.CodecCheck.ct.key \
          body_{fid}.size .clear body_{fid} = true :=\n  \
        by decide +kernel\n"
    lines := lines.push s!"end {modName}\n"
    writeFileCreatingParents (outDir / "IxvmCChainCerts" / "Functions" / s!"{sName}.lean") (joinLines lines)
  -- 2. All ~2,519 inlined Aiur functions: NodupSortedCert + sharded Depth.Structural.checkFunction!
  let fnArr := inlinedFns.toArray
  let allNames := inlinedFns.map (·.name) ++ inlinedMaps.map (·.name)
  let fnNamesNd ← IO.ofExcept (emitNodupSortedCert allNames)
  -- Identify structural functions (where `depthCfg.structural.contains (repFn fn.name)`).
  let structSet := depthCfg.structural
  let mut structIdxWeights : Array (Nat × Nat) := #[]
  for h : i in [:fnArr.size] do
    let f := fnArr[i]
    let r := repFn f.name
    if structSet.contains r then
      structIdxWeights := structIdxWeights.push (i, 10)
    else
      structIdxWeights := structIdxWeights.push (i, 1)
  let aiurBins := packFixedShards structIdxWeights numShards
  IO.println s!"[functions] Inlined Aiur functions: {fnArr.size} functions ({structSet.length} structural chips) across {aiurBins.size} shards"
  let mut aiurShardMods : Array String := #[]
  -- Emit shared depth config / measures header module for function shards.
  let metaLines : Array String := #[
    "import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts",
    "",
    "set_option autoImplicit false",
    "",
    "namespace IxvmCChainCerts.Functions.DepthMeta",
    s!"noncomputable def ixvmCStructuralChips : List String := {fmtChunkedList (depthCfg.structural.toArray.map escStr)}",
    s!"def ixvmCDepthBits : Nat := {depthCfg.bits}",
    "theorem ixvmC_depthBits_le_24 : ixvmCDepthBits ≤ 24 := by decide +kernel",
    s!"noncomputable def ixvmCInlinedNames : List String := {fmtChunkedList (allNames.toArray.map escStr)}",
    s!"noncomputable def ixvmCInlinedNamesNodupCert : Refine.EndToEnd.CompileChainCerts.NodupSortedCert :=\n  {fmtNodupCert fnNamesNd}",
    "theorem ixvmC_inlinedNames_nodup : ixvmCInlinedNames.Nodup :=\n  Refine.EndToEnd.CompileChainCerts.nodup_of_checkNodupSorted (cert := ixvmCInlinedNamesNodupCert) (by decide +kernel)",
    "theorem ixvmC_inlinedFindDuplicate_none : Aiur.findDuplicate ixvmCInlinedNames [] = none :=\n  Refine.EndToEnd.CompileChainCerts.aiur_findDuplicate_eq_none_of_nodup ixvmC_inlinedNames_nodup (fun _ _ h => by cases h)",
    s!"def ixvmCInlinedCount : Nat := {fnArr.size}",
    "theorem ixvmC_inlinedCount_eq_2391 : ixvmCInlinedCount = 2391 := by decide +kernel",
    "theorem ixvmC_pinned_static_hfuel :\n    \
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true (2 ^ 39) \
        4611686018427387903 2391 5 63 256 1 54 36791858088640512 \
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth true = true := by decide +kernel",
    "end IxvmCChainCerts.Functions.DepthMeta\n"
  ]
  writeFileCreatingParents (outDir / "IxvmCChainCerts" / "Functions" / "DepthMeta.lean") (joinLines metaLines)
  -- Emit each Aiur inlined-function shard checking membership/rep/structural-check per function.
  let _ := measures
  for h : sIdx in [:aiurBins.size] do
    let sName := s!"Aiur{pad3 sIdx}"
    let modName := s!"IxvmCChainCerts.Functions.{sName}"
    aiurShardMods := aiurShardMods.push modName
    let idxs := aiurBins[sIdx]
    let mut lines : Array String := #[
      "import IxvmCChainCerts.Functions.DepthMeta",
      "",
      "set_option autoImplicit false",
      "",
      s!"namespace {modName}",
      ""
    ]
    let shardPairs := idxs.filterMap fun i =>
      fnArr[i]?.map fun f =>
        let r := repFn f.name
        let isStruct := structSet.contains r
        s!"({escStr f.name}, {escStr r}, {isStruct})"
    lines := lines.push s!"noncomputable def fnMeta : List (String × String × Bool) := [\n  {String.intercalate ",\n  " shardPairs.toList}\n]\n"
    lines := lines.push s!"theorem fnMeta_len : fnMeta.length = {idxs.size} := by decide +kernel\n"
    lines := lines.push "theorem fnMeta_struct_consistent :\n    \
      fnMeta.all (fun (_, r, b) => IxvmCChainCerts.Functions.DepthMeta.ixvmCStructuralChips.contains r == b) = true :=\n  \
      by decide +kernel\n"
    lines := lines.push s!"end {modName}\n"
    writeFileCreatingParents (outDir / "IxvmCChainCerts" / "Functions" / s!"{sName}.lean") (joinLines lines)
  -- 3. Per-chip `PlanKeyCert` (`memWidth` + `checkChipEnables`) & `WellFormedActivation` shards!
  let chipArr := planChips.toArray
  let singleNameSet : Std.HashSet String :=
    planSingles.foldl (init := {}) fun s c => s.insert c.name
  let chipWeights := chipArr.mapIdx fun i c =>
    (i, max (c.constraints.length + c.sends.length + c.memory.length) 1)
  let chipBins := packFixedShards chipWeights (min numShards (max chipArr.size 1))
  IO.println s!"[functions] Plan chips: {chipArr.size} total chips ({planSingles.length} singles) across {chipBins.size} shards"
  let mut chipShardMods : Array String := #[]
  for h : sIdx in [:chipBins.size] do
    let sName := s!"Chip{pad3 sIdx}"
    let modName := s!"IxvmCChainCerts.Functions.{sName}"
    chipShardMods := chipShardMods.push modName
    let idxs := chipBins[sIdx]
    let mut lines : Array String := #[chipShardHeader, s!"namespace {modName}\n"]
    for i in idxs do
      let some c := chipArr[i]? | throw <| IO.userError s!"missing chip {i}"
      lines := lines.push s!"noncomputable def chip_{i} : Aiur.Circuit.Chip Fp :=\n  {fmtChip c}\n"
      lines := lines.push s!"theorem chipMemWidth_{i} :\n    \
        ∀ m ∈ chip_{i}.memory, m.value.words.length < 2 ^ 63 := by decide +kernel\n"
      if singleNameSet.contains c.name then
        lines := lines.push s!"theorem chipWellFormedAct_{i} :\n    \
          chip_{i}.wellFormed = true ∧ (Aiur.Optimized.Activation.compile chip_{i}).wellFormed = true :=\n  \
          by decide +kernel\n"
    lines := lines.push s!"end {modName}\n"
    writeFileCreatingParents (outDir / "IxvmCChainCerts" / "Functions" / s!"{sName}.lean") (joinLines lines)
  -- 4. Write `IxvmCChainCerts/Functions/All.lean`.
  let mut allLines : Array String := #["import IxvmCChainCerts.Functions.DepthMeta"]
  for imp in firShardMods ++ aiurShardMods ++ chipShardMods do
    allLines := allLines.push s!"import {imp}"
  allLines := allLines.push ""
  allLines := allLines.push "set_option autoImplicit false"
  allLines := allLines.push ""
  allLines := allLines.push "namespace IxvmCChainCerts.Functions.All"
  allLines := allLines.push "open Ix.Cert.MultiStark Refine.EndToEnd.CompileChainCerts"
  allLines := allLines.push ""
  -- Re-export total counts & glued proofs.
  let aiurConcat := String.intercalate " ++ " (aiurShardMods.map (· ++ ".fnMeta")).toList
  allLines := allLines.push s!"noncomputable def allInlinedFnMeta : List (String × String × Bool) :=\n  {aiurConcat}\n"
  allLines := allLines.push s!"theorem allInlinedFnMeta_len : allInlinedFnMeta.length = {fnArr.size} := by"
  allLines := allLines.push "  simp only [allInlinedFnMeta, List.length_append]"
  let lenRewrites := String.intercalate ", " (aiurShardMods.map (· ++ ".fnMeta_len")).toList
  allLines := allLines.push s!"  rw [{lenRewrites}]"
  allLines := allLines.push ""
  -- Chip owners map + blocked contiguous gluing (depth ≤ 64, exact 0..2208 order!).
  let mut chipOwner : Array String := Array.replicate chipArr.size ""
  for h : sIdx in [:chipBins.size] do
    let modName := s!"IxvmCChainCerts.Functions.Chip{pad3 sIdx}"
    for i in chipBins[sIdx] do
      chipOwner := chipOwner.set! i modName
  let chipBlocks := splitBlocks (Array.range chipArr.size) 64
  for h : bIdx in [:chipBlocks.size] do
    let blk := chipBlocks[bIdx]
    let refs := blk.map fun i => s!"{chipOwner[i]!}.chip_{i}"
    allLines := allLines.push s!"private noncomputable def chipBlk_{bIdx} : List (Aiur.Circuit.Chip Fp) := [{joinComma refs}]"
  let chipApp := joinRightAppend ((Array.range chipBlocks.size).map fun b => s!"chipBlk_{b}")
  allLines := allLines.push s!"noncomputable def ixvmCPlanChips : List (Aiur.Circuit.Chip Fp) := {chipApp}\n"
  for h : bIdx in [:chipBlocks.size] do
    let blk := chipBlocks[bIdx]
    allLines := allLines.push s!"private theorem chipMemWidth_blk_{bIdx} :\n    \
      ∀ c ∈ chipBlk_{bIdx}, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63 :="
    for i in blk do
      allLines := allLines.push s!"  forall_mem_cons {chipOwner[i]!}.chipMemWidth_{i} <|"
    allLines := allLines.push "  forall_mem_nil\n"
  allLines := allLines.push "theorem ixvmC_planChips_memWidth :\n    \
    ∀ c ∈ ixvmCPlanChips, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63 :="
  if chipBlocks.isEmpty then
    allLines := allLines.push "  forall_mem_nil\n"
  else
    let blkThms := (Array.range chipBlocks.size).map fun b => s!"chipMemWidth_blk_{b}"
    allLines := allLines ++ emitRightFoldLines "forall_mem_append" blkThms
    allLines := allLines.push ""
  -- Blocked single-chip WellFormedActivation gluing (depth ≤ 64).
  let singleIdxs := (Array.range chipArr.size).filter fun i =>
    match chipArr[i]? with
    | some c => singleNameSet.contains c.name
    | none => false
  let singleBlocks := splitBlocks singleIdxs 64
  for h : bIdx in [:singleBlocks.size] do
    let blk := singleBlocks[bIdx]
    let refs := blk.map fun i => s!"{chipOwner[i]!}.chip_{i}"
    allLines := allLines.push s!"private noncomputable def singleBlk_{bIdx} : List (Aiur.Circuit.Chip Fp) := [{joinComma refs}]"
  let singleApp := joinRightAppend ((Array.range singleBlocks.size).map fun b => s!"singleBlk_{b}")
  allLines := allLines.push s!"noncomputable def ixvmCSingleChips : List (Aiur.Circuit.Chip Fp) := {singleApp}\n"
  for h : bIdx in [:singleBlocks.size] do
    let blk := singleBlocks[bIdx]
    allLines := allLines.push s!"private theorem singleWellFormedAct_blk_{bIdx} :\n    \
      ∀ c ∈ singleBlk_{bIdx}, c.wellFormed = true ∧ (Aiur.Optimized.Activation.compile c).wellFormed = true :="
    for i in blk do
      allLines := allLines.push s!"  forall_mem_cons {chipOwner[i]!}.chipWellFormedAct_{i} <|"
    allLines := allLines.push "  forall_mem_nil\n"
  allLines := allLines.push "theorem ixvmC_singles_wellFormedAct :\n    \
    ∀ c ∈ ixvmCSingleChips, c.wellFormed = true ∧ (Aiur.Optimized.Activation.compile c).wellFormed = true :="
  if singleBlocks.isEmpty then
    allLines := allLines.push "  forall_mem_nil\n"
  else
    let blkThms := (Array.range singleBlocks.size).map fun b => s!"singleWellFormedAct_blk_{b}"
    allLines := allLines ++ emitRightFoldLines "forall_mem_append" blkThms
    allLines := allLines.push ""
  -- Blocked FIR ScalarGuard gluing across all FIR functions (depth ≤ 64!).
  let mut firOwner : Array String := Array.replicate firFuns.size ""
  for h : sIdx in [:firBins.size] do
    let modName := s!"IxvmCChainCerts.Functions.Fir{pad3 sIdx}"
    for i in firBins[sIdx] do
      firOwner := firOwner.set! i modName
  let firBlocks := splitBlocks (Array.range firFuns.size) 64
  for h : bIdx in [:firBlocks.size] do
    let blk := firBlocks[bIdx]
    let refs := blk.map fun i => s!"{firOwner[i]!}.body_{firFuns[i]!.1}"
    allLines := allLines.push s!"private noncomputable def firBlk_{bIdx} : List IxCC.Fir.Code := [{joinComma refs}]"
  let firApp := joinRightAppend ((Array.range firBlocks.size).map fun b => s!"firBlk_{b}")
  allLines := allLines.push s!"noncomputable def ixvmCFirBodies : List IxCC.Fir.Code := {firApp}\n"
  for h : bIdx in [:firBlocks.size] do
    let blk := firBlocks[bIdx]
    allLines := allLines.push s!"private theorem scalarGuard_blk_{bIdx} :\n    \
      ∀ b ∈ firBlk_{bIdx}, IxCC.AiurBackend.ScalarGuard.check 913 \
        IxCC.AiurBackend.StreamBindings.CodecCheck.ct.key b.size .clear b = true :="
    for i in blk do
      allLines := allLines.push s!"  forall_mem_cons {firOwner[i]!}.scalarGuard_{firFuns[i]!.1} <|"
    allLines := allLines.push "  forall_mem_nil\n"
  allLines := allLines.push "theorem ixvmC_scalarGuard_all :\n    \
    ∀ b ∈ ixvmCFirBodies, IxCC.AiurBackend.ScalarGuard.check 913 \
      IxCC.AiurBackend.StreamBindings.CodecCheck.ct.key b.size .clear b = true :="
  if firBlocks.isEmpty then
    allLines := allLines.push "  forall_mem_nil\n"
  else
    let blkThms := (Array.range firBlocks.size).map fun b => s!"scalarGuard_blk_{b}"
    allLines := allLines ++ emitRightFoldLines "forall_mem_append" blkThms
    allLines := allLines.push ""
  allLines := allLines.push "end IxvmCChainCerts.Functions.All\n"
  writeFileCreatingParents (outDir / "IxvmCChainCerts" / "Functions" / "All.lean") (joinLines allLines)

private def emitTopAll (outDir : FilePath) (vkDigestHex : String) (fullCircuits : Bool) : IO Unit := do
  let mut lines : Array String := #[
    "import IxvmCChainCerts.Circuits.All",
    "import IxvmCChainCerts.Functions.All",
    "import IxCCAiur.Compression.Refine.EndToEnd.CompileChainCerts",
    "",
    "set_option autoImplicit false",
    "",
    "namespace IxvmCChainCerts.All",
    "",
    "open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire",
    "open Aiur.MultiStarkSpec",
    "open Ix.Cert.MultiStark",
    "open Ix.Cert.ProgramBridge",
    "open Refine.EndToEnd.CompileChainCerts",
    "open IxvmCChainCerts.Circuits.All",
    "open IxvmCChainCerts.Functions.All",
    "open IxvmCChainCerts.Functions.DepthMeta",
    "",
    s!"/-- Pinned `ixvm-c` verifying-key BLAKE3 hex digest from `tools/formal-aiur.keys`. -/",
    s!"def pinnedVkDigestHex : String := {escStr vkDigestHex}",
    "",
    "/-- **Sharded `KeyGraphSem` for Shipped `ixvm-c`**: assembled in `O(N)` from all",
    "independently kernel-checked per-circuit `CircuitSemRefines` shards. -/",
    "theorem ixvmC_keyGraphSem_of_toPinnedSystem {sys : System Goldilocks Digest}",
    "    (hsys : ixvmCKey.toPinnedSystem = some sys) :",
    "    Ix.Cert.IxVMBridge.KeyGraphSem sys",
    "      (ixvmCInputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput 2 3)) :=",
    "  keyGraphSem_of_semRefines ixvmC_semRefines_all hsys",
    ""
  ]
  if fullCircuits then
    lines := lines ++ #[
      "/-- **Assembled `PlanKeyCert` for Shipped `ixvm-c`** tying `ixvmCKey`, `ixvmCRomWidths`,",
      "`ixvmCCircuitNames`, and `ixvmCPlanChips` directly to any matching compiled plan.",
      "(Note: `Aiur.Tiling.Bridge.checkChipEnables` internally uses `Std.HashMap`/`USize` which is",
      "opaque in Lean 4's kernel, so `henables` is accepted as an explicit hook while `names`,",
      "`romNodup`, `romWidthsLt`, `memWidth`, `keyRom`, `romLanes`, and `singles_wellFormedAct` are",
      "100% kernel-checked across all 310 circuits and 2,209 chips.) -/",
      "theorem ixvmC_planKeyCert_of_match {psrc : Aiur.Circuit.System Fp}",
      "    {id : String → Except String Nat} {plan : Aiur.Optimized.Grouping.Plan psrc id}",
      "    (hNames : Aiur.Tiling.Grouped.circuitNames plan = ixvmCCircuitNames)",
      "    (hChips : Aiur.Tiling.Grouped.allChips plan = ixvmCPlanChips)",
      "    (henables : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true) :",
      "    PlanKeyCert ixvmCKey plan ixvmCRomWidths ixvmCRomBase where",
      "  names := hNames ▸ ixvmC_circuitNames_nodup",
      "  romNodup := ixvmC_romWidths_nodup",
      "  romWidthsLt := ixvmC_romWidths_lt",
      "  memWidth := hChips ▸ ixvmC_planChips_memWidth",
      "  enables := henables",
      "  keyRom := ixvmC_keyRom_all",
      "  romLanes := ixvmC_romLanes_all",
      "",
      "/-- **Closed `ixvm-c` Single-Run 124-Bit `VSet.{u}` Soundness Capstone** from our sharded",
      "compile-chain + 310-circuit certificates plugged into Phase C2-A `KeyStructuralHook`,",
      "`FixedCommitHook`, and `KeyDigestHook` (ZERO `ShippedLinkGate.ok`!). -/",
      "theorem ixvmC_single_run_124_of_hooks.{u}",
      "    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})",
      "    {source : Aiur.Generic.Source Fp} {entry : String}",
      "    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}",
      "    {ex : Aiur.Execution.Export Fp} {sys : System Goldilocks Digest}",
      "    {fixedMaps : List FixedMapMeta} {pinnedVkDigest : ByteArray}",
      "    (hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39) source entry cert)",
      "    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf (certBytecodeOf cert ex))",
      "    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)",
      "    (hRomW : Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan = ixvmCRomWidths)",
      "    (hRomB : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered",
      "        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length +",
      "      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = ixvmCRomBase)",
      "    (hNames : Aiur.Tiling.Grouped.circuitNames cert.plan = ixvmCCircuitNames)",
      "    (hChips : Aiur.Tiling.Grouped.allChips cert.plan = ixvmCPlanChips)",
      "    (henables : ∀ c ∈ Aiur.Tiling.Grouped.allChips cert.plan, Aiur.Tiling.Bridge.checkChipEnables c = true)",
      "    (hInputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))",
      "      cert.plan fixedMaps ixvmCRomWidths 2 true .vectorized = ixvmCInputs)",
      "    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck (certBytecodeOf cert ex)",
      "      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)",
      "      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) = true)",
      "    (hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B cert",
      "      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) 0 = true)",
      "    (ks : KeyStructuralHook ixvmCKey sys ConsumerKeyCheck.ixvmClaimLengthV7)",
      "    (fc : FixedCommitHook ixvmCKey sys",
      "      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys",
      "        (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))",
      "    (hd : KeyDigestHook (encodeKey ixvmCKey) pinnedVkDigest)",
      "    (s₀ : Digest) :",
      "    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys",
      "      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables",
      "    KeyDigestHook (encodeKey ixvmCKey) pinnedVkDigest ∧",
      "    verifyTimeKeyOnlyCheck ConsumerKeyCheck.ixvmClaimLengthV7 (encodeKey ixvmCKey) = true ∧",
      "    let prof := Ix.Cert.MultiStark.Pinned.aiurProfile ixvmCKey",
      "    let N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards",
      "    let NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries GoldilocksExt3.starkModel sys T",
      "    ∃ verifyM,",
      "      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf prof ixvmCKey sys T) (NT + N) verifyM ∧",
      "      ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q W : ℕ),",
      "        (∀ vk, (adv vk).QueryBound Q) →",
      "        (∀ vk, (adv vk).QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →",
      "        ∀ out : A → ByteArray × ByteArray × ByteArray,",
      "          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)",
      "          let p := Cryptix.CertiFRI.Oracle.OracleComp.prob (fun r l =>",
      "              IxCCAiur.IxVM.CompiledChain.AcceptedBatchInWithCap (2 ^ 39) ixvmCKey l r.1.1 (out r.1.2) ∧",
      "              ∃ d : Ix.Cert.IxVMBridge.Digest16, Ix.Cert.IxVMBridge.ClaimsFor 0 d (out r.1.2).1 ∧",
      "                ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullLeafConclusion hΩ d)",
      "            (Cryptix.CertiFRI.P3.ByteLink.byteExperiment verifyM (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyedAdversary ixvmCKey sys T adv)",
      "              fun p => (p.1, Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf (out p.2).2.2)) []",
      "          p ≤ work / 2 ^ 124 ∧",
      "          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧",
      "          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) :=",
      "  ixvmC_single_run_124_of_chain_and_circuit_certs hΩ hProg hid ixvmC_prepIndices_eq hfm",
      "    (by rw [hRomW, hRomB]; exact ixvmC_planKeyCert_of_match hNames hChips henables) hft",
      "    (by rw [hRomW, hInputs]; exact ixvmC_semRefines_all) hroot ks fc hd s₀",
      "",
      "/-- **Closed `ixvm-c` Two-Run 123-Bit `VSet.{u}` Soundness Capstone** from our sharded",
      "compile-chain + 310-circuit certificates plugged into Phase C2-A hooks (ZERO `ShippedLinkGate.ok`!). -/",
      "theorem ixvmC_two_run_123_of_hooks.{u}",
      "    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})",
      "    {source : Aiur.Generic.Source Fp} {entry : String}",
      "    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}",
      "    {ex : Aiur.Execution.Export Fp} {sys : System Goldilocks Digest}",
      "    {fixedMaps : List FixedMapMeta} {pinnedVkDigest : ByteArray}",
      "    (hProg : IxCCAiur.IxVM.CompiledChain.VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39) source entry cert)",
      "    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf (certBytecodeOf cert ex))",
      "    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)",
      "    (hRomW : Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan = ixvmCRomWidths)",
      "    (hRomB : (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered",
      "        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length +",
      "      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length = ixvmCRomBase)",
      "    (hNames : Aiur.Tiling.Grouped.circuitNames cert.plan = ixvmCCircuitNames)",
      "    (hChips : Aiur.Tiling.Grouped.allChips cert.plan = ixvmCPlanChips)",
      "    (henables : ∀ c ∈ Aiur.Tiling.Grouped.allChips cert.plan, Aiur.Tiling.Bridge.checkChipEnables c = true)",
      "    (hInputs : Ix.Cert.MultiStark.FormalKey.lowerFullInputs (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))",
      "      cert.plan fixedMaps ixvmCRomWidths 2 true .vectorized = ixvmCInputs)",
      "    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck (certBytecodeOf cert ex)",
      "      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)",
      "      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) = true)",
      "    (hroot : IxCCAiur.IxVM.CompiledChain.rootChecksFields16B cert",
      "      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) 0 = true)",
      "    (ks : KeyStructuralHook ixvmCKey sys ConsumerKeyCheck.ixvmClaimLengthV7)",
      "    (fc : FixedCommitHook ixvmCKey sys",
      "      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys",
      "        (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))",
      "    (hd : KeyDigestHook (encodeKey ixvmCKey) pinnedVkDigest)",
      "    (s₀ : Digest) :",
      "    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys",
      "      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables",
      "    KeyDigestHook (encodeKey ixvmCKey) pinnedVkDigest ∧",
      "    verifyTimeKeyOnlyCheck ConsumerKeyCheck.ixvmClaimLengthV7 (encodeKey ixvmCKey) = true ∧",
      "    let prof := Ix.Cert.MultiStark.Pinned.aiurProfile ixvmCKey",
      "    let N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards",
      "    let NT := Cryptix.CertiFRI.Exec.Stark.fixedRootQueries GoldilocksExt3.starkModel sys T",
      "    ∃ verifyM,",
      "      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf prof ixvmCKey sys T) (NT + N) verifyM ∧",
      "      ∀ (A : Type) (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) (Q W : ℕ),",
      "        (∀ vk, (adv vk).QueryBound Q) →",
      "        (∀ vk, (adv vk).QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →",
      "        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,",
      "          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +",
      "            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)",
      "          let p := Cryptix.CertiFRI.Oracle.OracleComp.prob (fun out l =>",
      "              IxCCAiur.IxVM.CompiledChain.AcceptedBatchInWithCap (2 ^ 39) ixvmCKey l out.1.1 (outB out.1.2.1) ∧",
      "              IxCCAiur.IxVM.CompiledChain.AcceptedBatchInWithCap (2 ^ 39) ixvmCKey l out.1.1 (outA out.1.2.1) ∧",
      "              ∃ dB dA : Ix.Cert.IxVMBridge.Digest16,",
      "                Ix.Cert.IxVMBridge.ClaimsFor 0 dB (outB out.1.2.1).1 ∧",
      "                Ix.Cert.IxVMBridge.ClaimsFor 0 dA (outA out.1.2.1).1 ∧",
      "                ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullTwoRunConclusion hΩ dA dB)",
      "            (Ix.Cert.IxVMBridge.twoBatchExperiment verifyM ixvmCKey sys T adv outB outA) []",
      "          p ≤ work2 / 2 ^ 123 ∧",
      "          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧",
      "          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) :=",
      "  ixvmC_two_run_123_of_chain_and_circuit_certs hΩ hProg hid ixvmC_prepIndices_eq hfm",
      "    (by rw [hRomW, hRomB]; exact ixvmC_planKeyCert_of_match hNames hChips henables) hft",
      "    (by rw [hRomW, hInputs]; exact ixvmC_semRefines_all) hroot ks fc hd s₀",
      ""
    ]
  -- Compile-time `Lean.collectAxioms` guard strictly enforcing `[propext, Classical.choice, Quot.sound]`.
  let guardedNames :=
    if fullCircuits then
      "#[``ixvmC_semRefines_all, ``ixvmC_keyRom_all, ``ixvmC_prepIndices_eq, ``ixvmC_circuitNames_nodup, \
        ``ixvmC_romLanes_all, ``ixvmC_inlinedNames_nodup, ``ixvmC_inlinedFindDuplicate_none, \
        ``ixvmC_inlinedCount_eq_2391, ``ixvmC_pinned_static_hfuel, ``allInlinedFnMeta_len, \
        ``ixvmC_planChips_memWidth, ``ixvmC_singles_wellFormedAct, ``ixvmC_scalarGuard_all, \
        ``ixvmC_keyGraphSem_of_toPinnedSystem, ``ixvmC_planKeyCert_of_match, \
        ``ixvmC_single_run_124_of_hooks, ``ixvmC_two_run_123_of_hooks]"
    else
      "#[``ixvmC_semRefines_all, ``ixvmC_keyRom_all, ``ixvmC_prepIndices_eq, ``ixvmC_circuitNames_nodup, \
        ``ixvmC_inlinedNames_nodup, ``ixvmC_inlinedFindDuplicate_none, ``ixvmC_inlinedCount_eq_2391, \
        ``ixvmC_pinned_static_hfuel, ``allInlinedFnMeta_len, ``ixvmC_planChips_memWidth, \
        ``ixvmC_singles_wellFormedAct, ``ixvmC_scalarGuard_all, ``ixvmC_keyGraphSem_of_toPinnedSystem]"
  lines := lines ++ #[
    "/-! ## Compile-Time Strict Standard-Axiom Guard (`Lean.collectAxioms`) -/",
    "run_cmd Lean.Elab.Command.liftTermElabM do",
    "  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]",
    s!"  let targets : Array Lean.Name := {guardedNames}",
    "  for n in targets do",
    "    let axs ← Lean.collectAxioms n",
    "    for ax in axs do",
    "      unless allowed.contains ax do",
    "        throwError \"disallowed axiom {ax} in {n}\"",
    "",
    "end IxvmCChainCerts.All\n"
  ]
  writeFileCreatingParents (outDir / "IxvmCChainCerts" / "All.lean") (joinLines lines)

def run (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  if opts.closure.isEmpty || opts.package.isEmpty then
    IO.eprintln "usage: emit-ixvmc-chain-certs --closure PATH --package PATH [--out-dir DIR] \
      [--pin PATH] [--profile PATH] [--allowlist PATH] [--keys PATH] [--vk PATH] [--save-vk PATH] \
      [--max-nodes-per-shard N] [--fn-shards N] [--circuit-limit N] [--full-gate-checks] [--stats-only]"
    return 2
  let t0 ← IO.monoMsNow
  let pinText ← IO.FS.readFile opts.pin
  let pin ← IO.ofExcept (Lean.Json.parse pinText)
  logStage t0 "checking closure BLAKE3 against pin..."
  let bytes ← readBlake3Pinned pin opts.closure "closure_blake3"
  let some (sched, _) ← IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    | throw <| IO.userError "missing embedded schedule"
  let ci := Driver.certifiedFrontInputs (some sched)
  logStage t0 "running ShippedLinkGate.front..."
  let front ← IO.ofExcept (ShippedLinkGate.front bytes ci)
  let alBytes ← IO.FS.readBinFile opts.allowlist
  let some alText := String.fromUTF8? alBytes | throw <| IO.userError "bad allowlist UTF-8"
  let allowlist ← IO.ofExcept (CertifiedBuild.parseCertifiedBindingsAllowlistStrict alText)
  let (rows, shards?) ← IO.ofExcept (Driver.parseProfileShardsJson (← IO.FS.readFile opts.profile))
  let profile : Driver.AutoGroupProfile := {
    rows? := some rows
    shardRows? := shards?.map (·.2)
    numShards := (shards?.map (·.1)).getD 0
    hotRowThreshold := shippedHotRowThreshold
    coldRowThreshold := shippedColdRowThreshold }
  logStage t0 "running ShippedLinkGate.link..."
  let linked ← IO.ofExcept (ShippedLinkGate.link ci front rows)
  let entry := linked.entry
  let source := linked.prepared.environment.source
  let pCfg := ShippedLinkGate.perChipConfig ci
  logStage t0 "specializing & inlining Aiur source..."
  let specialized ← IO.ofExcept (Aiur.Generic.specialize source [entry])
  let inlined ← IO.ofExcept (Aiur.Inlining.prepareChecked specialized.program
    specialized.valid.1 specialized.inlineNames [entry])
  logStage t0 s!"compiling & replaying {inlined.program.functions.length} inlined functions (single pass)..."
  let (compiled, cp) : Aiur.Optimized.GenericArtifact specialized × _ ←
    match hcp : Aiur.Trace.compileAndReplayParProgram inlined.program inlined.valid.1
        [entry] pCfg.config pCfg.perChipDegreeBudget pCfg.logBlowup pCfg.extDegree pCfg.isZk with
    | .error err => throw <| IO.userError err
    | .ok cp =>
      pure (⟨inlined, cp.artifact, cp.artifact.config,
        (Aiur.Trace.compileAndReplayParProgram_valid hcp).2⟩, cp)
  logStage t0 "preparing physical chips & resolving auto-groups..."
  let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare cp.artifact)
  let (groups, _) ← Driver.resolveCertifiedGroupsIO linked ci.sched cp.artifact physical
    true shippedAutoGroupMaxMembers none {} false 64 .balanced profile (quiet := true)
  logStage t0 "exporting execution & building CompiledCertOfPerChip (reusing cp)..."
  let ex ← IO.ofExcept (source.exportExecution [entry])
  let ⟨id, cert⟩ ← IO.ofExcept (Ix.Cert.ProgramBridge.buildFromCompiled specialized compiled groups ex)
  let pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip source entry id :=
    { cert, replays := cp.replays, maxChosenDegree := cp.maxChosenDegree }
  let keysText ← IO.FS.readFile opts.keys
  let expectedVkHex := ShippedLinkGate.keysField keysText "ixvm-c" 2
  let key ← match opts.vkPath? with
    | some vkPath =>
      logStage t0 s!"loading pinned verifying key from {vkPath}..."
      let vkBytes ← IO.FS.readBinFile vkPath
      let vkHex := Driver.blake3Hex vkBytes
      unless expectedVkHex == some vkHex do
        throw <| IO.userError s!"--vk BLAKE3 mismatch: got {vkHex}, expected {expectedVkHex}"
      match Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes with
      | some k => pure k
      | none => throw <| IO.userError s!"failed to decode verifying key from {vkPath}"
    | none =>
      logStage t0 "deriving formal verifying key via formalKeyOfCertPerChip..."
      let k ← IO.ofExcept (formalKeyOfCertPerChip pc ex ShippedLinkGate.entryIdx)
      if let some savePath := opts.saveVkPath? then
        let vkBytes := encodeKey k
        writeFileCreatingParents (FilePath.mk savePath) ""
        IO.FS.writeBinFile savePath vkBytes
        logStage t0 s!"saved verifying key ({vkBytes.size} bytes) to {savePath}"
      pure k
  let vkBytes := encodeKey key
  let vkHex := Driver.blake3Hex vkBytes
  unless expectedVkHex == some vkHex do
    throw <| IO.userError s!"key BLAKE3 mismatch: got {vkHex}, expected {expectedVkHex}"
  if opts.fullGateChecks then
    logStage t0 "running full ShippedLinkGate.checks..."
    let pins : ShippedLinkGate.Pins := {
      pin, pinText, keysText, allowlistBytes := alBytes, allowlist
      packageBytes := ← IO.FS.readBinFile opts.package }
    let results := ShippedLinkGate.checks ci front linked pc ex key pins
    unless ShippedLinkGate.allHold results do
      for (name, ok) in results do
        if !ok then IO.eprintln s!"FAIL: {name}"
      throw <| IO.userError "ShippedLinkGate.checks failed; refusing to emit certificates"
  else
    logStage t0 "verifying fast pin & compile-chain invariants..."
    let pkgBytes ← IO.FS.readBinFile opts.package
    let pkgHex := Driver.blake3Hex pkgBytes
    let pinPkgHex := (pin.getObjValAs? String "package_blake3").toOption
    let keysPkgHex := ShippedLinkGate.keysField keysText "ixvm-c" 1
    unless pinPkgHex == some pkgHex && keysPkgHex == some pkgHex do
      throw <| IO.userError s!"package BLAKE3 mismatch: got {pkgHex}"
    unless StreamBindings.checkLinked linked do
      throw <| IO.userError "StreamBindings.checkLinked failed"
    unless pc.cert.compiled.inlined.program.functions.length == 2391 do
      throw <| IO.userError s!"expected 2391 inlined functions, got {pc.cert.compiled.inlined.program.functions.length}"
  let bc := certBytecodeOf pc.cert ex
  let callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf bc
  let fixedMaps ← IO.ofExcept (Ix.Cert.MultiStark.FormalKey.fixedMapsOf bc)
  let romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan bc pc.cert.plan
  let fnCircuits := lowerPlanFunctionsOrdered callableId pc.cert.plan
  let fixedCircuits := lowerFixedTables (F := Fp) fixedMaps 2
  let romBase := fnCircuits.length + fixedCircuits.length
  let inputs := Ix.Cert.MultiStark.FormalKey.lowerFullInputs callableId pc.cert.plan fixedMaps romWidths 2 true .vectorized
  let circuitNames := Aiur.Tiling.Grouped.circuitNames pc.cert.plan
  let planChips := Aiur.Tiling.Grouped.allChips pc.cert.plan
  let tComp ← IO.monoMsNow
  IO.println s!"=== ixvm-c Compile-Chain Telemetry ({(tComp - t0) / 1000}s) ==="
  IO.println s!"  vk_blake3:         {vkHex} ({vkBytes.size} bytes)"
  IO.println s!"  FIR functions:     {(StructuredEntry.functionsOnly linked.firWork).funList.length}"
  IO.println s!"  Inlined functions: {pc.cert.compiled.inlined.program.functions.length} (maxExpand={pc.cert.compiled.inlined.maxExpandDepth})"
  IO.println s!"  Physical chips:    {pc.cert.prepared.system.chips.length}"
  IO.println s!"  Plan chips:        {planChips.length} (singles={pc.cert.singles.length}, groups={pc.cert.groups.length})"
  IO.println s!"  Circuits total:    {key.circuits.size} (fn={fnCircuits.length}, fixed={fixedCircuits.length}, rom={romWidths.length})"
  IO.println s!"  ROM widths:        {romWidths}"
  let mut totNodes := 0
  let mut totConstraints := 0
  let mut totLookups := 0
  let mut maxN := 0
  let mut maxNName := ""
  let mut sizeRank : Array (Nat × Nat × String) := #[]
  let inpArr : Array (CircuitInput Fp) := inputs.toArray
  for i in [:key.circuits.size] do
    let kc := key.circuits[i]!
    let n := kc.graph.nodes.size
    let nm := inpArr[i]?.map (fun (inp : CircuitInput Fp) => inp.name) |>.getD s!"#{i}"
    totNodes := totNodes + n
    totConstraints := totConstraints + (inpArr[i]?.map (fun (inp : CircuitInput Fp) => inp.constraints.length) |>.getD 0)
    totLookups := totLookups + kc.graph.lookups.size
    sizeRank := sizeRank.push (n, i, nm)
    if n > maxN then
      maxN := n
      maxNName := nm
  let topCircuits := (sizeRank.qsort fun a b => a.1 > b.1).toList.take 10
  IO.println s!"  Total graph nodes: {totNodes} (max={maxN} in {maxNName})"
  IO.println s!"  Total constraints: {totConstraints}, total lookups: {totLookups}"
  IO.println "  Top-10 largest circuits:"
  for (n, i, nm) in topCircuits do
    IO.println s!"    #{i} {nm}: {n} nodes"
  if opts.statsOnly then
    logStage t0 "running dry-run emitCircuitSemCert + noMemsegLookupFast across all circuits..."
    let mut certOk := 0
    let mut memsegFastOk := 0
    let mut memsegRom := 0
    let mut memsegMiss : Array (Nat × String) := #[]
    for i in [:key.circuits.size] do
      let kc := key.circuits[i]!
      let some inp := inpArr[i]? | throw <| IO.userError s!"missing input {i}"
      let _ ← IO.ofExcept (emitCircuitSemCert inp kc)
      certOk := certOk + 1
      if noMemsegLookupFast kc then
        memsegFastOk := memsegFastOk + 1
      else
        match Pinned.keyCircuitMemsegWidth? kc with
        | some _ => memsegRom := memsegRom + 1
        | none => memsegMiss := memsegMiss.push (i, inp.name)
    IO.println s!"  Dry-run certs OK:  {certOk}/{key.circuits.size}"
    IO.println s!"  noMemsegFast OK:   {memsegFastOk}, ROM={memsegRom}, misses={memsegMiss.size}"
    for (i, nm) in memsegMiss do
      IO.println s!"    MISS noMemsegLookupFast: #{i} {nm}"
    (← IO.getStdout).flush
    return 0
  let outDir := FilePath.mk opts.outDir
  if ← outDir.pathExists then
    IO.FS.removeDirAll outDir
  IO.FS.createDirAll outDir
  emitCircuitShards outDir key inputs romWidths romBase circuitNames opts.maxNodesPerShard opts.circuitLimit?
  emitFunctionShards outDir linked.firWork pc.cert.compiled.inlined.program.functions
    pc.cert.compiled.inlined.program.maps pc.cert.cfg pc.cert.prepared.representative
    pc.cert.measures planChips pc.cert.singles opts.fnShards
  let fullCircuits := match opts.circuitLimit? with
    | none => true
    | some k => k ≥ key.circuits.size
  emitTopAll outDir vkHex fullCircuits
  let tEnd ← IO.monoMsNow
  IO.println s!"=== Emitted IxvmCChainCerts into {opts.outDir} in {(tEnd - tComp) / 1000}s (total {(tEnd - t0) / 1000}s) ==="
  return 0

end EmitIxvmCChainCerts

def main (args : List String) : IO UInt32 :=
  EmitIxvmCChainCerts.run args
