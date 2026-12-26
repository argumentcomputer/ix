import Std.Data.HashMap
import Std.Data.HashSet

/-! # Hard CI TCB-Disjointness Gate (`Scripts/CheckTcbDisjointness.lean`)

Enforces machine-checked static import-graph disjointness between the two independent
IxVM trusted computing bases:

* **IxVM-A** (Aiur-authored program & its standalone refinement proof: `IxVM/` and
  `IxVMRefinement/`, kept in-place as an independent non-circular compiler bootstrapper);
* **IxVM-C** (compiled Lean→IxCC→Aiur program, Release 0.5.0 default: `IxCC/`,
  `IxCCAiur/IxCCAiur/`, `IxCCAiur/IxCCAiur/Compression/`, `IxCCAiur/IxCCAiur/Examples/`); and
* **CLI / Verify** (`Ix/Cli/`) and neutral **`Aiur/`** library primitives.

Enforced fences:
* **Fence 0 (Neutral `Aiur` Library):** Every `.lean` under `Aiur/` has **0 direct and
  0 transitive** imports of `IxVM*`, `IxVMRefinement*`, or `IxCC*`.
* **Fence 1 (Forward TCB Disjointness):** Every `.lean` under `IxVM/` and `IxVMRefinement/`
  has **0 direct and 0 transitive** imports of `IxCC*` or `IxCCAiur*`.
* **Fence 2 (Reverse TCB Disjointness):**
  - Every `.lean` under `IxCC/` and `IxCCAiur/IxCCAiur/Examples/` has **0 direct and 0 transitive**
    imports of `IxVM*` or `IxVMRefinement*`.
  - Every `.lean` under `IxCCAiur/IxCCAiur/` (excluding `Compression/` and `Examples/`, plus
    `IxCCAiur/IxCCAiur.lean`) has **0 direct**
    imports of `IxVM*`, `IxVMRefinement*`, or `IxVM-A` endpoints, and **0 transitive** imports
    outside the exact ratcheted external boundary list (with core compiled-IxVM & compression
    modules explicitly pinned to **0/0**).
  - Every `.lean` under `IxCCAiur/IxCCAiur/Compression/` has **0 direct** imports of `IxVM*`,
    `IxVMRefinement.Endpoint.*`, `Ix.Cert.IxVMBridge.EndToEnd`, `Ix.Cert.Aggr.IxVMAAggregateSpec`,
    or `Ix.Cert.Aggr.HandwrittenConditionalShardBridge`; **0 transitive** imports of
    `IxVMRefinement.Endpoint.ConditionalShards`, `Ix.Cert.Aggr.IxVMAAggregateSpec`, or
    `Ix.Cert.Aggr.HandwrittenConditionalShardBridge`; **0/0** for
    `IxCCAiur.Compression.AggregateSpec`; and zero new direct `IxVMRefinement*` stdlib edges
    outside the exact tight ratchet list.
  - **Fence 2e (`IxCCAiurNative/` isolation):** Every `.lean` under `IxCCAiurNative/` has
    **0 direct and 0 transitive** imports of `IxVM*`, `IxVM_A*`, `IxVMRefinement*`,
    `IxVM_A_Refinement*`, or root `Ix` / `Ix.*` (preventing any Lake package cycle or
    cross-TCB leak).
* **Fence 3 (CLI / Verify Isolation):** Every `.lean` under `Ix/Cli/` has **0 direct and
  0 transitive** imports of `IxVM*` or `IxVMRefinement*`.
* **Planted-edge self-test:** Runs automatically on every invocation (and standalone via
  `--self-test`), verifying that synthetic forward, reverse, CLI, and `Aiur` cross-TCB
  edges are all rejected.

Usage:
  `lean --run Scripts/CheckTcbDisjointness.lean [--self-test]`
-/

set_option autoImplicit false

namespace CheckTcbDisjointness

/-- Adjacency map from Lean module name to its direct imported module names. -/
abbrev ImportGraph := Std.HashMap String (Array String)

/-- Top-level module prefixes belonging to this repository. -/
def projectRoots : List String :=
  ["Ix", "IxCK", "Aiur", "IxVM_A", "MultiStark", "IxVM_A_Refinement",
   "Models", "IxSetTheoryModel", "IxKernelBridge",
   "IxCC", "IxCCTests", "IxCCGrounding", "IxCCCorrect", "IxCCTranslate", "IxMP", "IxCCAiur",
   "IxCCAiurNative",
   "Tests"]

/-- Nested workspace packages whose `M.X` modules live under `M/M/X.lean`. -/
def nestedPackageRoots : List String :=
  ["Aiur", "IxVM_A", "MultiStark", "IxCC"]

/-- Whether a Lean module name belongs to this repository. -/
def isProjectModule (modName : String) : Bool :=
  let head := (modName.splitOn ".").headD ""
  projectRoots.contains head

/-- Convert a project Lean module name (`A.B.C`) to its repository-relative `.lean` path. -/
def moduleToSourcePath (modName : String) : String :=
  let parts := modName.splitOn "."
  let rel := "/".intercalate parts ++ ".lean"
  match parts with
  | "IxSetTheoryModel" :: _ => "Models/SetTheory/" ++ rel
  | "IxKernelBridge" :: _ => "Models/KernelBridge/" ++ rel
  | "IxCCTests" :: _ | "IxCCGrounding" :: _ | "IxCCCorrect" :: _ | "IxCCTranslate" :: _ | "IxMP" :: _ =>
    "IxCC/" ++ rel
  | "IxCCAiur" :: _ => "IxCCAiur/" ++ rel
  | "IxCCAiurNative" :: "Tests" :: rest => "IxCCAiurNative/Tests/" ++ "/".intercalate rest ++ ".lean"
  | "IxCCAiurNative" :: _ => "IxCCAiurNative/" ++ rel
  | root :: _ =>
    if nestedPackageRoots.contains root then root ++ "/" ++ rel else rel
  | [] => rel

/-- Normalize a repository-relative path by stripping a leading `./` if present. -/
def normalizeRelPath (raw : String) : String :=
  if raw.startsWith "./" then String.ofList (raw.toList.drop 2) else raw

/-- Convert a repository-relative `.lean` path to its Lean module name, or `none` if it is
not a Lean library/source module (e.g. `lakefile.lean`). -/
def sourcePathToModule (rawPath : String) : Option String :=
  let rel := normalizeRelPath rawPath
  if !rel.endsWith ".lean" then none
  else if rel == "lakefile.lean" || rel.endsWith "/lakefile.lean" then none
  else
    let stem := String.ofList (rel.toList.take (rel.length - 5))
    let parts := stem.splitOn "/"
    let modParts :=
      match parts with
      | "Models" :: "SetTheory" :: rest => rest
      | "Models" :: "KernelBridge" :: rest => rest
      | "IxCC" :: rest => rest
      | "Aiur" :: "Aiur" :: rest => "Aiur" :: rest
      | "IxVM_A" :: "IxVM_A" :: rest => "IxVM_A" :: rest
      | "MultiStark" :: "MultiStark" :: rest => "MultiStark" :: rest
      | "IxCCAiur" :: "IxCCAiur" :: rest => "IxCCAiur" :: rest
      | "IxCCAiurNative" :: "IxCCAiurNative" :: rest => "IxCCAiurNative" :: rest
      | "IxCCAiurNative" :: "Tests" :: rest => "IxCCAiurNative" :: "Tests" :: rest
      | _ => parts
    if modParts.isEmpty then none else some (".".intercalate modParts)

/-- Extract all imported module names from a Lean source file's header (handling nested block
comments `/- ... -/`, line comments `-- ...`, `module`, `prelude`, `public`/`private`/`meta`,
`import all`, guillemet-escaped identifiers `«...»`, and multiple imports per line). Stops at
the first non-header token. -/
def parseLeanImports (src : String) : Array String := Id.run do
  let bs := src.toUTF8
  let n := bs.size
  let isSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
  let mut i := 0
  let mut imports : Array String := #[]
  let mut expectMod := false
  while i < n do
    let b := bs[i]!
    if isSpace b then
      i := i + 1
    else if b == 47 && i + 1 < n && bs[i + 1]! == 45 then
      let mut depth := 1
      i := i + 2
      while i < n && depth > 0 do
        if bs[i]! == 47 && i + 1 < n && bs[i + 1]! == 45 then
          depth := depth + 1; i := i + 2
        else if bs[i]! == 45 && i + 1 < n && bs[i + 1]! == 47 then
          depth := depth - 1; i := i + 2
        else
          i := i + 1
    else if b == 45 && i + 1 < n && bs[i + 1]! == 45 then
      i := i + 2
      while i < n && bs[i]! != 10 do i := i + 1
    else
      let start := i
      while i < n do
        let c := bs[i]!
        if isSpace c then break
        if c == 47 && i + 1 < n && bs[i + 1]! == 45 then break
        if c == 45 && i + 1 < n && bs[i + 1]! == 45 then break
        i := i + 1
      let tok := String.fromUTF8! (bs.extract start i)
      if expectMod then
        if tok == "all" then
          continue
        let clean := (tok.replace "«" "").replace "»" ""
        imports := imports.push clean
        expectMod := false
      else if tok == "module" || tok == "prelude" || tok == "public" || tok == "private" || tok == "meta" then
        continue
      else if tok == "import" then
        expectMod := true
      else
        break
  return imports

/-- Whether `modName` belongs to the `IxVM-A` (`IxVM_A` / `IxVM_A_Refinement`) package trees. -/
def isIxVMA (modName : String) : Bool :=
  modName == "IxVM_A" || modName.startsWith "IxVM_A." ||
  modName == "IxVM_A_Refinement" || modName.startsWith "IxVM_A_Refinement."

/-- Whether `modName` belongs to `IxVM_A` (the program/tables/derive tree). -/
def isIxVMProgram (modName : String) : Bool :=
  modName == "IxVM_A" || modName.startsWith "IxVM_A."

/-- Whether `modName` belongs to the `IxCC*` / `IxCCAiur*` / `IxCCAiurNative*` / `IxMP*` compiler trees. -/
def isIxCC (modName : String) : Bool :=
  modName == "IxCC" || modName.startsWith "IxCC." ||
  modName == "IxCCAiur" || modName.startsWith "IxCCAiur." ||
  modName == "IxCCAiurNative" || modName.startsWith "IxCCAiurNative." ||
  modName == "IxCCCorrect" || modName.startsWith "IxCCCorrect." ||
  modName == "IxCCGrounding" || modName.startsWith "IxCCGrounding." ||
  modName == "IxCCTranslate" || modName.startsWith "IxCCTranslate." ||
  modName == "IxCCTests" || modName.startsWith "IxCCTests." ||
  modName == "IxMP" || modName.startsWith "IxMP."

/-- Whether `modName` belongs to the root `Ix` package (`Ix` or `Ix.*`). -/
def isRootIx (modName : String) : Bool :=
  modName == "Ix" || modName.startsWith "Ix."

/-- Whether `modName` is forbidden as a direct or transitive import of `IxCCAiurNative/`
(Fence 2e): any `IxVM*`, `IxVM_A*`, `IxVMRefinement*`, `IxVM_A_Refinement*`, or root `Ix` / `Ix.*`
module (preventing both cross-TCB leaks and Lake package cycles). -/
def isForbiddenForIxCCAiurNative (modName : String) : Bool :=
  isIxVMA modName ||
  modName == "IxVM" || modName.startsWith "IxVM." ||
  modName == "IxVMRefinement" || modName.startsWith "IxVMRefinement." ||
  isRootIx modName

/-- Whether `modName` is an `IxVM-A` endpoint/bridge module forbidden as a direct import
from `IxCCAiur/`. -/
def isIxVMAEndpoint (modName : String) : Bool :=
  modName.startsWith "IxVM_A_Refinement.Endpoint." ||
  modName == "Ix.Cert.IxVMBridge.EndToEnd" ||
  modName == "Ix.Cert.Aggr.IxVMAAggregateSpec" ||
  modName == "Ix.Cert.Aggr.IxVMAConditionalShardBridge"

/-- `IxVM-A` endpoint modules forbidden even transitively anywhere under `IxCCAiur/`. -/
def isBannedConditionalOrSplitEndpoint (modName : String) : Bool :=
  modName == "IxVM_A_Refinement.Endpoint.ConditionalShards" ||
  modName == "Ix.Cert.Aggr.IxVMAAggregateSpec" ||
  modName == "Ix.Cert.Aggr.IxVMAConditionalShardBridge"

/-- BFS from `start` over `graph`, returning the shortest witness path `#[start, ..., target]`
with `pred target = true` (requiring at least one import step). -/
def findWitnessPath (graph : ImportGraph) (start : String) (pred : String → Bool) :
    Option (Array String) := Id.run do
  let mut parent : Std.HashMap String String := {}
  parent := parent.insert start ""
  let mut queue : Array String := #[start]
  let mut head := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    for nxt in graph.getD cur #[] do
      if parent.contains nxt then continue
      parent := parent.insert nxt cur
      if pred nxt then
        let mut rev : Array String := #[nxt]
        let mut back := cur
        let mut fuel := queue.size + 1
        while fuel > 0 && !back.isEmpty do
          rev := rev.push back
          back := parent.getD back ""
          fuel := fuel - 1
        return some rev.reverse
      queue := queue.push nxt
  return none

/-- BFS from `start` over non-`IxVM-A` modules, returning the shortest witness path
`#[start, ..., u, v]` where `!isIxVMA u`, `isIxVMA v`, and `!allowedEdge u v`.
Stops at `IxVM-A` entry nodes (without expanding `IxVM/`'s own internal imports), so any newly
introduced transitive crossing into `IxVM.Source`, `IxVM.Source.*`, `IxVMRefinement.Endpoint.*`,
or any unratcheted `IxVM*`/`IxVMRefinement*` module is rejected across ALL of `IxCCAiur/`. -/
def findForbiddenBoundaryCrossing (graph : ImportGraph) (start : String)
    (allowedEdge : String → String → Bool) : Option (Array String) := Id.run do
  let mut parent : Std.HashMap String String := {}
  parent := parent.insert start ""
  let mut queue : Array String := #[start]
  let mut head := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    if isIxVMA cur then continue
    for nxt in graph.getD cur #[] do
      if isIxVMA nxt then
        if !allowedEdge cur nxt then
          let mut rev : Array String := #[nxt, cur]
          let mut back := parent.getD cur ""
          let mut fuel := queue.size + 1
          while fuel > 0 && !back.isEmpty do
            rev := rev.push back
            back := parent.getD back ""
            fuel := fuel - 1
          return some rev.reverse
      else if !parent.contains nxt then
        parent := parent.insert nxt cur
        queue := queue.push nxt
  return none

/-- Format a witness import chain as `A -> B -> C`. -/
def formatPath (p : Array String) : String :=
  " -> ".intercalate p.toList

/-- Exact ratchet allowlist for the 9 remaining direct `IxVMRefinement.{Lib,Nat}.*` stdlib
world-transfer edges in `IxCCAiur/IxCCAiur/Compression/Refine/`. Zero new direct `IxVM*` or
`IxVMRefinement*` imports may ever be added anywhere in `IxCCAiur/`. -/
def allowedCompressionDirectStdlibEdges : Array (String × String) := #[
  ("IxCCAiur.Compression.Refine.Aggr.ShapesRead", "IxVM_A_Refinement.Lib.Words"),
  ("IxCCAiur.Compression.Refine.Aggr.ShapesRep", "IxVM_A_Refinement.Lib.Bytes"),
  ("IxCCAiur.Compression.Refine.Mmcs.Lib", "IxVM_A_Refinement.Lib.Words"),
  ("IxCCAiur.Compression.Refine.Pcs.OpenLib", "IxVM_A_Refinement.Lib.Words"),
  ("IxCCAiur.Compression.Refine.StarkVerifier.BoundsLib", "IxVM_A_Refinement.Lib.Words"),
  ("IxCCAiur.Compression.Refine.StarkVerifier.BoundsLib", "IxVM_A_Refinement.Lib.WordSub"),
  ("IxCCAiur.Compression.Refine.StarkVerifier.BoundsLib", "IxVM_A_Refinement.Lib.WordHints"),
  ("IxCCAiur.Compression.Refine.StarkVerifier.BoundsLib", "IxVM_A_Refinement.Nat.WordMul"),
  ("IxCCAiur.Compression.Refine.Transcript.Bits", "IxVM_A_Refinement.Lib.Words")
]

/-- Exact audited first-entry boundary edges `(u, v)` (`!isIxVMA u ∧ isIxVMA v`) reachable
transitively from `allowedIxCCAiurTransitiveBoundary` in `IxCCAiur/IxCCAiur/**`.
Contains zero `IxVM_A.Source*` and zero `IxVM_A_Refinement.Endpoint.*` targets. -/
def allowedCoreExternalBoundaryEdges : Array (String × String) := #[
  ("Ix.Cert.IxVMBridge.Final", "IxVM_A.CompiledCert"),
  ("Ix.Cert.MultiStark.IxVMKey", "IxVM_A.CompiledCert"),
  ("Ix.Cert.MultiStarkSource.Blake3", "IxVM_A_Refinement.Ingress.Blake3"),
  ("Ix.Cert.MultiStarkSource.RowsModel", "IxVM_A_Refinement.Ingress.Compress"),
  ("Ix.Cert.MultiStarkSource.Source", "IxVM_A.Static"),
  ("Ix.IxVM_A.Refinement.Deserialize.Base", "IxVM_A.Mirrors.Deserialize"),
  ("Ix.IxVM_A.Refinement.KernelLevels", "IxVM_A.Mirrors.KernelLevels"),
  ("Ix.IxVM_A.Refinement.Statement", "IxVM_A"),
  ("Ix.IxVM_A.Refinement.TagN", "IxVM_A.Mirrors.TagN")
]

/-- Exact audited first-entry boundary edges `(u, v)` (`!isIxVMA u ∧ isIxVMA v`) reachable
transitively from `IxCCAiur/IxCCAiur/Compression/**`: the 9 direct stdlib edges, the 10 external
`Ix.Cert.*`/`Ix.IxVM_A.Refinement.*` boundary edges, and the single audited legacy bridge edge
`Ix.Cert.IxVMBridge.EndToEnd -> IxVM_A_Refinement.Endpoint.ComposedResidual`. Contains zero
`IxVM_A.Source*` targets. -/
def allowedCompressionBoundaryEdges : Array (String × String) :=
  allowedCompressionDirectStdlibEdges ++ allowedCoreExternalBoundaryEdges ++ #[
    ("Ix.Cert.MultiStarkSource.FriFold", "IxVM_A_Refinement.Ingress.Stream"),
    ("Ix.Cert.IxVMBridge.EndToEnd", "IxVM_A_Refinement.Endpoint.ComposedResidual")
  ]

/-- Exact ratchet allowlist for `IxCCAiur/IxCCAiur/**` modules that currently reach `IxVM*`
exclusively transitively via unowned external boundary modules
(`Ix.Cert.ProgramBridge.* -> Ix.Cert.IxVMBridge.Final -> IxVM.CompiledCert` or
`IxCCAiur.Compression.Refine.SysDes.Lib -> Ix.Cert.MultiStarkSource.Blake3`).
Zero direct `IxVM*`/`IxVMRefinement*` imports are allowed in `IxCCAiur/IxCCAiur/**`, and zero
additional modules may ever enter this transitive set. -/
def allowedIxCCAiurTransitiveBoundary : Array String := #[
  "IxCCAiur",
  "IxCCAiur.AggrEnvelopeObjReturn",
  "IxCCAiur.Audit",
  "IxCCAiur.BigNatBoundChain",
  "IxCCAiur.BigNatGlAddProof",
  "IxCCAiur.CertifiedPassChain",
  "IxCCAiur.ClosureManifest",
  "IxCCAiur.CompiledEndToEnd",
  "IxCCAiur.CompiledPackageBinding",
  "IxCCAiur.Frontend.CompiledEndToEnd",
  "IxCCAiur.IxVM.CompiledChain",
  "IxCCAiur.IxVM.CompiledDriverBridge",
  "IxCCAiur.IxVM.CompiledEndToEnd",
  "IxCCAiur.IxVM.CompiledVerifyBridge"
]

/-- Modules explicitly pinned to 0 direct AND 0 transitive `IxVM*`/`IxVMRefinement*` imports. -/
def pinnedCleanModules : Array String := #[
  "Ix.Cert.IxVMBridge.Digest",
  "Ix.Cert.IxVMBridge.ClaimsBytes",
  "Ix.Cert.MultiStarkSource.Elab",
  "Ix.Cert.MultiStarkSource.Program",
  "Ix.Cert.MultiStarkSource.RecursionProgram",
  "IxCCAiur.CompiledSourceLink",
  "IxCCAiur.CompiledSpecializedAggr",
  "IxCCAiur.IxVM.PureVerify",
  "IxCCAiur.IxVM.Soundness",
  "IxCCAiur.IxVM.VerifySemantics",
  "IxCCAiur.IxVM.ConsistencyCorollary",
  "IxCCAiur.IxVM.ConditionalSound",
  "IxCCAiur.IxVM.PartitionGlue",
  "IxCCAiur.IxVM.AxiomsTreeSemantics",
  "IxCCAiur.IxVMCertChain",
  "IxCCAiur.CertifiedBuild",
  "IxCCAiur.Compression.AggregateSpec"
]

/-- Partition of modules by fenced directory group. -/
structure FencedSets where
  aiurMods : Array String
  ixvmAMods : Array String
  ixccMods : Array String
  ixccAiurCoreMods : Array String
  compressionMods : Array String
  examplesMods : Array String
  ixccAiurNativeMods : Array String := #[]
  cliMods : Array String

/-- Pure checker evaluating Fences 0, 1, 2, and 3 over an in-memory `ImportGraph`.
Returns the array of human-readable violation messages (empty iff all fences pass). -/
def checkFences (graph : ImportGraph) (sets : FencedSets)
    (checkPinned : Bool := true) : Array String := Id.run do
  let mut errs : Array String := #[]

  -- Fence 0: Aiur/** -> 0 direct/transitive IxVM* or IxCC*
  for m in sets.aiurMods do
    if let some p := findWitnessPath graph m (fun t => isIxVMA t || isIxCC t) then
      errs := errs.push s!"[Fence 0: Aiur neutrality] {m} reaches forbidden TCB module: {formatPath p}"

  -- Fence 1 (Forward TCB Disjointness): IxVM/** and IxVMRefinement/** -> 0 direct/transitive IxCC*
  for m in sets.ixvmAMods do
    if let some p := findWitnessPath graph m isIxCC then
      errs := errs.push s!"[Fence 1: Forward TCB disjointness] {m} reaches IxCC*: {formatPath p}"

  -- Fence 2a: IxCC/** -> 0 direct/transitive IxVM* / IxVMRefinement*
  for m in sets.ixccMods do
    if let some p := findWitnessPath graph m isIxVMA then
      errs := errs.push s!"[Fence 2a: IxCC isolation] {m} reaches IxVM-A: {formatPath p}"

  -- Fence 2b: IxCCAiur/IxCCAiur/Examples/** -> 0 direct/transitive IxVM* / IxVMRefinement*
  for m in sets.examplesMods do
    if let some p := findWitnessPath graph m isIxVMA then
      errs := errs.push s!"[Fence 2b: IxCCAiur/Examples isolation] {m} reaches IxVM-A: {formatPath p}"

  -- Fence 2c: IxCCAiur/IxCCAiur/** -> 0 direct IxVM*/IxVMRefinement*/endpoint,
  --           0 transitive IxVM-A endpoints (including ALL IxVMRefinement.Endpoint.*),
  --           0 transitive unratcheted IxVM-A boundary crossings (forbidding IxVM.Source* and
  --           every unratcheted IxVM*/IxVMRefinement* target even for the 14 boundary modules),
  --           and 0/0 transitive IxVM-A outside `allowedIxCCAiurTransitiveBoundary`.
  for m in sets.ixccAiurCoreMods do
    for imp in graph.getD m #[] do
      if isIxVMA imp || isIxVMAEndpoint imp then
        errs := errs.push s!"[Fence 2c: Reverse direct edge] {m} directly imports IxVM-A module {imp}"
    if let some p := findWitnessPath graph m isIxVMAEndpoint then
      errs := errs.push s!"[Fence 2c: Banned IxVM-A endpoint] {m} reaches {formatPath p}"
    if allowedIxCCAiurTransitiveBoundary.contains m then
      if let some p := findForbiddenBoundaryCrossing graph m (fun u v =>
          allowedCoreExternalBoundaryEdges.contains (u, v)) then
        errs := errs.push s!"[Fence 2c: Unratcheted IxVM-A boundary crossing] {m} reaches {formatPath p}"
    else
      if let some p := findWitnessPath graph m isIxVMA then
        errs := errs.push s!"[Fence 2c: Reverse transitive leak] {m} reaches IxVM-A: {formatPath p}"

  -- Fence 2d: IxCCAiur/IxCCAiur/Compression/** -> 0 direct IxVM.* or IxVM-A endpoints,
  --           0 transitive banned conditional/split endpoints,
  --           direct IxVMRefinement* strictly contained in `allowedCompressionDirectStdlibEdges`,
  --           and all transitive IxVM-A boundary crossings strictly contained in
  --           `allowedCompressionBoundaryEdges` (forbidding IxVM.Source* and any new
  --           IxVMRefinement.Endpoint.* / IxVM* target).
  for m in sets.compressionMods do
    for imp in graph.getD m #[] do
      if isIxVMProgram imp || isIxVMAEndpoint imp then
        errs := errs.push s!"[Fence 2d: Compression direct IxVM-A edge] {m} directly imports {imp}"
      else if isIxVMA imp then
        unless allowedCompressionDirectStdlibEdges.contains (m, imp) do
          errs := errs.push s!"[Fence 2d: Unratcheted Compression direct edge] {m} directly imports {imp}"
    if let some p := findWitnessPath graph m isBannedConditionalOrSplitEndpoint then
      errs := errs.push s!"[Fence 2d: Banned IxVM-A endpoint] {m} reaches {formatPath p}"
    if let some p := findForbiddenBoundaryCrossing graph m (fun u v =>
        allowedCompressionBoundaryEdges.contains (u, v)) then
      errs := errs.push s!"[Fence 2d: Unratcheted Compression IxVM-A boundary crossing] {m} reaches {formatPath p}"

  -- Fence 2e: IxCCAiurNative/** -> 0 direct/transitive IxVM*, IxVM_A*, IxVMRefinement*, or root Ix.*
  for m in sets.ixccAiurNativeMods do
    if let some p := findWitnessPath graph m isForbiddenForIxCCAiurNative then
      errs := errs.push s!"[Fence 2e: IxCCAiurNative isolation] {m} reaches forbidden module: {formatPath p}"

  -- Pinned 0/0 clean modules (when checking the real repo graph)
  if checkPinned then
    for m in pinnedCleanModules do
      if let some p := findWitnessPath graph m isIxVMA then
        errs := errs.push s!"[Fence 2: Pinned 0/0 clean module regressed] {m} reaches IxVM-A: {formatPath p}"

  -- Fence 3 (CLI / Verify Isolation): Ix/Cli/** -> 0 direct/transitive IxVM* / IxVMRefinement*
  for m in sets.cliMods do
    if let some p := findWitnessPath graph m isIxVMA then
      errs := errs.push s!"[Fence 3: CLI/Verify isolation] {m} reaches IxVM-A: {formatPath p}"

  return errs

/-- Walk a directory (skipping `.lake`, `.git`, `target`) and return sorted unique module names
for all `.lean` source files inside it. -/
def collectModulesUnder (root : String) : IO (Array String) := do
  let fp := System.FilePath.mk root
  if !(← fp.pathExists) then return #[]
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for path in ← System.FilePath.walkDir fp (fun p =>
      pure (!([".lake", "target", ".git"].contains (p.fileName.getD "")))) do
    if path.extension == some "lean" then
      if let some modName := sourcePathToModule path.toString then
        unless seen.contains modName do
          seen := seen.insert modName
          out := out.push modName
  return out.qsort (· < ·)

/-- Build the `ImportGraph` for all `seedModules` and their full transitive project closure. -/
def buildGraph (seedModules : Array String) : IO ImportGraph := do
  let mut graph : ImportGraph := {}
  let mut visited : Std.HashSet String := {}
  let mut todo : Array String := seedModules
  while h : todo.size > 0 do
    let modName := todo.back
    todo := todo.pop
    if visited.contains modName || !isProjectModule modName then continue
    visited := visited.insert modName
    let p := moduleToSourcePath modName
    if ← (System.FilePath.mk p).pathExists then
      let src ← IO.FS.readFile p
      let imps := (parseLeanImports src).filter isProjectModule
      graph := graph.insert modName imps
      for imp in imps do
        if !visited.contains imp then
          todo := todo.push imp
    else
      throw <| IO.userError s!"[tcb-disjointness] unresolved project module `{modName}` (expected source file `{p}`)"
  return graph

/-- Self-tests: parser, path mapping, clean graph pass, and planted forward/reverse/CLI/Aiur
violation rejections. -/
def selfCheck : IO Unit := do
  -- 1. Parser self-test (including `prelude` and `«»` guillemet stripping)
  let sampleSrc :=
    "module\n" ++
    "prelude\n" ++
    "/- nested /- comment with import Fake.A -/ -/\n" ++
    "-- import Fake.B\n" ++
    "public import Ix.Cert.IxVMBridge.Digest\n" ++
    "import all Aiur.Library.U8.StaticTables\n" ++
    "private import «IxCCAiur».«IxVM».PureVerify\n" ++
    "set_option autoImplicit false\n" ++
    "import Fake.AfterBody\n"
  let parsed := parseLeanImports sampleSrc
  unless parsed == #["Ix.Cert.IxVMBridge.Digest", "Aiur.Library.U8.StaticTables", "IxCCAiur.IxVM.PureVerify"] do
    throw <| IO.userError s!"self-test failed: parseLeanImports got {parsed.toList}"

  -- 2. Path mapping self-test
  unless sourcePathToModule "IxVM_A/IxVM_A.lean" == some "IxVM_A" do
    throw <| IO.userError "self-test failed: IxVM_A/IxVM_A.lean"
  unless sourcePathToModule "IxVM_A/IxVM_A/Source.lean" == some "IxVM_A.Source" do
    throw <| IO.userError "self-test failed: IxVM_A/IxVM_A/Source.lean"
  unless sourcePathToModule "IxVM_A/lakefile.lean" == none do
    throw <| IO.userError "self-test failed: lakefile.lean must be skipped"
  unless sourcePathToModule "IxCCAiur/IxCCAiur.lean" == some "IxCCAiur" do
    throw <| IO.userError "self-test failed: IxCCAiur/IxCCAiur.lean"
  unless sourcePathToModule "IxCCAiur/IxCCAiur/IxVM/PureVerify.lean" == some "IxCCAiur.IxVM.PureVerify" do
    throw <| IO.userError "self-test failed: IxCCAiur/IxCCAiur/IxVM/PureVerify.lean"
  unless sourcePathToModule "IxCCAiur/IxCCAiur/Compression/AggregateSpec.lean" == some "IxCCAiur.Compression.AggregateSpec" do
    throw <| IO.userError "self-test failed: AggregateSpec.lean"
  unless sourcePathToModule "Ix/Cli/VerifyCmd.lean" == some "Ix.Cli.VerifyCmd" do
    throw <| IO.userError "self-test failed: Ix/Cli/VerifyCmd.lean"
  unless sourcePathToModule "IxCCAiurNative/IxCCAiurNative.lean" == some "IxCCAiurNative" do
    throw <| IO.userError "self-test failed: IxCCAiurNative/IxCCAiurNative.lean"
  unless sourcePathToModule "IxCCAiurNative/IxCCAiurNative/ElfEmit.lean" == some "IxCCAiurNative.ElfEmit" do
    throw <| IO.userError "self-test failed: IxCCAiurNative/IxCCAiurNative/ElfEmit.lean"
  unless sourcePathToModule "IxCCAiurNative/Tests/NativeExecTests.lean" == some "IxCCAiurNative.Tests.NativeExecTests" do
    throw <| IO.userError "self-test failed: IxCCAiurNative/Tests/NativeExecTests.lean"
  unless moduleToSourcePath "IxCCAiurNative" == "IxCCAiurNative/IxCCAiurNative.lean" do
    throw <| IO.userError "self-test failed: moduleToSourcePath IxCCAiurNative"
  unless moduleToSourcePath "IxCCAiurNative.ElfEmit" == "IxCCAiurNative/IxCCAiurNative/ElfEmit.lean" do
    throw <| IO.userError "self-test failed: moduleToSourcePath IxCCAiurNative.ElfEmit"
  unless moduleToSourcePath "IxCCAiurNative.Tests.NativeExecTests" == "IxCCAiurNative/Tests/NativeExecTests.lean" do
    throw <| IO.userError "self-test failed: moduleToSourcePath IxCCAiurNative.Tests.NativeExecTests"

  -- 3. Synthetic clean graph must pass all fences
  let baseSets : FencedSets := {
    aiurMods := #["Aiur.Library.U8.StaticTables"],
    ixvmAMods := #["IxVM_A.Planted", "IxVM_A_Refinement.Planted"],
    ixccMods := #["IxCC.Planted"],
    ixccAiurCoreMods := #["IxCCAiur.Planted"],
    compressionMods := #["IxCCAiur.Compression.Planted"],
    examplesMods := #["IxCCAiur.Examples.Planted"],
    ixccAiurNativeMods := #["IxCCAiurNative.Planted"],
    cliMods := #["Ix.Cli.Planted"]
  }
  let mut cleanGraph : ImportGraph := {}
  cleanGraph := cleanGraph.insert "Aiur.Library.U8.StaticTables" #[]
  cleanGraph := cleanGraph.insert "IxVM_A.Planted" #["Aiur.Library.U8.StaticTables"]
  cleanGraph := cleanGraph.insert "IxVM_A_Refinement.Planted" #["IxVM_A.Planted"]
  cleanGraph := cleanGraph.insert "IxCC.Planted" #[]
  cleanGraph := cleanGraph.insert "IxCCAiur.Planted" #["IxCC.Planted", "Aiur.Library.U8.StaticTables"]
  cleanGraph := cleanGraph.insert "IxCCAiur.Compression.Planted" #["IxCCAiur.Planted"]
  cleanGraph := cleanGraph.insert "IxCCAiur.Examples.Planted" #["IxCCAiur.Compression.Planted"]
  cleanGraph := cleanGraph.insert "IxCCAiurNative.Planted" #["IxCC.Planted", "Aiur.Library.U8.StaticTables"]
  cleanGraph := cleanGraph.insert "Ix.Cli.Planted" #["Ix.Cert.IxVMBridge.Digest"]
  cleanGraph := cleanGraph.insert "Ix.Cert.IxVMBridge.Digest" #["Aiur.Library.U8.StaticTables"]
  let cleanErrs := checkFences cleanGraph baseSets (checkPinned := false)
  unless cleanErrs.isEmpty do
    throw <| IO.userError s!"self-test failed: clean synthetic graph reported errors: {cleanErrs.toList}"

  -- 4. Planted forward edge (direct): IxVM_A.Planted -> IxCCAiur.IxVM.PureVerify
  let fwdDirect := cleanGraph.insert "IxVM_A.Planted" #["IxCCAiur.IxVM.PureVerify"]
  if (checkFences fwdDirect baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted direct forward edge (IxVM_A -> IxCCAiur) was not rejected"

  -- 5. Planted forward edge (transitive): IxVM_A_Refinement.Planted -> Ix.Helper -> IxCC.Fir
  let fwdTrans := (cleanGraph.insert "IxVM_A_Refinement.Planted" #["Ix.Helper"]).insert "Ix.Helper" #["IxCC.Fir"]
  if (checkFences fwdTrans baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted transitive forward edge (IxVM_A_Refinement -> IxCC) was not rejected"

  -- 6. Planted reverse edge (direct): IxCCAiur.Planted -> IxVM_A.Source
  let revDirect := cleanGraph.insert "IxCCAiur.Planted" #["IxVM_A.Source"]
  if (checkFences revDirect baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted direct reverse edge (IxCCAiur -> IxVM_A.Source) was not rejected"

  -- 7. Planted reverse edge (transitive): IxCCAiur.Planted -> Ix.Neutral -> IxVM_A.Source
  let revTrans := (cleanGraph.insert "IxCCAiur.Planted" #["Ix.Neutral"]).insert "Ix.Neutral" #["IxVM_A.Source"]
  if (checkFences revTrans baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted transitive reverse edge (IxCCAiur -> IxVM_A.Source) was not rejected"

  -- 8. Planted Compression endpoint edge: IxCCAiur.Compression.Planted -> IxVM_A_Refinement.Endpoint.ConditionalShards
  let compEndpt := cleanGraph.insert "IxCCAiur.Compression.Planted" #["IxVM_A_Refinement.Endpoint.ConditionalShards"]
  if (checkFences compEndpt baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted Compression endpoint edge was not rejected"

  -- 9. Planted CLI edge: Ix.Cli.Planted -> Ix.Helper -> IxVM_A.Source
  let cliLeak := (cleanGraph.insert "Ix.Cli.Planted" #["Ix.Helper"]).insert "Ix.Helper" #["IxVM_A.Source"]
  if (checkFences cliLeak baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted CLI -> IxVM_A edge was not rejected"

  -- 10. Planted Aiur neutrality edge: Aiur.Library.U8.StaticTables -> IxVM_A.Field
  let aiurLeak := cleanGraph.insert "Aiur.Library.U8.StaticTables" #["IxVM_A.Field"]
  if (checkFences aiurLeak baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted Aiur -> IxVM_A edge was not rejected"

  -- 11. Planted IxMP forward leak: IxVM_A.Planted -> IxMP.Planted
  let ixmpLeak := cleanGraph.insert "IxVM_A.Planted" #["IxMP.Planted"]
  if (checkFences ixmpLeak baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted IxVM_A -> IxMP edge was not rejected"

  -- 12. Planted transitive leaks from ratcheted Core module (`IxCCAiur.Audit`) and Compression:
  let ratchetedSets : FencedSets := {
    baseSets with
    ixccAiurCoreMods := #["IxCCAiur.Planted", "IxCCAiur.Audit"]
  }
  -- Positive control: `IxCCAiur.Audit` reaching `IxVM_A.CompiledCert` ONLY via the audited
  -- `Ix.Cert.IxVMBridge.Final -> IxVM_A.CompiledCert` edge must pass!
  let ratchetedClean :=
    ((cleanGraph.insert "IxCCAiur.Audit" #["Ix.Cert.IxVMBridge.Final"]).insert
      "Ix.Cert.IxVMBridge.Final" #["IxVM_A.CompiledCert"]).insert
      "IxVM_A.CompiledCert" #["IxVM_A.Source"]
  let ratchetedCleanErrs := checkFences ratchetedClean ratchetedSets (checkPinned := false)
  unless ratchetedCleanErrs.isEmpty do
    throw <| IO.userError s!"self-test failed: audited core boundary graph reported errors: {ratchetedCleanErrs.toList}"
  -- Negative control A: `IxCCAiur.Audit` reaching `IxVM_A.Source` through an unratcheted helper -> REJECTED!
  let coreSrcLeak :=
    (cleanGraph.insert "IxCCAiur.Audit" #["Ix.NewHelper"]).insert "Ix.NewHelper" #["IxVM_A.Source"]
  if (checkFences coreSrcLeak ratchetedSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted Core ratcheted -> IxVM_A.Source leak was not rejected"
  -- Negative control B: `IxCCAiur.Audit` reaching `IxVM_A_Refinement.Endpoint.ComposedResidual` -> REJECTED!
  let coreEpLeak :=
    (cleanGraph.insert "IxCCAiur.Audit" #["Ix.NewHelper"]).insert
      "Ix.NewHelper" #["IxVM_A_Refinement.Endpoint.ComposedResidual"]
  if (checkFences coreEpLeak ratchetedSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted Core ratcheted -> IxVM_A_Refinement.Endpoint leak was not rejected"
  -- Negative control C: Compression reaching `IxVM_A.Source` transitively -> REJECTED!
  let compSrcLeak :=
    (cleanGraph.insert "IxCCAiur.Compression.Planted" #["Ix.NewHelper"]).insert
      "Ix.NewHelper" #["IxVM_A.Source"]
  if (checkFences compSrcLeak baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted Compression -> IxVM_A.Source leak was not rejected"
  -- Negative control D: Compression reaching an unratcheted `IxVM_A_Refinement.Endpoint.*` -> REJECTED!
  let compEpLeak :=
    (cleanGraph.insert "IxCCAiur.Compression.Planted" #["Ix.NewHelper"]).insert
      "Ix.NewHelper" #["IxVM_A_Refinement.Endpoint.EvalSound"]
  if (checkFences compEpLeak baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted Compression -> unratcheted Endpoint leak was not rejected"

  -- 13. Planted Fence 2e negative controls (`IxCCAiurNative` isolation & forward/Aiur fences):
  -- Direct `IxCCAiurNative -> IxVM_A` -> REJECTED!
  let nativeIxvmDirect := cleanGraph.insert "IxCCAiurNative.Planted" #["IxVM_A.Source"]
  if (checkFences nativeIxvmDirect baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted direct IxCCAiurNative -> IxVM_A edge was not rejected"
  -- Transitive `IxCCAiurNative -> IxCC.Helper -> IxVM_A` -> REJECTED!
  let nativeIxvmTrans :=
    (cleanGraph.insert "IxCCAiurNative.Planted" #["IxCC.Helper"]).insert "IxCC.Helper" #["IxVM_A.Source"]
  if (checkFences nativeIxvmTrans baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted transitive IxCCAiurNative -> IxVM_A edge was not rejected"
  -- Direct `IxCCAiurNative -> Ix.*` -> REJECTED!
  let nativeIxDirect := cleanGraph.insert "IxCCAiurNative.Planted" #["Ix.Aiur.Protocol"]
  if (checkFences nativeIxDirect baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted direct IxCCAiurNative -> Ix.* edge was not rejected"
  -- Transitive `IxCCAiurNative -> IxCC.Helper -> Ix.*` -> REJECTED!
  let nativeIxTrans :=
    (cleanGraph.insert "IxCCAiurNative.Planted" #["IxCC.Helper"]).insert "IxCC.Helper" #["Ix.Cert.IxVMBridge.Digest"]
  if (checkFences nativeIxTrans baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted transitive IxCCAiurNative -> Ix.* edge was not rejected"
  -- Direct `IxCCAiurNative -> IxVMRefinement*` -> REJECTED!
  let nativeIxvmRef := cleanGraph.insert "IxCCAiurNative.Planted" #["IxVMRefinement.Planted"]
  if (checkFences nativeIxvmRef baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted IxCCAiurNative -> IxVMRefinement edge was not rejected"
  -- Direct `IxCCAiurNative -> IxVM*` -> REJECTED!
  let nativeIxvmLegacy := cleanGraph.insert "IxCCAiurNative.Planted" #["IxVM.Planted"]
  if (checkFences nativeIxvmLegacy baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted IxCCAiurNative -> IxVM edge was not rejected"
  -- Fence 0: `Aiur -> IxCCAiurNative` -> REJECTED!
  let aiurToNative := cleanGraph.insert "Aiur.Library.U8.StaticTables" #["IxCCAiurNative.Planted"]
  if (checkFences aiurToNative baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted Aiur -> IxCCAiurNative edge was not rejected"
  -- Fence 1: `IxVM_A -> IxCCAiurNative` -> REJECTED!
  let ixvmToNative := cleanGraph.insert "IxVM_A.Planted" #["IxCCAiurNative.Planted"]
  if (checkFences ixvmToNative baseSets (checkPinned := false)).isEmpty then
    throw <| IO.userError "self-test failed: planted IxVM_A -> IxCCAiurNative edge was not rejected"

def run : IO UInt32 := do
  let aiurMods ← collectModulesUnder "Aiur/Aiur"
  let aiurRoot := if ← (System.FilePath.mk "Aiur/Aiur.lean").pathExists then #["Aiur"] else #[]
  let aiurAll := aiurRoot ++ aiurMods

  let ixvmMods ← collectModulesUnder "IxVM_A"
  let ixvmRefMods ← collectModulesUnder "IxVM_A_Refinement"
  let ixvmAMods := ixvmMods ++ ixvmRefMods

  let ixccMods ← collectModulesUnder "IxCC"

  let ixccAiurAllDir ← collectModulesUnder "IxCCAiur/IxCCAiur"
  let ixccAiurCoreDir := ixccAiurAllDir.filter fun m =>
    !m.startsWith "IxCCAiur.Compression." && m != "IxCCAiur.Compression" &&
    !m.startsWith "IxCCAiur.Examples." && m != "IxCCAiur.Examples"
  let ixccAiurRoot := if ← (System.FilePath.mk "IxCCAiur/IxCCAiur.lean").pathExists then #["IxCCAiur"] else #[]
  let ixccAiurCoreMods := ixccAiurRoot ++ ixccAiurCoreDir

  let compressionMods ← collectModulesUnder "IxCCAiur/IxCCAiur/Compression"
  let examplesMods ← collectModulesUnder "IxCCAiur/IxCCAiur/Examples"
  let ixccAiurNativeDir ← collectModulesUnder "IxCCAiurNative/IxCCAiurNative"
  let ixccAiurNativeRoot := if ← (System.FilePath.mk "IxCCAiurNative/IxCCAiurNative.lean").pathExists then #["IxCCAiurNative"] else #[]
  let ixccAiurNativeTests ← collectModulesUnder "IxCCAiurNative/Tests"
  let ixccAiurNativeMods := ixccAiurNativeRoot ++ ixccAiurNativeDir ++ ixccAiurNativeTests
  let cliMods ← collectModulesUnder "Ix/Cli"

  let sets : FencedSets := {
    aiurMods := aiurAll,
    ixvmAMods := ixvmAMods,
    ixccMods := ixccMods,
    ixccAiurCoreMods := ixccAiurCoreMods,
    compressionMods := compressionMods,
    examplesMods := examplesMods,
    ixccAiurNativeMods := ixccAiurNativeMods,
    cliMods := cliMods
  }

  let seeds :=
    sets.aiurMods ++ sets.ixvmAMods ++ sets.ixccMods ++ sets.ixccAiurCoreMods ++
    sets.compressionMods ++ sets.examplesMods ++ sets.ixccAiurNativeMods ++ sets.cliMods ++ pinnedCleanModules

  let graph ← buildGraph seeds
  let errs := checkFences graph sets (checkPinned := true)

  if errs.isEmpty then
    IO.println s!"[tcb-disjointness] OK: Fence 0 (Aiur={sets.aiurMods.size}), Fence 1 (IxVM-A={sets.ixvmAMods.size} -> IxCC*=0), Fence 2 (IxCC={sets.ixccMods.size}, IxCCAiurCore={sets.ixccAiurCoreMods.size}, Compression={sets.compressionMods.size}, Examples={sets.examplesMods.size}, PinnedClean={pinnedCleanModules.size}), Fence 2e (IxCCAiurNative={sets.ixccAiurNativeMods.size} -> IxVM*/Ix.*=0), Fence 3 (Cli={sets.cliMods.size} -> IxVM-A=0)."
    return 0
  else
    for e in errs do
      IO.eprintln s!"[tcb-disjointness] VIOLATION: {e}"
    IO.eprintln s!"[tcb-disjointness] FAILED: {errs.size} TCB disjointness violation(s)."
    return 1

end CheckTcbDisjointness

def main (args : List String) : IO UInt32 := do
  CheckTcbDisjointness.selfCheck
  if args == ["--self-test"] then
    IO.println "[tcb-disjointness] self-test passed."
    return 0
  CheckTcbDisjointness.run
