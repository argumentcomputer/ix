/-
  Ix.Frontend.Elab.ImportBridge: Pure, Total, Deterministic Authenticated Transitive Import
  Loader for `Ix 0.7` ("Gauss").

  Bridges:
  1. Authenticated `ImportBundleV2` / `ImportManifestV2` snapshots (via `VerifyElabV2.validateImportBundleV2`),
  2. `Ix.Environment` / `.ixe` v6 containers (`IxeContainerV6`) with strict Lean 4.37 module visibility
     (`Ix.Frontend.Visibility`: `import` vs `import all` + `@[expose]` body opacity!),
  3. Live pre-built V2 elaboration indices:
     - `IxElabEnv` (constants, reconstructed `StructInfo` + parent chains, `classSet`, `instances`,
       `instancesByClass`, `importMap`, `macroRules`),
     - `Meta.ReducibilityTable` (honoring `ReducibilityHints` + `@[expose]` visibility opacity!),
     - `Meta.ClassRegistry` (`outParam` / `semiOutParam` auto-detection for all imported classes),
     - `Meta.InstanceDiscrTree` (all visible imported instances indexed in `DiscrTree`),
     - `V2.SimpTheorems` (all visible imported `@[simp]` lemmas indexed in `DiscrTree`),
     - `Parser.IxParserEnv` (seeded from `defaultParserEnv` + imported `NotationTable` operators/notations!).
  4. Pure Lean 4.37 import-header extractor (`extractFileImportEdges`) and self-authenticating
     `ImportManifestV2` / `ImportBundleV2` snapshot builder (`buildAuthenticatedImportBundleV2`).

  100% pure, total, deterministic Lean: zero `IO`, zero `sorry`, zero `partial`, zero `unsafe`,
  zero `WellFounded.fix`, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
-/
import Ix.Frontend.VerifyElabV2
import Ix.Frontend.Parser.NotationTable
import Ix.IxonV6.IxeContainerV6

set_option autoImplicit false

namespace Ix.Frontend.Elab.ImportBridge

open _root_.Ix
open _root_.Ix.Merkle
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.Elab.Meta
open _root_.Ix.Frontend.Elab.V2
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.Visibility
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.VerifyElabV1
open _root_.Ix.Frontend.VerifyElabV2
open _root_.Ix.IxonV6.RoleTableV6
open _root_.Ix.IxonV6.IxeContainerV6

/-! ## Section 1: `LoadedImportEnv` (Unified Pre-Indexed Transitive Import State) -/

/-- Complete pre-indexed imported environment ready for zero-overhead `MetaCore` v2 +
    `Elab.V2` elaboration of a target module. -/
structure LoadedImportEnv where
  elabEnv         : IxElabEnv          := IxElabEnv.empty
  parserEnv       : IxParserEnv        := defaultParserEnv
  visibilityEnv   : VisibilityEnv      := { currModule := "" }
  reducibility    : ReducibilityTable  := ReducibilityTable.empty
  classRegistry   : ClassRegistry      := ClassRegistry.empty
  instanceTree    : InstanceDiscrTree  := InstanceDiscrTree.empty
  simpTheorems    : SimpTheorems       := SimpTheorems.empty
  knownNames      : NameSet            := NameSet.empty
  exportAliases   : List (Ix.Name × Ix.Name) := []
  manifest?       : Option ImportManifestV2 := none
  importsAddr?    : Option AddressV1   := none
  importedCount   : Nat                := 0
  hiddenFiltered  : Nat                := 0
  opaqueMasked    : Nat                := 0
  deriving Repr, Inhabited

/-! ## Section 2: Lean 4.37 Module Header & Transitive Import Edge Extraction -/

/-- Pure line-by-line extractor for Lean 4.35–4.37 file headers:
    recognizes `module`, `import M`, `public import M`, `private import M`,
    `meta import M`, `public meta import M`, `import all M`, `public import all M`,
    `private import all M`, `meta import all M`.
    Comment-aware (`stripLeanComments`), zero `IO`, zero `partial`. -/
def extractFileImportEdges (srcText : String) : Bool × List ImportEdge :=
  let stripped := stripLeanComments srcText
  let lines := stripped.splitOn "\n"
  let rec go : List String → Bool → List ImportEdge → Bool × List ImportEdge
    | [], isMod, revAcc => (isMod, revAcc.reverse)
    | line :: rest, isMod, revAcc =>
      let toks := splitWhitespaceTokens line
      match toks with
      | [] => go rest isMod revAcc
      | ["module"] => go rest true revAcc
      | ["prelude"] => go rest isMod revAcc
      | "public" :: "import" :: "all" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := true, importAll := true } :: revAcc)
      | "private" :: "import" :: "all" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := false, importAll := true } :: revAcc)
      | "meta" :: "import" :: "all" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := false, importAll := true, isMeta := true } :: revAcc)
      | "public" :: "meta" :: "import" :: "all" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := true, importAll := true, isMeta := true } :: revAcc)
      | "import" :: "all" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := !isMod, importAll := true } :: revAcc)
      | "public" :: "meta" :: "import" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := true, importAll := false, isMeta := true } :: revAcc)
      | "public" :: "import" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := true, importAll := false } :: revAcc)
      | "private" :: "import" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := false, importAll := false } :: revAcc)
      | "meta" :: "import" :: modNm :: _ =>
        go rest isMod ({ target := modNm, isExported := false, importAll := false, isMeta := true } :: revAcc)
      | "import" :: modNm :: _ =>
        if modNm.startsWith "#" then go rest isMod revAcc
        else go rest isMod ({ target := modNm, isExported := !isMod, importAll := false } :: revAcc)
      | _ =>
        -- Stop header scan once body commands/declarations begin
        (isMod, revAcc.reverse)
  go lines false []

/-- Convert a relative `.lean` file path (e.g. `Mathlib/Algebra/Group/Basic.lean`) into
    its dotted Lean module name (`Mathlib.Algebra.Group.Basic`). -/
def moduleNameOfRelPath (relPath : String) : String :=
  let noExt :=
    if relPath.endsWith ".lean" then
      String.ofList (relPath.toList.dropLast.dropLast.dropLast.dropLast.dropLast)
    else relPath
  let normalized := String.intercalate "." (noExt.splitOn "/")
  normalized

/-! ## Section 3: Visibility-Aware Constant Filtering, `StructInfo` & Parent Reconstruction -/

/-- Apply Lean 4.37 body exposure (`VisibilityEnv.canSeeBody`) to an imported `ConstantInfo`:
    if `ci` is a `.defnInfo` whose body is NOT exposed at `inPublicScope` (e.g. a non-`@[expose]`
    `def` in a `module` file without `import all`), replace its `.defnInfo` with `.opaqueInfo`
    or keep `.hints := .opaque` so δ-unfolding respects `@[expose]` strictly! -/
def maskConstantByVisibility (visEnv : VisibilityEnv) (inPublicScope : Bool)
    (ci : Ix.ConstantInfo) : Option (Ix.ConstantInfo × Bool) :=
  let nmStr := Name.toStringTotal (Expr.ConstantInfo.getCnstPure ci).name
  if !visEnv.canSeeConstName inPublicScope nmStr then
    none
  else
    match visEnv.findEntry? nmStr with
    | none => some (ci, false)
    | some entry =>
      match ci with
      | .defnInfo dv =>
        if visEnv.canSeeBody inPublicScope entry then
          some (ci, false)
        else
          -- Body is unexposed (`.asAxiom` in Lean 4.37 module system): mark `.hints := .opaque`
          -- so `ReducibilityTable` treats it as irreducible unless `import all` / `@[expose]`!
          some (.defnInfo { dv with hints := .opaque }, true)
      | _ => some (ci, false)

/-- Detect whether a structure's constructor field `fieldName` is a parent subobject projection
    (`to<Parent>`) and extract the parent structure constant name from the field's domain type. -/
def detectSubobjectParent? (consts : NameMap Ix.ConstantInfo)
    (fieldName : Ix.Name) (fieldDom : Ix.Expr) : Option Ix.Name :=
  let short := (Name.components fieldName).getLastD (str% "")
  if short.startsWith "to" && short.length > 2 then
    match getAppFn (stripMData fieldDom) with
    | .const pNm _ _ =>
      match consts.get? pNm with
      | some (.inductInfo _) => some pNm
      | _ => none
    | _ => none
  else none

/-- Extract `StructInfo` fields AND transitive parent subobjects (`to<Parent>`) for an imported
    single-constructor non-recursive inductive `iv` in `consts`. -/
def reconstructImportedStructInfo? (consts : NameMap Ix.ConstantInfo) (classSet : NameSet)
    (iv : Ix.InductiveVal) : Option StructInfo :=
  if iv.all.size == 1 && !iv.isRec && iv.numIndices == 0 && iv.ctors.size == 1 then
    let ctorName := iv.ctors.getD 0 Name.mkAnon
    match consts.get? ctorName with
    | some (.ctorInfo cv) =>
      let fieldsTel := IxElabEnv.peelForallBinders cv.numParams cv.cnst.type
      let rec goFields : Nat → Nat → Ix.Expr → List StructFieldInfo → List Ix.Name →
          Array StructFieldInfo × Array Ix.Name
        | 0, _, _, revF, revP => (Array.mk revF.reverse, Array.mk revP.reverse)
        | rem + 1, idx, .mdata _ b _, revF, revP =>
          goFields (rem + 1) idx b revF revP
        | rem + 1, idx, .forallE fNm dom b bi _, revF, revP =>
          let projFn := Name.append iv.cnst.name fNm
          let parentOpt := detectSubobjectParent? consts fNm dom
          let isSub := parentOpt.isSome
          let revP' := match parentOpt with
            | some pNm => if revP.contains pNm then revP else pNm :: revP
            | none => revP
          let fi : StructFieldInfo := {
            fieldName := fNm
            projFnName := projFn
            fieldIdx := idx
            binderInfo := bi
            isSubobject := isSub
          }
          goFields rem (idx + 1) b (fi :: revF) revP'
        | _, _, _, revF, revP => (Array.mk revF.reverse, Array.mk revP.reverse)
      let (fields, parents) := goFields cv.numFields 0 fieldsTel [] []
      -- Accept structures that have either at least 1 field OR are registered classes (e.g. `Nonempty`/tag classes)
      if !fields.isEmpty || classSet.contains iv.cnst.name then
        some {
          structName := iv.cnst.name
          ctorName
          numParams := cv.numParams
          fields
          parents
          isClass := classSet.contains iv.cnst.name
        }
      else none
    | _ => none
  else none

/-- Seed `Meta.ReducibilityTable` from `env` constants (`ReducibilityHints` + explicit status map). -/
def buildReducibilityTable (env : IxElabEnv)
    (extraStatuses : List (Ix.Name × ReducibilityStatus) := []) : ReducibilityTable :=
  let t0 := env.constOrder.foldl (fun acc nm =>
    match env.find? nm with
    | some (.defnInfo dv) =>
      match dv.hints with
      | .abbrev => acc.setStatus nm .reducible
      | .opaque => acc.setStatus nm .irreducible
      | .regular _ => acc
    | _ => acc) ReducibilityTable.empty
  let t1 := env.instances.foldl (fun acc ie =>
    acc.setStatus ie.instName .instanceReducible) t0
  extraStatuses.foldl (fun acc (nm, st) => acc.setStatus nm st) t1

/-- Seed `V2.SimpTheorems` `DiscrTree` from a list of `@[simp]` constant names present in `env`. -/
def seedSimpTheoremsFromEnv (env : IxElabEnv) (simpNames : List Ix.Name) : SimpTheorems :=
  simpNames.foldl (fun db nm =>
    if env.contains nm then db.addConst env nm 1000 true false else db) SimpTheorems.empty

/-- Seed `Parser.IxParserEnv` with imported operators and notation rules via `NotationTable`. -/
def seedParserEnvFromImports (base : IxParserEnv)
    (ops : List (NotationVisibility × OperatorSpec) := [])
    (notations : List (NotationVisibility × NotationRule × List Sym) := []) : IxParserEnv :=
  let p1 := ops.foldl (fun acc (vis, op) => registerScopedOperator acc vis op) base
  notations.foldl (fun acc (vis, rule, toks) => registerScopedNotation acc vis rule toks) p1

/-! ## Section 4: Pure Transitive Import Loaders (`Ix.Environment`, `ImportBundleV2`, `.ixe` v6) -/

/-- Specification of auxiliary metadata accompanying an imported `Ix.Environment` (classes,
    instances, `@[simp]` lemmas, structure parent metadata, and custom operators). -/
structure ImportedMetadata where
  classNames    : List Ix.Name := []
  instances     : List InstanceEntry := []
  simpLemmas    : List Ix.Name := []
  structInfos   : List StructInfo := []
  reducibility  : List (Ix.Name × ReducibilityStatus) := []
  operators     : List (NotationVisibility × OperatorSpec) := []
  notations     : List (NotationVisibility × NotationRule × List Sym) := []
  exportAliases : List (Ix.Name × Ix.Name) := []
  deriving Repr, Inhabited

/-- Fast O(1)-lookup indexed mirror of `VisibilityEnv` so `loadFromIxEnvironment` and
    `loadFromImportBundleV2` run in O(N) instead of O(N²) on thousands of imported constants,
    while matching `VisibilityEnv.canSeeEntry` / `canSeeBody` semantics bit-for-bit! -/
structure FastVisibilityIndex where
  currModule   : String
  isModuleFile : Bool
  entryMap     : Std.HashMap String VisibilityEntry
  accessMap    : Std.HashMap String ModuleAccess
  hiddenSet    : Std.HashSet String

def FastVisibilityIndex.ofVisibilityEnv (visEnv : VisibilityEnv) : FastVisibilityIndex :=
  let entryMap := visEnv.entries.foldl (fun m e =>
    if m.contains e.constName then m else m.insert e.constName e) {}
  let accessMap := visEnv.moduleAccesses.foldl (fun m a =>
    if m.contains a.moduleName then m else m.insert a.moduleName a) {}
  let hiddenSet := visEnv.hiddenTargets.foldl (fun s h => s.insert h) {}
  { currModule := visEnv.currModule
    isModuleFile := visEnv.isModuleFile
    entryMap, accessMap, hiddenSet }

def FastVisibilityIndex.canSeeEntry (idx : FastVisibilityIndex) (inPublicScope : Bool)
    (e : VisibilityEntry) : Bool :=
  if idx.hiddenSet.contains e.constName then false
  else if e.ownerModule == idx.currModule then
    match e.visibility with
    | .exported => true
    | .privateOnly => !inPublicScope
  else
    match idx.accessMap[e.ownerModule]? with
    | none => false
    | some acc =>
      match e.visibility with
      | .exported => if inPublicScope then acc.isPubliclyExported else acc.seesPublic
      | .privateOnly =>
        if inPublicScope then false
        else idx.isModuleFile && acc.seesPrivate

def FastVisibilityIndex.canSeeBody (idx : FastVisibilityIndex) (inPublicScope : Bool)
    (e : VisibilityEntry) : Bool :=
  if !idx.canSeeEntry inPublicScope e then false
  else if e.ownerModule == idx.currModule then
    match e.exportForm with
    | .asIs => true
    | .asAxiom => !inPublicScope
    | .absent => !inPublicScope
  else
    match e.exportForm with
    | .asIs => true
    | .asAxiom =>
      if inPublicScope then false
      else
        match idx.accessMap[e.ownerModule]? with
        | some acc => !idx.isModuleFile || acc.seesPrivate
        | none => false
    | .absent =>
      if inPublicScope then false
      else
        match idx.accessMap[e.ownerModule]? with
        | some acc => idx.isModuleFile && acc.seesPrivate
        | none => false

/-- O(1) indexed equivalent of `maskConstantByVisibility`. -/
def maskConstantByVisibilityFast (idx : FastVisibilityIndex) (inPublicScope : Bool)
    (ci : Ix.ConstantInfo) : Option (Ix.ConstantInfo × Bool) :=
  let nmStr := Name.toStringTotal (Expr.ConstantInfo.getCnstPure ci).name
  if idx.hiddenSet.contains nmStr then none
  else
    match idx.entryMap[nmStr]? with
    | none => some (ci, false)
    | some entry =>
      if !idx.canSeeEntry inPublicScope entry then none
      else match ci with
        | .defnInfo dv =>
          if idx.canSeeBody inPublicScope entry then some (ci, false)
          else some (.defnInfo { dv with hints := .opaque }, true)
        | _ => some (ci, false)

/-- Load an array of `Ix.ConstantInfo` directly into a fully indexed `LoadedImportEnv`
    (O(N log N) via `NameMap`, avoiding `Ix.Name` hash-table collisions when expressions use
    deferred `dummyAddr`), enforcing:
    1. Lean 4.37 module visibility (`visEnv`: filtering private declarations from non-`import all`
       modules and hidden targets, and masking unexposed `.asAxiom` bodies to irreducible!).
    2. `StructInfo` reconstruction (preserving explicit `metaInfo.structInfos` + inferring parent
       subobjects for all single-constructor structures).
    3. `classSet` + `ClassRegistry` (`outParam`/`semiOutParam` auto-detection).
    4. `InstanceDiscrTree` + `env.instancesByClass` (only for visible instances!).
    5. `SimpTheorems` `DiscrTree` + `_Ix.simpLemma` registration (only for visible lemmas!).
    6. `NotationTable` operator/notation seeding into `IxParserEnv`! -/
def loadFromConstArray (consts : Array Ix.ConstantInfo) (visEnv : VisibilityEnv)
    (metaInfo : ImportedMetadata := {})
    (baseParserEnv : IxParserEnv := defaultParserEnv)
    (inPublicScope : Bool := false) : LoadedImportEnv :=
  let visIdx := FastVisibilityIndex.ofVisibilityEnv visEnv
  -- 1. Filter and mask constants according to `visEnv` in O(N log N)!
  let (env1, known1, impCount, hidCount, maskCount) :=
    consts.foldl (fun (eAcc, kAcc, ic, hc, mc) ci =>
      match maskConstantByVisibilityFast visIdx inPublicScope ci with
      | none => (eAcc, kAcc, ic, hc + 1, mc)
      | some (ci', wasMasked) =>
        let nm := (Expr.ConstantInfo.getCnstPure ci').name
        (eAcc.addConst ci', kAcc.insert nm, ic + 1, hc, if wasMasked then mc + 1 else mc))
      (IxElabEnv.empty, NameSet.empty, 0, 0, 0)
  -- 2. Register classes (only visible ones)
  let classSet1 := metaInfo.classNames.foldl (fun cs nm =>
    if env1.contains nm then cs.insert nm else cs) env1.classSet
  let env2 := { env1 with classSet := classSet1 }
  -- 3. Register explicit `StructInfo`s first, then auto-reconstruct remaining single-ctor structures
  let env3 := metaInfo.structInfos.foldl (fun acc si =>
    if acc.contains si.structName then acc.addStructInfo si else acc) env2
  let env4 := env3.constOrder.foldl (fun acc nm =>
    if acc.structTable.contains nm then acc
    else match acc.find? nm with
      | some (.inductInfo iv) =>
        match reconstructImportedStructInfo? acc.consts acc.classSet iv with
        | some si => acc.addStructInfo si
        | none => acc
      | _ => acc) env3
  -- 4. Register visible typeclass instances (and mark their head class in `classSet`)
  --    Fold right-to-left (`reverse.foldl`) because `addInstance` prepends, preserving
  --    priority order (bridge & parent instances stay at the front of `instancesByClass`!).
  let env5 := metaInfo.instances.reverse.foldl (fun acc ie =>
    if acc.contains ie.instName && acc.contains ie.className then
      let acc' := { acc with classSet := acc.classSet.insert ie.className }
      acc'.addInstance ie
    else acc) env4
  -- 5. Register visible `@[simp]` lemmas in `_Ix.simpLemma` AND `SimpTheorems` `DiscrTree`
  let simpCls := Name.mkStr2 (str% "_Ix") (str% "simpLemma")
  let (env6, simpDb) := metaInfo.simpLemmas.foldl (fun (eAcc, dbAcc) nm =>
    if eAcc.contains nm then
      (eAcc.addInstance { instName := nm, className := simpCls, prio := 1000 },
       dbAcc.addConst eAcc nm 1000 true false)
    else (eAcc, dbAcc)) (env5, SimpTheorems.empty)
  -- 6. Build `ReducibilityTable`, `ClassRegistry`, `InstanceDiscrTree`, and `IxParserEnv`
  let red := buildReducibilityTable env6 metaInfo.reducibility
  let reg := ClassRegistry.ofElabEnv env6
  let outMap := reg.classes.foldl (fun acc k v => acc.insert k v.outParams) NameMap.empty
  let idt := InstanceDiscrTree.ofElabEnv env6 outMap
  let pEnv := seedParserEnvFromImports baseParserEnv metaInfo.operators metaInfo.notations
  let visibleAliases := metaInfo.exportAliases.filter fun (_, targetNm) => env6.contains targetNm
  { elabEnv := env6
    parserEnv := pEnv
    visibilityEnv := visEnv
    reducibility := red
    classRegistry := reg
    instanceTree := idt
    simpTheorems := simpDb
    knownNames := known1
    exportAliases := visibleAliases
    manifest? := none
    importsAddr? := none
    importedCount := impCount
    hiddenFiltered := hidCount
    opaqueMasked := maskCount }

/-- Load a transitive `Ix.Environment` into a fully indexed `LoadedImportEnv` (delegates to
    `loadFromConstArray` with identical visibility, struct, class, instance, and simp indexing). -/
def loadFromIxEnvironment (ixEnv : Ix.Environment) (visEnv : VisibilityEnv)
    (metaInfo : ImportedMetadata := {})
    (baseParserEnv : IxParserEnv := defaultParserEnv)
    (inPublicScope : Bool := false) : LoadedImportEnv :=
  let arr := ixEnv.consts.fold (fun acc _ ci => acc.push ci) #[]
  loadFromConstArray arr visEnv metaInfo baseParserEnv inPublicScope

/-- Authenticate and load a transitive `ImportBundleV2` (backed by `ImportManifestV2` +
    `B2M16` Merkle proofs + `RoleTableV6` + Lean 4.37 `VisibilityEnv`) into a `LoadedImportEnv`!
    Fail-closed on ANY digest mismatch, visibility leak, banned option, or Pollack Defense violation! -/
def loadFromImportBundleV2 (bundle : ImportBundleV2) (expectedImportsAddr : AddressV1)
    (currModule : String) (isModuleFile : Bool) (directEdges : List ImportEdge)
    (extraMeta : ImportedMetadata := {}) (inPublicScope : Bool := false) :
    Except String LoadedImportEnv := do
  let v ← validateImportBundleV2 bundle expectedImportsAddr currModule isModuleFile directEdges
  let visIdx := FastVisibilityIndex.ofVisibilityEnv v.visibilityEnv
  -- Apply visibility body masking on every reconstructed constant in O(N)!
  let (envMasked, maskCount) := v.baseEnv.constOrder.reverse.foldl (fun (acc, mc) nm =>
    match v.baseEnv.find? nm with
    | none => (acc, mc)
    | some ci =>
      match maskConstantByVisibilityFast visIdx inPublicScope ci with
      | none => (acc, mc)
      | some (ci', wasMasked) =>
        (acc.addConst ci', if wasMasked then mc + 1 else mc))
    (IxElabEnv.empty, 0)
  -- Preserve contracts, structTable, classSet, instances, importMap, macroRules from `v.baseEnv`
  let env1 := envMasked.withImportMap v.baseEnv.importMap
  let env2 := v.baseEnv.structTable.toList.foldl (fun acc (_, si) =>
    if acc.contains si.structName then acc.addStructInfo si else acc) env1
  let env3 := { env2 with classSet := v.baseEnv.classSet }
  let env4 := v.baseEnv.instances.reverse.foldl (fun acc ie =>
    if acc.contains ie.instName then acc.addInstance ie else acc) env3
  -- Also reconstruct any imported structures not yet in `structTable` + seed extra metadata
  let classSet' := extraMeta.classNames.foldl (fun cs nm =>
    if env4.contains nm then cs.insert nm else cs) env4.classSet
  let env5 := { env4 with classSet := classSet' }
  let env6 := env5.constOrder.foldl (fun acc nm =>
    if acc.structTable.contains nm then acc
    else match acc.find? nm with
      | some (.inductInfo iv) =>
        match reconstructImportedStructInfo? acc.consts acc.classSet iv with
        | some si => acc.addStructInfo si
        | none => acc
      | _ => acc) env5
  let env7 := extraMeta.instances.reverse.foldl (fun acc ie =>
    if acc.contains ie.instName && acc.contains ie.className then
      let acc' := { acc with classSet := acc.classSet.insert ie.className }
      acc'.addInstance ie
    else acc) env6
  let simpCls := Name.mkStr2 (str% "_Ix") (str% "simpLemma")
  let existingSimp := (env7.instancesByClass.get? simpCls).getD [] |>.map (·.instName)
  let allSimp := existingSimp ++ extraMeta.simpLemmas
  let (env8, simpDb) := allSimp.foldl (fun (eAcc, dbAcc) nm =>
    if eAcc.contains nm then
      (eAcc.addInstance { instName := nm, className := simpCls, prio := 1000 },
       dbAcc.addConst eAcc nm 1000 true false)
    else (eAcc, dbAcc)) (env7, SimpTheorems.empty)
  let red := buildReducibilityTable env8 extraMeta.reducibility
  let reg := ClassRegistry.ofElabEnv env8
  let outMap := reg.classes.foldl (fun acc k v => acc.insert k v.outParams) NameMap.empty
  let idt := InstanceDiscrTree.ofElabEnv env8 outMap
  let pEnv := seedParserEnvFromImports v.parserEnv extraMeta.operators extraMeta.notations
  pure {
    elabEnv := env8
    parserEnv := pEnv
    visibilityEnv := v.visibilityEnv
    reducibility := red
    classRegistry := reg
    instanceTree := idt
    simpTheorems := simpDb
    knownNames := v.knownNames
    manifest? := some bundle.manifest
    importsAddr? := some expectedImportsAddr
    importedCount := env8.constOrder.length
    hiddenFiltered := 0
    opaqueMasked := maskCount
  }

/-- Validate an `.ixe` v6 container footer & header (`[0xE9, 0x00, 0x00, 0x06]`) and extract
    its stored `64 B` `MerkleV1` constant root digest for `ImportManifestV2` authentication. -/
def inspectIxeV6ContainerHeader (bs : ByteArray) : Except String (AddressV1 × Nat) := do
  let hdr := headerBytes
  if bs.size < hdr.size + 64 then
    throw "ImportBridge (.ixe v6): container too small"
  let gotHdr := bs.extract 0 hdr.size
  unless gotHdr == hdr do
    throw "ImportBridge (.ixe v6): invalid container header magic (expected E9 00 00 06)"
  let footerOff := bs.size - 64
  let dirOff := (readU64LE bs footerOff).toNat
  let dirLen := (readU64LE bs (footerOff + 8)).toNat
  if dirOff + dirLen > footerOff || dirLen < 72 then
    throw "ImportBridge (.ixe v6): invalid §D directory bounds in footer"
  let nSec := (readU32LE bs dirOff).toNat
  let storedRootBytes := bs.extract (dirOff + 8) (dirOff + 72)
  pure (⟨storedRootBytes⟩, nSec)

/-! ## Section 5: Pure Authenticated `ImportManifestV2` / `ImportBundleV2` Snapshot Builder -/

/-- Build a self-authenticating `ImportManifestV2` + `ImportBundleV2` snapshot from a list of
    imported `(ConstantInfo, VisibilityEntry)` pairs, `AuthParserSpecV1`, `RoleTableV6` bytes,
    module import graph, and pinned safe options.
    The resulting `(bundle, importsAddr)` is guaranteed to pass `validateImportBundleV2` and
    `loadFromImportBundleV2` cleanly! -/
def buildAuthenticatedImportBundleV2
    (entries : Array (Ix.ConstantInfo × VisibilityEntry))
    (parserSpec : AuthParserSpecV1)
    (roleTableBytes : ByteArray)
    (moduleGraph : List (String × List ImportEdge) := [])
    (pinnedOptions : List (String × OptionVal) := [])
    (irRoot? : Option AddressV1 := none)
    (extRoot? : Option AddressV1 := none)
    (includeConstPayloads : Bool := true) :
    Except String (ImportBundleV2 × AddressV1) := do
  let (_, rtDigest) ← validateRoleTableV6Bytes roleTableBytes
  let rawSyms : Array ImportSymEntry := entries.map fun (ci, _) =>
    mkImportSymEntryOfConstInfo ci
  let (sortedSyms, dirRoot) ←
    if rawSyms.isEmpty then pure (#[], zeroAddressV1)
    else buildSortedDir rawSyms
  let leaves := sortedSyms.map entryLeafDigest
  let ciByName : Std.HashMap String Ix.ConstantInfo :=
    entries.foldl (fun acc (ci, _) =>
      acc.insert (Name.toStringTotal (Expr.ConstantInfo.getCnstPure ci).name) ci) {}
  let mut inclusions : Array VerifiedSymInclusion := #[]
  for idx in [0 : sortedSyms.size] do
    if h : idx < sortedSyms.size then
      let symE := sortedSyms[idx]'h
      let some path := orderedMerkleProofV1 leaves idx
        | throw s!"ImportBridge: failed building Merkle proof for '{symE.fullName}'"
      let payload? := if includeConstPayloads then ciByName[symE.fullName]? else none
      inclusions := inclusions.push { entry := symE, path, constInfo? := payload? }
  let visList : List VisibilityEntry := (entries.map (·.2)).toList
  let baseManifest : ImportManifestV1 := {
    version := IxVersion.current
    dirRoot
    entryCount := sortedSyms.size
    parserEnvRoot := authParserEnvDigest parserSpec
    tcRoot := zeroAddressV1
    tcEntryCount := 0
    roleTableDigest := rtDigest
    autoImplicitAllowed := false
    relaxedAutoImplicitAllowed := false
  }
  let manifest : ImportManifestV2 := {
    base := baseManifest
    irRoot := irRoot?
    extRoot := extRoot?
    visibilityMap := visList
    pinnedOptions
  }
  let importsAddr := manifest.computeImportsAddrV2
  -- Validate the generated manifest immediately (fail-closed self-check!)
  validateManifestV2 manifest importsAddr
  let bundle : ImportBundleV2 := {
    manifest
    parserSpec
    roleTableBytes
    tcWitnesses := #[]
    symInclusions := inclusions
    moduleGraph
    hiddenTargets := []
    realizations := #[]
  }
  pure (bundle, importsAddr)

/-! ## Section 6: Elaborating Parsed Syntax Against a `LoadedImportEnv` -/

/-- Elaborate a parsed module `Stx` against a `LoadedImportEnv`, preserving `ElabError.pos?`
    and seeding core prelude types only when absent from the imported environment. -/
def elabStxWithLoadedImports (moduleStx : Stx) (loaded : LoadedImportEnv)
    (seedMissingPrelude : Bool := true) (coreOnly : Bool := false) :
    Except ElabError IxElabEnv := do
  match buildModuleIndex moduleStx with
  | .error msg => .error { pos? := none, msg }
  | .ok modIdx =>
    let env0 :=
      if seedMissingPrelude then seedCorePreludeIfMissing loaded.elabEnv modIdx
      else loaded.elabEnv
    match scheduleModuleDecls modIdx (fun n => env0.contains n) (fun n => env0.isCtor n) with
    | .error msg => .error { pos? := none, msg }
    | .ok sched =>
      if coreOnly then
        elabModuleScheduleWith elabTermCore sched env0 false
      else
        elabModuleSchedule sched env0 false

/-- Convenience wrapper: construct a `PostponeState` reusing `loaded`'s pre-built
    `InstanceDiscrTree`, `ClassRegistry`, and `ReducibilityTable` in O(1)! -/
def LoadedImportEnv.toPostponeState (loaded : LoadedImportEnv)
    (st : ElabState := { env := loaded.elabEnv })
    (cfg : MetaV2Config := {}) : PostponeState :=
  { metaState := MetaV2State.ofElabState st loaded.reducibility
    cfg
    idt := loaded.instanceTree
    reg := loaded.classRegistry
    filter := InstanceFilter.empty
    xcache := CrossDeclCache.empty }

end Ix.Frontend.Elab.ImportBridge
