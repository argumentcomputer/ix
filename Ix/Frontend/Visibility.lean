/-
  Ix.Frontend.Visibility: Pure Lean 4.35–4.37 Module Visibility Model for `Ix 0.7` ("Gauss").

  Models:
  - `ExportVisibility := exported | privateOnly` and `ExportForm := asIs | asAxiom | absent`
  - `import` vs `import all`, `public import` vs `private import`, and `meta import`
  - `@[expose]`, `@[no_expose]`, `public section`, and `meta section` body exposure rules
  - Private-name resolution order (current module before effective `import all` modules)
  - Hidden-target exclusion (preventing self-observation / hidden-parent leaks)
  - `realizeConst` visibility scoping (preventing hidden-parent or private-to-public realization leaks)
  - Machine-checked non-leakage theorems (zero `sorry`, zero `admit`, zero custom `axiom`,
    zero `native_decide`/`bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
-/
module

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Visibility

/-! ## Section 1: Core Visibility, Export Form, and Expose Attribute Types -/

/-- Whether a declaration is exported outside its declaring module or private-only. -/
inductive ExportVisibility where
  | exported
  | privateOnly
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ExportVisibility

def toU8 : ExportVisibility → UInt8
  | .exported    => 0
  | .privateOnly => 1

def ofU8? : UInt8 → Option ExportVisibility
  | 0 => some .exported
  | 1 => some .privateOnly
  | _ => none

theorem ofU8?_toU8 (v : ExportVisibility) : ofU8? v.toU8 = some v := by
  cases v <;> rfl

end ExportVisibility

/-- How a declaration appears in its module's exported (public) `.olean` view:
    - `asIs`: full declaration including body (`@[expose] def`, `abbrev`, `inductive`, etc.)
    - `asAxiom`: signature/type only; body is hidden (`def` in `module` without `@[expose]`,
      `@[no_expose] def`, `theorem`, `opaque`, `axiom`)
    - `absent`: private declaration, completely omitted from public `.olean` exports. -/
inductive ExportForm where
  | asIs
  | asAxiom
  | absent
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ExportForm

def toU8 : ExportForm → UInt8
  | .asIs    => 0
  | .asAxiom => 1
  | .absent  => 2

def ofU8? : UInt8 → Option ExportForm
  | 0 => some .asIs
  | 1 => some .asAxiom
  | 2 => some .absent
  | _ => none

theorem ofU8?_toU8 (f : ExportForm) : ofU8? f.toU8 = some f := by
  cases f <;> rfl

end ExportForm

/-- Explicit body-exposure attribute (`@[expose]` / `@[no_expose]`). -/
inductive ExposeAttr where
  | none
  | expose
  | noExpose
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Declaration classification governing default Lean 4.35–4.37 body exposure. -/
inductive DeclExportClass where
  | defn
  | abbrev
  | thm
  | opaq
  | axio
  | induct
  | ctor
  | recr
  | metaDef
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Enclosing section visibility context (`public section`, `meta section`, `@[expose] ...`). -/
structure SectionVisibilityCtx where
  isPublicSection : Bool := true
  inMetaSection   : Bool := false
  sectionExpose   : ExposeAttr := .none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Determine `ExportVisibility` from declaration modifiers and enclosing section context.
    In Lean 4.35–4.37 `module` files, declarations outside `public section` default to
    `privateOnly`, and an explicit `private` modifier is ALWAYS `privateOnly`. -/
def effectiveVisibility (isPrivateModifier : Bool) (isModuleFile : Bool)
    (secCtx : SectionVisibilityCtx) : ExportVisibility :=
  if isPrivateModifier then .privateOnly
  else if isModuleFile && !secCtx.isPublicSection then .privateOnly
  else .exported

/-- Compute the Lean 4.35–4.37 public `ExportForm` of a declaration given its visibility,
    declaration class, explicit `@[expose]`/`@[no_expose]` attribute, and section context
    (including `@[expose] meta section` inheritance for `meta` definitions). -/
def computeExportForm (vis : ExportVisibility) (declClass : DeclExportClass)
    (attr : ExposeAttr) (secCtx : SectionVisibilityCtx) : ExportForm :=
  match vis with
  | .privateOnly => .absent
  | .exported =>
    match attr with
    | .noExpose =>
      match declClass with
      | .induct | .ctor | .recr => .asIs
      | _ => .asAxiom
    | .expose =>
      match declClass with
      | .thm | .opaq | .axio => .asAxiom
      | _ => .asIs
    | .none =>
      match declClass with
      | .induct | .ctor | .recr | .abbrev => .asIs
      | .thm | .opaq | .axio => .asAxiom
      | .metaDef =>
        if secCtx.inMetaSection && secCtx.sectionExpose == .expose then .asIs
        else .asAxiom
      | .defn =>
        if secCtx.sectionExpose == .expose then .asIs
        else .asAxiom

/-- A `privateOnly` declaration ALWAYS exports as `.absent`, regardless of `@[expose]`
    or enclosing `@[expose] meta section` / `public section`. -/
theorem computeExportForm_privateOnly_eq_absent
    (declClass : DeclExportClass) (attr : ExposeAttr) (secCtx : SectionVisibilityCtx) :
    computeExportForm .privateOnly declClass attr secCtx = .absent := rfl

/-- An `@[no_expose]` definition NEVER exposes its body in the public export view. -/
theorem computeExportForm_noExpose_defn_eq_asAxiom
    (vis : ExportVisibility) (secCtx : SectionVisibilityCtx) :
    computeExportForm vis .defn .noExpose secCtx ≠ .asIs := by
  cases vis <;> intro h <;> cases h

/-- A `meta` definition inside an `@[expose] meta section` inherits body exposure (`.asIs`)
    when exported and not overridden by `@[no_expose]`. -/
theorem computeExportForm_expose_meta_section
    (isPub : Bool) :
    computeExportForm .exported .metaDef .none
      { isPublicSection := isPub, inMetaSection := true, sectionExpose := .expose } = .asIs := rfl

/-! ## Section 2: Import Graph, `import` vs `import all`, and Effective Module Access -/

/-- A single directed import edge from a module to `target`. -/
structure ImportEdge where
  target     : String
  /-- `true` for `public import` (default in legacy files), `false` for `private import`. -/
  isExported : Bool := true
  /-- `true` ONLY for `import all` (grants access to `target`'s `privateOnly` declarations). -/
  importAll  : Bool := false
  /-- `true` for `meta import`. -/
  isMeta     : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Effective visibility capabilities that the current module has over `moduleName`. -/
structure ModuleAccess where
  moduleName         : String
  /-- Current module can see `moduleName`'s exported declarations (in private/body scope). -/
  seesPublic         : Bool := true
  /-- Current module can see `moduleName`'s `privateOnly` declarations (ONLY via current module
      or an uninterrupted `import all` chain in a module-system file). -/
  seesPrivate        : Bool := false
  /-- Current module reached `moduleName` purely via `public import` edges, so `moduleName`'s
      exported declarations are visible inside the current module's public signatures. -/
  isPubliclyExported : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Look up the direct import edges of module `modName` in an adjacency list. -/
def lookupModuleEdges (graph : List (String × List ImportEdge)) (modName : String) :
    List ImportEdge :=
  match graph with
  | [] => []
  | (m, es) :: rest => if m == modName then es else lookupModuleEdges rest modName

/-- Collect unique module names reachable by following edges matching `edgePred`,
    bounded structurally by `fuel : Nat` (100% pure, zero `partial`, zero `WellFounded.fix`). -/
def reachableByPred (graph : List (String × List ImportEdge))
    (edgePred : ImportEdge → Bool) : Nat → List String → List String → List String
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, curr :: queue, visited =>
    let edges := lookupModuleEdges graph curr
    let nexts := (edges.filter edgePred).map (·.target)
    let fresh := nexts.filter (fun m => !visited.contains m)
    reachableByPred graph edgePred fuel (queue ++ fresh) (visited ++ fresh)

/-- Inductive characterization of reachability along edges satisfying `edgePred`. -/
inductive EdgePredReachable (graph : List (String × List ImportEdge))
    (edgePred : ImportEdge → Bool) (src : String) : String → Prop where
  | refl : EdgePredReachable graph edgePred src src
  | step {mid dst : String} (e : ImportEdge) :
      EdgePredReachable graph edgePred src mid →
      e ∈ lookupModuleEdges graph mid →
      edgePred e = true →
      e.target = dst →
      EdgePredReachable graph edgePred src dst

/-- Specialization: `dst` is reachable from `src` along an uninterrupted chain of
    `import all` (`edge.importAll = true`) edges. -/
abbrev ImportAllReachable (graph : List (String × List ImportEdge)) (src dst : String) : Prop :=
  EdgePredReachable graph (·.importAll) src dst

private theorem reachableByPred_sound
    (graph : List (String × List ImportEdge)) (edgePred : ImportEdge → Bool)
    (src : String) (fuel : Nat) (queue visited : List String)
    (hq : ∀ m ∈ queue, EdgePredReachable graph edgePred src m)
    (hv : ∀ m ∈ visited, EdgePredReachable graph edgePred src m) :
    ∀ m ∈ reachableByPred graph edgePred fuel queue visited,
      EdgePredReachable graph edgePred src m := by
  induction fuel generalizing queue visited with
  | zero =>
    intro m hm
    exact hv m hm
  | succ f ih =>
    cases queue with
    | nil =>
      intro m hm
      exact hv m hm
    | cons curr rest =>
      unfold reachableByPred
      have hcurr : EdgePredReachable graph edgePred src curr := hq curr (by simp)
      have hfresh : ∀ x ∈ (((lookupModuleEdges graph curr).filter edgePred).map (·.target)).filter
          (fun m => !visited.contains m), EdgePredReachable graph edgePred src x := by
        intro x hx
        rw [List.mem_filter] at hx
        rcases hx with ⟨hmap, _⟩
        rw [List.mem_map] at hmap
        rcases hmap with ⟨e, heF, heTgt⟩
        rw [List.mem_filter] at heF
        exact EdgePredReachable.step e hcurr heF.1 heF.2 heTgt
      apply ih
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hq x (List.mem_cons_of_mem _ h1)
        · exact hfresh x h2
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hv x h1
        · exact hfresh x h2

/-- Compute all modules whose private declarations are visible from `currModule` in a
    Lean 4.35–4.37 `module` file: ONLY `currModule` and modules reached along an
    uninterrupted chain of `import all` edges! -/
def computePrivateModules (graph : List (String × List ImportEdge))
    (currModule : String) (fuel : Nat := 256) : List String :=
  reachableByPred graph (·.importAll) fuel [currModule] [currModule]

/-- Soundness of `computePrivateModules`: every module granted private visibility in a
    module-system file MUST be reached from `currModule` via an uninterrupted `import all` chain. -/
theorem computePrivateModules_sound
    (graph : List (String × List ImportEdge)) (currModule : String) (fuel : Nat)
    {target : String} (h : target ∈ computePrivateModules graph currModule fuel) :
    ImportAllReachable graph currModule target := by
  unfold computePrivateModules at h
  apply reachableByPred_sound graph (·.importAll) currModule fuel [currModule] [currModule]
  · intro m hm; simp at hm; subst hm; exact EdgePredReachable.refl
  · intro m hm; simp at hm; subst hm; exact EdgePredReachable.refl
  · exact h

/-- Compute the `ModuleAccess` table for `currModule` over an import graph.
    When `isModuleFile = true`, `seesPrivate` is granted ONLY to `currModule` and modules
    reached via an uninterrupted `import all` chain! -/
def computeModuleAccesses (graph : List (String × List ImportEdge))
    (currModule : String) (isModuleFile : Bool := true) (fuel : Nat := 256) :
    List ModuleAccess :=
  let allReach := reachableByPred graph (fun _ => true) fuel [currModule] [currModule]
  let pubReach := reachableByPred graph (·.isExported) fuel [currModule] [currModule]
  let privReach :=
    if isModuleFile then computePrivateModules graph currModule fuel
    else allReach
  allReach.map fun m => {
    moduleName := m
    seesPublic := true
    seesPrivate := privReach.contains m
    isPubliclyExported := pubReach.contains m
  }

/-- No non-`import all` module receives `seesPrivate = true` from `computeModuleAccesses`
    in a Lean 4.35–4.37 `module` file! -/
theorem computeModuleAccesses_seesPrivate_requires_importAll
    (graph : List (String × List ImportEdge)) (currModule : String) (fuel : Nat)
    {acc : ModuleAccess}
    (hmem : acc ∈ computeModuleAccesses graph currModule true fuel)
    (hpriv : acc.seesPrivate = true) :
    ImportAllReachable graph currModule acc.moduleName := by
  unfold computeModuleAccesses at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨m, _, hmEq⟩
  subst hmEq
  simp only [↓reduceIte] at hpriv
  have hmIn : m ∈ computePrivateModules graph currModule fuel :=
    List.contains_iff_mem.mp hpriv
  exact computePrivateModules_sound graph currModule fuel hmIn

/-! ## Section 3: Declaration Visibility Records, Private-Name Resolution & Hidden-Target Exclusion -/

/-- Canonical private declaration mangling (`_private.<Mod>.0.<decl>`). -/
def mkPrivateName (modName declName : String) : String :=
  "_private." ++ modName ++ ".0." ++ declName

/-- True iff `name` carries Lean's `_private.` mangling prefix. -/
def isPrivateMangledName (name : String) : Bool :=
  name.startsWith "_private."

/-- One visibility-map entry in `ImportManifestV2` and `VisibilityEnv`. -/
structure VisibilityEntry where
  constName     : String
  ownerModule   : String
  visibility    : ExportVisibility
  exportForm    : ExportForm
  isRealized    : Bool := false
  realizedFrom? : Option String := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Well-formedness of a `VisibilityEntry`: a `privateOnly` entry MUST have `exportForm = .absent`. -/
def VisibilityEntry.isConsistent (e : VisibilityEntry) : Bool :=
  match e.visibility with
  | .privateOnly => e.exportForm == .absent
  | .exported    => true

/-- Visibility environment for elaborating/verifying module `currModule`. -/
structure VisibilityEnv where
  currModule     : String
  isModuleFile   : Bool := true
  moduleAccesses : List ModuleAccess := []
  entries        : List VisibilityEntry := []
  /-- Hidden targets excluded from all lookups and realizations (e.g. declarations currently
      being elaborated or privately staged before commit). -/
  hiddenTargets  : List String := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace VisibilityEnv

/-- True iff `name` is excluded as a hidden target. -/
def isHiddenTarget (env : VisibilityEnv) (name : String) : Bool :=
  env.hiddenTargets.contains name

/-- Look up the `ModuleAccess` record for `modName` in `env.moduleAccesses`. -/
def moduleAccess? (env : VisibilityEnv) (modName : String) : Option ModuleAccess :=
  env.moduleAccesses.find? (·.moduleName == modName)

/-- Ordered list of effective `import all` modules (excluding `currModule`), preserving import order. -/
def effectiveImportAllModules (env : VisibilityEnv) : List String :=
  (env.moduleAccesses.filter fun acc =>
    acc.moduleName != env.currModule && acc.seesPrivate).map (·.moduleName)

/-- Look up the `VisibilityEntry` for `constName` (if registered). -/
def findEntry? (env : VisibilityEnv) (constName : String) : Option VisibilityEntry :=
  env.entries.find? (·.constName == constName)

/-- Look up the `VisibilityEntry` for `constName` owned specifically by `modName`. -/
def findEntryInModule? (env : VisibilityEnv) (modName constName : String) :
    Option VisibilityEntry :=
  env.entries.find? fun e => e.ownerModule == modName && e.constName == constName

/-- Whether declaration entry `e` is visible in `env` at scope `inPublicScope`:
    1. Hidden targets are ALWAYS excluded first.
    2. Current-module entries are visible in private/body scope, and visible in public scope
       ONLY if `exported` with `exportForm ≠ absent`.
    3. Imported entries require a `ModuleAccess` record:
       - `privateOnly` entries are NEVER visible in `inPublicScope = true`, and in private scope
         are visible ONLY when `acc.seesPrivate = true` (effective `import all`!).
       - `exported` entries with `exportForm ≠ absent` are visible in `inPublicScope` iff
         `acc.isPubliclyExported = true`, and in private scope iff `acc.seesPublic = true`. -/
def canSeeEntry (env : VisibilityEnv) (inPublicScope : Bool) (e : VisibilityEntry) : Bool :=
  if env.isHiddenTarget e.constName then false
  else if e.ownerModule == env.currModule then
    if inPublicScope then
      e.visibility == .exported && e.exportForm != .absent
    else
      true
  else
    match env.moduleAccess? e.ownerModule with
    | none => false
    | some acc =>
      match e.visibility with
      | .privateOnly =>
        if inPublicScope then false
        else acc.seesPrivate
      | .exported =>
        if e.exportForm == .absent then false
        else if inPublicScope then acc.isPubliclyExported
        else acc.seesPublic

/-- Whether the *definition body* of `e` is visible (unfoldable) in `env` at scope `inPublicScope`.
    - Hidden targets and invisible entries NEVER expose their body.
    - In `inPublicScope = true`, ONLY `exportForm = .asIs` exposes its body (`@[expose]` / `abbrev`).
    - In `inPublicScope = false`, current-module definitions, effective `import all` definitions,
      and `.asIs` exported definitions expose their body. -/
def canSeeBody (env : VisibilityEnv) (inPublicScope : Bool) (e : VisibilityEntry) : Bool :=
  if !env.canSeeEntry inPublicScope e then false
  else if inPublicScope then
    e.exportForm == .asIs
  else if e.ownerModule == env.currModule then
    true
  else
    match env.moduleAccess? e.ownerModule with
    | none => false
    | some acc => acc.seesPrivate || e.exportForm == .asIs

/-- Check visibility of a constant name against `env`:
    - Hidden targets ALWAYS return `false`.
    - If `constName` is registered in `env.entries`, enforce `canSeeEntry`.
    - Unregistered names carrying the `_private.` prefix fail closed (`false`) unless explicitly
      present and visible!
    - Other unregistered prelude/local names default to `true`. -/
def canSeeConstName (env : VisibilityEnv) (inPublicScope : Bool) (constName : String) : Bool :=
  if env.isHiddenTarget constName then false
  else
    match env.findEntry? constName with
    | some e => env.canSeeEntry inPublicScope e
    | none   => !isPrivateMangledName constName

/-- Match whether a `privateOnly` entry in `modName` corresponds to surface name `shortName`
    (either its exact `constName` or its Lean mangled name `mkPrivateName modName shortName`). -/
def matchesPrivateShortName (modName shortName : String) (e : VisibilityEntry) : Bool :=
  e.ownerModule == modName &&
  e.visibility == .privateOnly &&
  (e.constName == mkPrivateName modName shortName || e.constName == shortName)

/-- Find a non-hidden private declaration matching `shortName` in a specific module `modName`. -/
def findPrivateInModule? (env : VisibilityEnv) (modName shortName : String) :
    Option VisibilityEntry :=
  env.entries.find? fun e =>
    !env.isHiddenTarget e.constName && matchesPrivateShortName modName shortName e

/-- Private-name resolution order (Lean 4.35–4.37):
    1. Search **`env.currModule`** FIRST (excluding hidden targets).
    2. Only if absent in `env.currModule`, search effective **`import all`** modules in import order
       (excluding hidden targets).
    3. Non-`import all` modules are NEVER searched! -/
def resolvePrivateName (env : VisibilityEnv) (shortName : String) : Option VisibilityEntry :=
  match env.findPrivateInModule? env.currModule shortName with
  | some e => some e
  | none   =>
    let rec go : List String → Option VisibilityEntry
      | [] => none
      | m :: rest =>
        match env.findPrivateInModule? m shortName with
        | some e => some e
        | none   => go rest
    go env.effectiveImportAllModules

/-! ## Section 4: `realizeConst` Visibility Scoping -/

/-- Request to realize a derived constant (e.g. `f.eq_1`, `f.induct`, `f.congr_simp`)
    from an existing `parentName`. -/
structure RealizeRequest where
  parentName    : String
  realizedName  : String
  realizedVis   : ExportVisibility
  realizedForm  : ExportForm
  inPublicScope : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Enforce Lean 4.35–4.37 `realizeConst` visibility scoping rules:
    1. Neither `parentName` nor `realizedName` may be in `env.hiddenTargets`.
    2. `parentName` MUST exist in `env` and be visible (`canSeeEntry env req.inPublicScope parent`).
    3. Realizations of already-realized constants are rejected (realization context ends with it).
    4. If `parent.visibility = .privateOnly`, then:
       - `req.inPublicScope` MUST be `false`,
       - `req.realizedVis` MUST be `.privateOnly` (private parents can NEVER produce exported realizations!),
       - `req.realizedForm` MUST be `.absent`, and
       - if `parent.ownerModule ≠ env.currModule`, `env` MUST have `seesPrivate = true` (`import all`)!
    5. Consistent export form: `realizedVis = .privateOnly → realizedForm = .absent`. -/
def checkRealizeConst (env : VisibilityEnv) (req : RealizeRequest) :
    Except String VisibilityEntry := do
  if env.isHiddenTarget req.parentName then
    throw s!"Visibility (realizeConst): hidden parent target '{req.parentName}' cannot be realized"
  if env.isHiddenTarget req.realizedName then
    throw s!"Visibility (realizeConst): hidden target '{req.realizedName}' cannot be realized"
  let some parent := env.findEntry? req.parentName
    | throw s!"Visibility (realizeConst): unknown parent constant '{req.parentName}'"
  if parent.isRealized then
    throw s!"Visibility (realizeConst): cannot realize '{req.realizedName}' from already-realized constant '{req.parentName}'"
  unless env.canSeeEntry req.inPublicScope parent do
    throw s!"Visibility (realizeConst): parent '{req.parentName}' (module '{parent.ownerModule}') is not visible in current scope"
  if parent.visibility == .privateOnly then
    if req.realizedVis != .privateOnly then
      throw s!"Visibility (realizeConst): realization '{req.realizedName}' of private parent '{req.parentName}' cannot be exported"
    if req.realizedForm != .absent then
      throw s!"Visibility (realizeConst): realization '{req.realizedName}' of private parent must have ExportForm.absent"
  if req.realizedVis == .privateOnly && req.realizedForm != .absent then
    throw s!"Visibility (realizeConst): privateOnly realization '{req.realizedName}' must have ExportForm.absent"
  pure {
    constName := req.realizedName
    ownerModule := env.currModule
    visibility := req.realizedVis
    exportForm := req.realizedForm
    isRealized := true
    realizedFrom? := some req.parentName
  }

/-! ## Section 5: Formal Non-Leakage & Visibility Soundness Theorems -/

/-- **Theorem (Hidden-Target Exclusion):** A hidden target is NEVER visible in any scope. -/
theorem hidden_target_never_visible (env : VisibilityEnv) (inPublicScope : Bool)
    (e : VisibilityEntry) (h : env.isHiddenTarget e.constName = true) :
    env.canSeeEntry inPublicScope e = false := by
  unfold canSeeEntry
  simp [h]

/-- **Theorem (Hidden-Target Body Exclusion):** A hidden target's body is NEVER visible. -/
theorem hidden_target_body_never_visible (env : VisibilityEnv) (inPublicScope : Bool)
    (e : VisibilityEntry) (h : env.isHiddenTarget e.constName = true) :
    env.canSeeBody inPublicScope e = false := by
  unfold canSeeBody
  rw [hidden_target_never_visible env inPublicScope e h]
  rfl

/-- **Theorem (Private Non-Leakage Across Non-`import all` Boundaries):**
    A `privateOnly` declaration from another module `e.ownerModule ≠ env.currModule`
    is NEVER visible unless `env` has effective `import all` (`seesPrivate = true`) for
    `e.ownerModule`. -/
theorem private_never_leaks_across_non_import_all
    (env : VisibilityEnv) (inPublicScope : Bool) (e : VisibilityEntry)
    (hpriv : e.visibility = .privateOnly)
    (hother : e.ownerModule ≠ env.currModule)
    (hnoAll : ∀ acc, env.moduleAccess? e.ownerModule = some acc → acc.seesPrivate = false) :
    env.canSeeEntry inPublicScope e = false := by
  unfold canSeeEntry
  have hne : (e.ownerModule == env.currModule) = false := beq_false_of_ne hother
  by_cases hhid : env.isHiddenTarget e.constName = true
  · simp [hhid]
  · simp only [hhid, Bool.false_eq_true, ↓reduceIte, hne, hpriv]
    cases hacc : env.moduleAccess? e.ownerModule with
    | none => rfl
    | some acc =>
      cases inPublicScope with
      | true => rfl
      | false => exact hnoAll acc hacc

/-- **Theorem (Private Never Visible in Public Scope):**
    Even within the declaring module or with `import all`, a `privateOnly` declaration
    is NEVER visible in `inPublicScope = true` (cannot leak into public exported signatures). -/
theorem private_never_visible_in_public_scope
    (env : VisibilityEnv) (e : VisibilityEntry)
    (hpriv : e.visibility = .privateOnly) :
    env.canSeeEntry true e = false := by
  unfold canSeeEntry
  by_cases hhid : env.isHiddenTarget e.constName = true
  · simp [hhid]
  · by_cases hown : (e.ownerModule == env.currModule) = true
    · simp only [hhid, Bool.false_eq_true, ↓reduceIte, hown, hpriv]
      rfl
    · simp only [hhid, Bool.false_eq_true, ↓reduceIte, hown, hpriv]
      cases env.moduleAccess? e.ownerModule <;> rfl

/-- **Theorem (Unexposed Body Confinement):**
    A declaration whose `exportForm ≠ .asIs` (e.g. default `module` `def`, `@[no_expose]`,
    `theorem`, `opaque`, `privateOnly`) NEVER exposes its body in public scope. -/
theorem unexposed_body_never_visible_in_public_scope
    (env : VisibilityEnv) (e : VisibilityEntry) (hform : e.exportForm ≠ .asIs) :
    env.canSeeBody true e = false := by
  unfold canSeeBody
  have hne : (e.exportForm == .asIs) = false := by
    cases hf : e.exportForm with
    | asIs => exact absurd hf hform
    | asAxiom => rfl
    | absent => rfl
  cases env.canSeeEntry true e <;> simp [hne]

/-- **Theorem (Private-Name Resolution Prefers Current Module):**
    If `env.currModule` defines a non-hidden private declaration matching `shortName`,
    `resolvePrivateName` ALWAYS returns it before consulting any `import all` module. -/
theorem resolvePrivateName_prefers_currModule
    (env : VisibilityEnv) (shortName : String) (e : VisibilityEntry)
    (hcurr : env.findPrivateInModule? env.currModule shortName = some e) :
    env.resolvePrivateName shortName = some e := by
  unfold resolvePrivateName
  rw [hcurr]

private theorem exportVisibility_eq_of_beq {a b : ExportVisibility} (h : (a == b) = true) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem findPrivateInModule?_props
    (env : VisibilityEnv) (modName shortName : String) (e : VisibilityEntry)
    (h : env.findPrivateInModule? modName shortName = some e) :
    env.isHiddenTarget e.constName = false ∧
    e.ownerModule = modName ∧
    e.visibility = .privateOnly := by
  unfold findPrivateInModule? at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', matchesPrivateShortName] at hp
  exact ⟨hp.1, eq_of_beq hp.2.1.1, exportVisibility_eq_of_beq hp.2.1.2⟩

private theorem resolvePrivateName_go_mem
    (env : VisibilityEnv) (shortName : String) (mods : List String) (e : VisibilityEntry)
    (h : resolvePrivateName.go env shortName mods = some e) :
    env.isHiddenTarget e.constName = false ∧
    e.ownerModule ∈ mods ∧
    e.visibility = .privateOnly := by
  induction mods with
  | nil => cases h
  | cons m rest ih =>
    unfold resolvePrivateName.go at h
    cases hf : env.findPrivateInModule? m shortName with
    | some e' =>
      rw [hf] at h
      injection h with heq
      subst heq
      have ⟨hhid, hown, hpriv⟩ := findPrivateInModule?_props env m shortName _ hf
      exact ⟨hhid, by rw [hown]; exact List.mem_cons_self, hpriv⟩
    | none =>
      rw [hf] at h
      have ⟨hhid, hmem, hpriv⟩ := ih h
      exact ⟨hhid, List.mem_cons_of_mem _ hmem, hpriv⟩

/-- **Theorem (Private-Name Resolution Never Leaks Non-`import all` Modules):**
    Any entry returned by `resolvePrivateName` is non-hidden, `privateOnly`, and owned EITHER
    by `env.currModule` OR by a module in `env.moduleAccesses` with `seesPrivate = true`. -/
theorem resolvePrivateName_never_returns_non_import_all
    (env : VisibilityEnv) (shortName : String) (e : VisibilityEntry)
    (h : env.resolvePrivateName shortName = some e) :
    env.isHiddenTarget e.constName = false ∧
    e.visibility = .privateOnly ∧
    (e.ownerModule = env.currModule ∨
      ∃ acc ∈ env.moduleAccesses, acc.moduleName = e.ownerModule ∧ acc.seesPrivate = true) := by
  unfold resolvePrivateName at h
  cases hcurr : env.findPrivateInModule? env.currModule shortName with
  | some e' =>
    rw [hcurr] at h
    injection h with heq
    subst heq
    have ⟨hhid, hown, hpriv⟩ := findPrivateInModule?_props env env.currModule shortName _ hcurr
    exact ⟨hhid, hpriv, Or.inl hown⟩
  | none =>
    rw [hcurr] at h
    have ⟨hhid, hmem, hpriv⟩ := resolvePrivateName_go_mem env shortName env.effectiveImportAllModules e h
    unfold effectiveImportAllModules at hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨acc, haccF, haccNm⟩
    rw [List.mem_filter] at haccF
    have hsp : acc.seesPrivate = true := (Bool.and_eq_true _ _).mp haccF.2 |>.2
    exact ⟨hhid, hpriv, Or.inr ⟨acc, haccF.1, haccNm, hsp⟩⟩

/-- **Theorem (`realizeConst` Rejects Hidden Parent):** -/
theorem realizeConst_rejects_hidden_parent
    (env : VisibilityEnv) (req : RealizeRequest)
    (hhid : env.isHiddenTarget req.parentName = true) :
    ∃ err, env.checkRealizeConst req = .error err := by
  unfold checkRealizeConst
  simp only [hhid, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  exact ⟨_, rfl⟩

/-- **Theorem (`realizeConst` Rejects Hidden Realized Target):** -/
theorem realizeConst_rejects_hidden_realized
    (env : VisibilityEnv) (req : RealizeRequest)
    (hhid : env.isHiddenTarget req.realizedName = true) :
    ∃ err, env.checkRealizeConst req = .error err := by
  unfold checkRealizeConst
  by_cases hp : env.isHiddenTarget req.parentName = true
  · simp only [hp, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨_, rfl⟩
  · simp only [hp, hhid, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨_, rfl⟩

/-- **Theorem (`realizeConst` Private Parent Cannot Export):**
    A realization whose parent has `visibility = .privateOnly` NEVER succeeds with
    `req.realizedVis = .exported`. -/
theorem realizeConst_private_parent_cannot_export
    (env : VisibilityEnv) (req : RealizeRequest) (parent : VisibilityEntry)
    (hfind : env.findEntry? req.parentName = some parent)
    (hpriv : parent.visibility = .privateOnly)
    (hexp : req.realizedVis = .exported) :
    ∃ err, env.checkRealizeConst req = .error err := by
  unfold checkRealizeConst
  by_cases hp : env.isHiddenTarget req.parentName = true
  · simp only [hp, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨_, rfl⟩
  · by_cases hr : env.isHiddenTarget req.realizedName = true
    · simp only [hp, hr, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      exact ⟨_, rfl⟩
    · simp only [hp, hr, hfind]
      cases hreal : parent.isRealized with
      | true =>
        simp only [↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
        exact ⟨_, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hsee : env.canSeeEntry req.inPublicScope parent with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
          exact ⟨_, rfl⟩
        | true =>
          have h1 : (parent.visibility == .privateOnly) = true := by rw [hpriv]; rfl
          have h2 : (req.realizedVis != .privateOnly) = true := by rw [hexp]; rfl
          simp only [↓reduceIte, h1, h2, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
          exact ⟨_, rfl⟩

/-- **Theorem (`realizeConst` Private Parent Never Leaks Across Non-`import all`):** -/
theorem realizeConst_private_parent_never_leaks_non_import_all
    (env : VisibilityEnv) (req : RealizeRequest) (parent : VisibilityEntry)
    (hfind : env.findEntry? req.parentName = some parent)
    (hpriv : parent.visibility = .privateOnly)
    (hother : parent.ownerModule ≠ env.currModule)
    (hnoAll : ∀ acc, env.moduleAccess? parent.ownerModule = some acc → acc.seesPrivate = false) :
    ∃ err, env.checkRealizeConst req = .error err := by
  have hnotSee : env.canSeeEntry req.inPublicScope parent = false :=
    private_never_leaks_across_non_import_all env req.inPublicScope parent hpriv hother hnoAll
  unfold checkRealizeConst
  by_cases hp : env.isHiddenTarget req.parentName = true
  · simp only [hp, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨_, rfl⟩
  · by_cases hr : env.isHiddenTarget req.realizedName = true
    · simp only [hp, hr, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      exact ⟨_, rfl⟩
    · simp only [hp, hr, hfind]
      cases parent.isRealized with
      | true =>
        simp only [↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
        exact ⟨_, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hnotSee, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
        exact ⟨_, rfl⟩

end VisibilityEnv

end Ix.Frontend.Visibility

end
