/-
  Ix.Frontend.Elab.Term: Pure, deterministic, fuel-bounded bidirectional term,
  binder, pattern-match, and tactic elaborator for the Ix Frontend.

  Directly elaborates:
  - Substructural usage (`0`, `1`, `&`), ownership (`!`), and locality (`~`) contracts
    on `fun`, `forall`/arrows, `let`, and `let @[borrow]`, attaching `ix.contract` frames
    and recording `Ixon.BinderContract`, `Ixon.ValueContract`, and `Ixon.LetContract`.
  - Implicit argument insertion and bounded backtracking typeclass synthesis (`[...]`).
  - Content-hash references (`#<64-hex-chars>`) and `IxImportMap` name resolution.
  - Structure literals `{ field := val, ... }`, anonymous constructors `⟨a, b⟩`, and `.field` projections.
  - Pattern matching (`match ... with`) lowered into canonical `<Ind>.casesOn` applications.
  - Core tactic blocks (`by intro; exact; apply; refine; rfl; assumption; constructor; have; let; change; cases; induction`).
-/
module

public import Ix.Frontend.AuxDecls
public import Ix.Frontend.Elab.Tactic
public import Ix.Frontend.Elab.V2.DotNotation
public import Ix.Frontend.Elab.V2.Predef
public import Ix.Frontend.Parser.NotationTable

@[expose] public section

namespace Ix.Frontend.Elab

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.AuxDecls

/-! ## Universe Level Elaboration -/

def elabLevelsWith (recLvl : Stx → IxElabM Ix.Level) : List Stx → List Ix.Level → IxElabM (List Ix.Level)
  | [], revAcc => pure revAcc.reverse
  | s :: rest, revAcc => do
    let u ← recLvl s
    elabLevelsWith recLvl rest (u :: revAcc)

/-- Elaborate a universe level syntax tree into an `Ix.Level` (non-mutual `Nat.rec`, zero `WellFounded.fix`). -/
def elabLevel : Nat → Stx → IxElabM Ix.Level
  | 0, stx => throwElabError (str% "elaborator fuel exhausted in universe level") (some stx)
  | fuel + 1, stx => withRef stx do
    match stx with
    | .ident _ _ idF =>
      let id := FName.toIxName idF
      if Name.isAnonymous id || id == Name.simple (str% "_") then
        mkFreshLevelMVar
      else
        let ctx ← read
        let st ← get
        if ctx.univParams.contains id || ctx.scope.levelNames.contains id ||
           st.autoBoundUnivs.contains id then
          return Level.mkParam id
        else
          modify fun s => { s with autoBoundUnivs := s.autoBoundUnivs ++ [id] }
          return Level.mkParam id
    | .node _ kindF args =>
      let kind := FName.toIxName kindF
      if kind == SyntaxKind.levelLit then
        let numStr := Syntax.getAtomVal (args.getD 0 .missing)
        let n := (parseNatLiteral numStr).getD 0
        return Level.ofNat n
      else if kind == SyntaxKind.levelAdd then
        let base ← elabLevel fuel (args.getD 0 .missing)
        let numNode := args.getD 2 .missing
        let numStr := Syntax.getAtomVal (Syntax.getArg numNode 0)
        let offset := (parseNatLiteral numStr).getD 0
        return (List.range offset).foldl (fun acc _ => Level.mkSucc acc) base
      else if kind == SyntaxKind.levelMax then
        let children := Syntax.getArgs (args.getD 1 .missing)
        let lvls ← elabLevelsWith (elabLevel fuel) children.toList []
        match lvls with
        | []      => return Level.mkZero
        | u :: us => return us.foldl Level.mkMax u
      else if kind == SyntaxKind.levelIMax then
        let children := Syntax.getArgs (args.getD 1 .missing)
        let lvls ← elabLevelsWith (elabLevel fuel) children.toList []
        match lvls with
        | []      => return Level.mkZero
        | [u]     => return u
        | u :: us =>
          let rev := (u :: us).reverse
          match rev with
          | last :: initRev =>
            return initRev.foldl (fun acc x => Level.mkIMax x acc) last
          | [] => return Level.mkZero
      else
        throwElabError (str% "unexpected universe level syntax") (some stx)
    | _ =>
      throwElabError (str% "expected universe level") (some stx)

/-- Structural helper: elaborate a `List Stx` of universe levels without `Array.mapM`. -/
def elabLevelList (fuel : Nat) : List Stx → List Ix.Level → IxElabM (Array Ix.Level)
  | [], revAcc => pure (Array.mk revAcc.reverse)
  | s :: rest, revAcc => do
    let u ← elabLevel fuel s
    elabLevelList fuel rest (u :: revAcc)

/-! ## Substructural Binder Decoding -/

/-- Decoded binder specification before type elaboration. -/
structure ParsedBinderGroup where
  names      : Array Ix.Name
  typeStx?   : Option Stx
  binderInfo : Lean.BinderInfo
  contract   : Ixon.BinderContract
  deriving Repr, Inhabited

def decodeBinderIdsLoop : List Stx → List Ix.Name → Array Ix.Name
  | [], rev => Array.mk rev.reverse
  | idStx :: rest, rev =>
    let nm := if Syntax.getAtomVal idStx == (str% "_") then Name.mkAnon else Syntax.getId idStx
    decodeBinderIdsLoop rest (nm :: rev)

/-- Decode a single bracketed or simple binder node (`explicitBinder`, `implicitBinder`,
    `strictImplicitBinder`, `instBinder`) into a `ParsedBinderGroup`. -/
def decodeBinderNode (bStx : Stx) : ParsedBinderGroup :=
  let k := Syntax.getKind bStx
  let bi : Lean.BinderInfo :=
    if k == SyntaxKind.implicitBinder then .implicit
    else if k == SyntaxKind.strictImplicitBinder then .strictImplicit
    else if k == SyntaxKind.instBinder then .instImplicit
    else .default
  if k == SyntaxKind.explicitBinder || k == SyntaxKind.implicitBinder ||
     k == SyntaxKind.strictImplicitBinder || k == SyntaxKind.instBinder then
    let bPrefNode := Syntax.getArg bStx 0
    let idsNode   := Syntax.getArg bStx 1
    let vPrefNode := Syntax.getArg bStx 2
    let tyNode    := Syntax.getArg bStx 3
    let parsedContract :=
      mergeParsedContracts (decodeContractPrefix bPrefNode) (decodeContractPrefix vPrefNode)
    let names := decodeBinderIdsLoop (Syntax.getArgs idsNode).toList []
    let names := if names.isEmpty then #[Name.mkAnon] else names
    let typeStx? :=
      if Syntax.isNone tyNode || Syntax.isMissing tyNode then none
      else some tyNode
    { names, typeStx?, binderInfo := bi, contract := parsedContract.toBinderContract }
  else
    let id := if Syntax.getAtomVal bStx == (str% "_") then Name.mkAnon else Syntax.getId bStx
    { names := #[id], typeStx? := none, binderInfo := .default, contract := default }

/-- Collect all identifier names (and their root components for dotted `x.f`) referenced in `stx`. -/
def collectStxIdentNames (fuel : Nat) (s : Stx) (acc : NameSet) : NameSet :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match s with
    | .ident _ _ idF =>
      let nm := FName.toIxName idF
      let acc1 := acc.insert nm
      match Name.components nm with
      | root :: _ :: _ => acc1.insert (Name.simple root)
      | _ => acc1
    | .node _ _ args =>
      let rec goArgs : List Stx → NameSet → NameSet
        | [], a => a
        | c :: cs, a => goArgs cs (collectStxIdentNames f c a)
      goArgs args.toList acc
    | _ => acc

/-- Resolve bare `variable (P Q a b)` re-binder groups (which omit `: T` to update binder info
    of an earlier `variable {P Q : Prop}`) **in-place** at their original declaration position
    so dependent section variables like `{A : P → α}` and `[Decidable P]` stay in valid dependency order! -/
def resolveBareVarGroupTypes (rawGroups : List ParsedBinderGroup) : List ParsedBinderGroup :=
  -- Pass 1 (left-to-right): record binderInfo overrides from bare (typeStx? = none) re-binder groups
  let rec collectOverrides : List ParsedBinderGroup → NameMap Lean.BinderInfo → NameMap Lean.BinderInfo
    | [], m => m
    | g :: rest, m =>
      let m' :=
        if g.typeStx?.isNone && g.binderInfo != .instImplicit then
          g.names.foldl (fun acc nm => if Name.isAnonymous nm then acc else acc.insert nm g.binderInfo) m
        else m
      collectOverrides rest m'
  let overrides := collectOverrides rawGroups NameMap.empty
  -- Pass 2 (left-to-right): keep typed / instance groups in original order, updating binderInfo
  -- in-place for overridden names, and drop bare re-binder groups (already applied in-place!).
  let rec applyInPlace : List ParsedBinderGroup → List ParsedBinderGroup → List ParsedBinderGroup
    | [], revAcc => revAcc.reverse
    | g :: rest, revAcc =>
      if g.binderInfo == .instImplicit then
        applyInPlace rest (g :: revAcc)
      else if g.typeStx?.isNone then
        applyInPlace rest revAcc
      else
        -- Split if some names in `g.names` have overridden binderInfo differing from `g.binderInfo`
        let hasOverride := g.names.any fun nm =>
          match overrides.get? nm with
          | some bi => bi != g.binderInfo
          | none => false
        if !hasOverride then
          applyInPlace rest (g :: revAcc)
        else
          let splitRev := g.names.foldl (fun acc nm =>
            let bi := (overrides.get? nm).getD g.binderInfo
            { g with names := #[nm], binderInfo := bi } :: acc) revAcc
          applyInPlace rest splitRev
  applyInPlace rawGroups []

/-- Filter `decl.scope.varBinders` down to ONLY section variables actually used & unshadowed by
    the declaration (matching Lean 4 section `variable` inclusion semantics!):
    1. Resolves bare `variable (a b)` binder-info overrides against earlier typed `variable`s.
    2. Excludes any section variable shadowed by the declaration's own `paramGroups`.
    3. Keeps only section variables referenced in `paramGroups` binder types or `bodyStxs`,
       plus transitive dependencies of kept variable types and `[instImplicit]` binders whose
       section-variable dependencies are all used! -/
def filterUsedVarGroups (rawVarGroups : List ParsedBinderGroup)
    (paramGroups : List ParsedBinderGroup) (bodyStxs : List Stx) : List ParsedBinderGroup :=
  if rawVarGroups.isEmpty then []
  else
    let varGroups := resolveBareVarGroupTypes rawVarGroups
    let allVarNames : NameSet := varGroups.foldl (fun s g =>
      g.names.foldl (fun s2 nm => if Name.isAnonymous nm then s2 else s2.insert nm) s) NameSet.empty
    -- Collect identifiers used by `paramGroups` (respecting left-to-right shadowing) & `bodyStxs`
    let rec scanParams : List ParsedBinderGroup → NameSet → NameSet → NameSet × NameSet
      | [], bound, used => (bound, used)
      | pg :: rest, bound, used =>
        let used1 := match pg.typeStx? with
          | some ty =>
            let ids := collectStxIdentNames 128 ty NameSet.empty
            ids.foldl (fun u nm => if bound.contains nm then u else u.insert nm) used
          | none => used
        let bound1 := pg.names.foldl (fun b nm => if Name.isAnonymous nm then b else b.insert nm) bound
        scanParams rest bound1 used1
    let (shadowed, used0) := scanParams paramGroups NameSet.empty NameSet.empty
    let usedInit := bodyStxs.foldl (fun u stx =>
      let ids := collectStxIdentNames 256 stx NameSet.empty
      ids.foldl (fun acc nm => if shadowed.contains nm then acc else acc.insert nm) u) used0
    -- Multi-pass backward fixpoint to close over transitive variable types & `[instImplicit]` deps
    let rec oneSweepRev : List ParsedBinderGroup → NameSet → Bool → NameSet × Bool
      | [], used, changed => (used, changed)
      | g :: rest, used, changed =>
        let addTyDeps (u : NameSet) : NameSet × Bool :=
          match g.typeStx? with
          | none => (u, false)
          | some ty =>
            let ids := collectStxIdentNames 128 ty NameSet.empty
            ids.foldl (fun (acc, ch) nm =>
              if shadowed.contains nm || acc.contains nm then (acc, ch)
              else (acc.insert nm, true)) (u, false)
        if g.binderInfo == .instImplicit then
          let nameHit := g.names.any fun nm => !Name.isAnonymous nm && !shadowed.contains nm && used.contains nm
          let depsMatch := match g.typeStx? with
            | none => false
            | some ty =>
              let ids := collectStxIdentNames 128 ty NameSet.empty
              let depVars := ids.toList.filter fun nm => allVarNames.contains nm
              !depVars.isEmpty && depVars.all (fun nm => !shadowed.contains nm && used.contains nm)
          if nameHit || depsMatch then
            let (u1, ch1) := addTyDeps used
            oneSweepRev rest u1 (changed || ch1)
          else
            oneSweepRev rest used changed
        else
          let anyKept := g.names.any fun nm => !Name.isAnonymous nm && !shadowed.contains nm && used.contains nm
          if anyKept then
            let (u1, ch1) := addTyDeps used
            oneSweepRev rest u1 (changed || ch1)
          else
            oneSweepRev rest used changed
    let rec fixpoint : Nat → NameSet → NameSet
      | 0, used => used
      | k + 1, used =>
        let (used', ch) := oneSweepRev varGroups.reverse used false
        if ch then fixpoint k used' else used'
    let usedFinal := fixpoint 8 usedInit
    -- Emit kept groups in original left-to-right order
    let rec emitKept : List ParsedBinderGroup → List ParsedBinderGroup → List ParsedBinderGroup
      | [], revAcc => revAcc.reverse
      | g :: rest, revAcc =>
        if g.binderInfo == .instImplicit then
          let nameHit := g.names.any fun nm => !Name.isAnonymous nm && !shadowed.contains nm && usedFinal.contains nm
          let depsMatch := match g.typeStx? with
            | none => false
            | some ty =>
              let ids := collectStxIdentNames 128 ty NameSet.empty
              let depVars := ids.toList.filter fun nm => allVarNames.contains nm
              !depVars.isEmpty && depVars.all (fun nm => !shadowed.contains nm && usedFinal.contains nm)
          if nameHit || depsMatch then emitKept rest (g :: revAcc)
          else emitKept rest revAcc
        else
          let keptNames := g.names.filter fun nm => !Name.isAnonymous nm && !shadowed.contains nm && usedFinal.contains nm
          if keptNames.isEmpty then emitKept rest revAcc
          else emitKept rest ({ g with names := keptNames } :: revAcc)
    emitKept varGroups []

/-! ## Structure Projection & Dot-Notation Resolution -/

/-- Lightweight `V2.PostponeState` (O(1), empty `InstanceDiscrTree`) for operations that
    only need `MetaV2State` (such as `DotNotation` and `LeadingDot` resolution). -/
def toPostponeStateLight (st : ElabState) : Ix.Frontend.Elab.V2.PostponeState :=
  { metaState := Ix.Frontend.Elab.Meta.MetaV2State.ofElabState st }

/-- Collect class names referenced in `[instImplicit]` binder domains of an instance type. -/
def collectInstBinderClasses : Nat → Ix.Expr → List Ix.Name → List Ix.Name
  | 0, _, acc => acc
  | f + 1, ty, acc =>
    match stripMData ty with
    | .forallE _ dom b bi _ =>
      let acc1 :=
        if bi == .instImplicit then
          match getAppFn (stripMData dom) with
          | .const clsNm _ _ => clsNm :: acc
          | _ => acc
        else acc
      collectInstBinderClasses f b acc1
    | _ => acc

def toPostponeStateForClassesCap (st : ElabState) (seedClasses : List Ix.Name)
    (maxClasses : Nat) (maxInsts : Nat) :
    Ix.Frontend.Elab.V2.PostponeState :=
  let rec bfs : Nat → Nat → List Ix.Name → NameSet →
      Ix.Frontend.Elab.Meta.ClassRegistry → Ix.Frontend.Elab.Meta.InstanceDiscrTree →
      Ix.Frontend.Elab.Meta.ClassRegistry × Ix.Frontend.Elab.Meta.InstanceDiscrTree
    | 0, _, _, _, reg, idt => (reg, idt)
    | _, _, [], _, reg, idt => (reg, idt)
    | fuel + 1, instRem, cls :: work, seen, reg, idt =>
      if seen.contains cls || instRem == 0 then
        bfs fuel instRem work seen reg idt
      else
        let seen1 := seen.insert cls
        let (reg1, outs) :=
          match st.env.find? cls with
          | some ci =>
            let cnst := Expr.ConstantInfo.getCnstPure ci
            let info := Ix.Frontend.Elab.Meta.ClassRegistry.detectFromType cls cnst.type
            (reg.register info, info.outParams)
          | none => (reg, #[])
        let entries := (st.env.instancesByClass.get? cls).getD []
        let rec addEntries : List InstanceEntry → Nat → Ix.Frontend.Elab.Meta.InstanceDiscrTree →
            List Ix.Name → Nat × Ix.Frontend.Elab.Meta.InstanceDiscrTree × List Ix.Name
          | [], rem, t, w => (rem, t, w)
          | _, 0, t, w => (0, t, w)
          | ie :: rest, rem + 1, t, w =>
            match st.env.find? ie.instName with
            | some ci =>
              let cnst := Expr.ConstantInfo.getCnstPure ci
              let t1 := t.insertInstance ie.instName ie.className cnst.type ie.prio none false false outs
              let w1 := collectInstBinderClasses 16 cnst.type w
              addEntries rest rem t1 w1
            | none => addEntries rest (rem + 1) t w
        let (instRem1, idt1, work1) := addEntries entries.reverse instRem idt work
        bfs fuel instRem1 work1 seen1 reg1 idt1
  let (reg, idt) := bfs maxClasses maxInsts seedClasses NameSet.empty
    Ix.Frontend.Elab.Meta.ClassRegistry.empty Ix.Frontend.Elab.Meta.InstanceDiscrTree.empty
  { metaState := Ix.Frontend.Elab.Meta.MetaV2State.ofElabState st
    idt, reg }

/-- Build a scoped `V2.PostponeState` indexing ONLY the classes reachable from `seedClasses`
    so V2 synthesis stays fast even when hundreds of Mathlib instances are loaded! -/
def toPostponeStateForClasses (st : ElabState) (seedClasses : List Ix.Name) :
    Ix.Frontend.Elab.V2.PostponeState :=
  toPostponeStateForClassesCap st seedClasses 24 256

/-- Build a `V2.PostponeState` synchronized with the current `IxElabM` `ElabState`. -/
def toPostponeStateV2 (st : ElabState) : Ix.Frontend.Elab.V2.PostponeState :=
  Ix.Frontend.Elab.V2.PostponeState.ofElabState st

/-- Standard coercion class names for scoped `V2.Coe` lookups. -/
def coeClassSeeds : List Ix.Name :=
  [Name.simple (str% "Coe"), Name.simple (str% "CoeT"), Name.simple (str% "CoeTC"),
   Name.simple (str% "CoeHTCT"), Name.simple (str% "CoeOut"), Name.simple (str% "CoeHead"),
   Name.simple (str% "CoeTail"), Name.simple (str% "CoeDep"), Name.simple (str% "CoeFun"),
   Name.simple (str% "CoeSort")]

/-- Tabled typeclass synthesis backed by `Ix.Frontend.Elab.Meta.TabledSynth` (`DiscrTree` +
    `ClassRegistry` + `TransparencyMode` + diamond tabling), with fast path via `synthInstance?`. -/
def synthInstanceWithV2 (fuel : Nat) (goalType : Ix.Expr) : IxElabM (Option Ix.Expr) := do
  -- Fast path: direct local/bucket synthesis for simple monomorphic goals
  if let some direct ← synthInstance? fuel goalType then
    return some direct
  -- Full V2 tabled synthesis (`DiscrTree` + `outParam` + `TransparencyMode` + diamond tabling!)
  let ctx ← read
  let st ← get
  let goalInst := instantiateMVarsPure st.mctx 32 goalType
  let ps := match getAppFn (stripMData goalInst) with
    | .const clsName _ _ => toPostponeStateForClasses st [clsName]
    | _ => if st.env.instances.length <= 256 then toPostponeStateV2 st else toPostponeStateLight st
  let (res?, ms1, _, _) :=
    Ix.Frontend.Elab.Meta.synthInstanceV2? ctx ps.cfg ps.idt ps.reg ps.filter ps.xcache ps.metaState goalInst none false 128
  match res? with
  | some instVal =>
    set ms1.elabState
    return some instVal
  | none =>
    return none

/-- Solve a list of pending typeclass instance metavariables in order using `synthInstanceWithV2`,
    running a `Postpone` fixpoint pass on any goals initially blocked on unassigned MVars! -/
def solveInstGoals (fuel : Nat) (goals : List Ix.Expr) : IxElabM Unit := do
  let rec passDirect : List Ix.Expr → List Ix.Expr → IxElabM (List Ix.Expr)
    | [], revRem => pure revRem.reverse
    | g :: rest, revRem => do
      let gTy ← inferType fuel g
      match ← synthInstanceWithV2 8 gTy with
      | some instVal =>
        let _ ← isDefEq fuel g instVal
        passDirect rest revRem
      | none =>
        passDirect rest (g :: revRem)
  let rem ← passDirect goals []
  if !rem.isEmpty then
    -- Postponement fixpoint via `Ix.Frontend.Elab.V2.Postpone` (`synthesizeSyntheticMVarsUsingDefault`)!
    let ctx ← read
    let st ← get
    let mut clsSeeds : List Ix.Name := []
    let mut hasUnknownHead := false
    for g in rem do
      match stripMData g with
      | .mvar mvId _ =>
        match st.mctx.findDecl? mvId with
        | some d =>
          let dTy := instantiateMVarsPure st.mctx 16 d.type
          match getAppFn (stripMData dTy) with
          | .const clsNm _ _ => clsSeeds := clsNm :: clsSeeds
          | _ => hasUnknownHead := true
        | none => pure ()
      | _ => pure ()
    let mut ps :=
      if !hasUnknownHead && !clsSeeds.isEmpty then toPostponeStateForClasses st clsSeeds
      else if st.env.instances.length <= 256 then toPostponeStateV2 st
      else toPostponeStateForClasses st clsSeeds
    for g in rem do
      match stripMData g with
      | .mvar mvId _ =>
        if !ps.isAssigned mvId then
          ps := ps.enqueueSynthetic mvId .typeClass ctx.lctx 1000
      | _ => pure ()
    if !ps.queue.isEmpty then
      let res := Ix.Frontend.Elab.V2.synthesizeSyntheticMVarsUsingDefault ctx ps
        (Ix.Frontend.Elab.V2.mkV2SyntheticHandlers {}) 6
      set res.state.metaState.elabState

/-- Solve all pending coercion instance goals, returning `false` if any fails to synthesize. -/
def solveAllInstGoals (fuel : Nat) : List Ix.Expr → IxElabM Bool
  | [] => pure true
  | g :: rest => do
    let gTy ← inferType fuel g
    match ← synthInstanceWithV2 8 gTy with
    | some instVal =>
      let _ ← isDefEq fuel g instVal
      solveAllInstGoals fuel rest
    | none => pure false

/-- True if `ty` starts with at least one implicit/instance binder and has NO explicit (`.default`)
    binders remaining before its return type (e.g. `CompleteSpace F : [UniformSpace F] → Prop`,
    `NormedSpace ℂ E : [NormedField ℂ] → [SeminormedAddCommGroup E] → Type _`, `LawfulFunctor Set`). -/
def hasOnlyTrailingImplicitBinders (fuel : Nat) (ty : Ix.Expr) : IxElabM Bool := do
  let rec go : Nat → Bool → Ix.Expr → IxElabM Bool
    | 0, seenImp, _ => pure seenImp
    | k + 1, seenImp, cur => do
      let curW ← whnfForall fuel cur
      match stripMData curW with
      | .forallE _ _ b bi _ =>
        if bi == .default then pure false
        else go k true b
      | _ => pure seenImp
  go 16 false ty

/-- Ensure `ty` is a valid type (`Sort ?u`), inserting any trailing implicit/instance arguments
    (e.g. `[UniformSpace F]` on `CompleteSpace F`) or `CoeSort` coercion via `Elab.V2.Coe`! -/
def ensureSortWithCoe (fuel : Nat) (ty : Ix.Expr) : IxElabM (Ix.Expr × Ix.Level) := do
  match ← observing? (ensureSort fuel ty) with
  | some u => return (ty, u)
  | none =>
    let tyOfTy ← inferType fuel ty
    if ← hasOnlyTrailingImplicitBinders fuel tyOfTy then
      let (tyImp, instGoals, _) ← insertImplicitArgs 16 ty tyOfTy []
      solveInstGoals fuel instGoals.reverse
      let tyInst ← instantiateMVars 16 tyImp
      if let some u ← observing? (ensureSort fuel tyInst) then
        return (tyInst, u)
    let ctx ← read
    let st ← get
    let ps := toPostponeStateForClasses st [Name.simple (str% "CoeSort")]
    match Ix.Frontend.Elab.V2.coerceToSortV2 ctx ps ty tyOfTy with
    | (some cRes, ps1) =>
      set ps1.metaState.elabState
      let u ← ensureSort fuel cRes.expr
      return (cRes.expr, u)
    | (none, _) =>
      let u ← ensureSort fuel ty
      return (ty, u)

/-- Unify corresponding pairs of expressions via `isDefEq`. -/
def unifyExprPairs (fuel : Nat) : List (Ix.Expr × Ix.Expr) → IxElabM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    let _ ← isDefEq fuel a b
    unifyExprPairs fuel rest

/-- Elaborate a `.field` or `.0` projection on an already-elaborated `baseExpr`. -/
def elabProjOnExpr (fuel : Nat) (baseExpr : Ix.Expr) (fieldStx : Stx) : IxElabM Ix.Expr := do
  -- 1. Numeric projection `base.0`, `base.1`, `base.2` (1-based `.1`/`.2` or 0-based `.0`)
  if Syntax.isOfKind fieldStx SyntaxKind.numLit then
    let nStr := Syntax.getAtomVal (Syntax.getArg fieldStx 0)
    let rawIdx := (parseNatLiteral nStr).getD 0
    let baseTy ← inferType fuel baseExpr
    let baseTyWhnf ← whnf fuel baseTy
    let (headFn, _) := getAppFnArgs baseTyWhnf
    match headFn with
    | .const structName _ _ =>
      let idx := if rawIdx > 0 then rawIdx - 1 else 0
      return Expr.mkProj structName idx baseExpr
    | _ =>
      throwElabError (str% "cannot project index from non-structure type") (some fieldStx)
  else
    let fieldId := Syntax.getId fieldStx
    let baseTy ← inferType fuel baseExpr
    let baseTyWhnf ← whnf fuel baseTy
    let (headFn, headArgs) := getAppFnArgs baseTyWhnf
    let st ← get
    match headFn with
    | .const typeName typeUnivs _ =>
      -- Check if `typeName` is a registered `structure` / `class` with field `fieldId`
      match st.env.structTable.get? typeName with
      | some sInfo =>
        match sInfo.fields.find? (fun f => f.fieldName == fieldId) with
        | some fInfo =>
          return Expr.mkProj typeName fInfo.fieldIdx baseExpr
        | none =>
          -- Generalized dot-notation: `<TypeName>.<fieldId>` applied to `baseExpr`
          let methodName :=
            let direct := Name.append typeName fieldId
            if st.env.contains direct then direct
            else match Name.splitMergeVariant? typeName with
              | some (origType, tag, []) =>
                let varMethod := Name.mkMergeVariant (Name.append origType fieldId) tag
                if st.env.contains varMethod then varMethod
                else
                  let origMethod := Name.append origType fieldId
                  if st.env.contains origMethod then origMethod else direct
              | _ => direct
          if st.env.contains methodName then
            let (mConst, mTy) ← mkConstWithFreshMVarLevels methodName
            let (applied, instGoals, _) ← insertImplicitArgs 16 mConst mTy []
            solveInstGoals fuel instGoals.reverse
            return Expr.mkApp applied baseExpr
          else
            -- Check inherited methods on `sInfo.parents` via `.to<Parent>` coercion
            let foundParent? := sInfo.parents.find? fun pName =>
              st.env.contains (Name.append pName fieldId)
            match foundParent? with
            | some pName =>
              let basePName := (Name.conflictOrigName? pName).getD pName
              let pShort := (Name.components basePName).getLastD (str% "")
              let toParentName := Name.mkStr typeName (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
              let coercedBase ←
                if st.env.contains toParentName then
                  let (tpConst, tpTy) ← mkConstWithFreshMVarLevels toParentName
                  let (tpApp, tpInsts, _) ← insertImplicitArgs 16 tpConst tpTy []
                  solveInstGoals fuel tpInsts.reverse
                  pure (Expr.mkApp tpApp baseExpr)
                else
                  pure baseExpr
              let pMethodName := Name.append pName fieldId
              let (mConst, mTy) ← mkConstWithFreshMVarLevels pMethodName
              let (applied, instGoals, _) ← insertImplicitArgs 16 mConst mTy []
              solveInstGoals fuel instGoals.reverse
              return Expr.mkApp applied coercedBase
            | none =>
              -- Fallback to `Elab.V2.DotNotation` (transitive parent fields, parent methods & smart param insertion!)
              let ctxNow ← read
              let ps := toPostponeStateLight st
              match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
              | (some dotRes, ps1) =>
                set ps1.metaState.elabState
                return dotRes.expr
              | (none, _) =>
                throwElabError (str% "unknown field or method on structure") (some fieldStx)
      | none =>
        -- Check if `<typeName>.<fieldId>` is a function/constructor
        let methodName :=
          let direct := Name.append typeName fieldId
          if st.env.contains direct then direct
          else match Name.splitMergeVariant? typeName with
            | some (origType, tag, []) =>
              let varMethod := Name.mkMergeVariant (Name.append origType fieldId) tag
              if st.env.contains varMethod then varMethod
              else
                let origMethod := Name.append origType fieldId
                if st.env.contains origMethod then origMethod else direct
            | _ => direct
        if st.env.contains methodName then
          let _ := typeUnivs
          let _ := headArgs
          let (mConst, mTy) ← mkConstWithFreshMVarLevels methodName
          let (applied, instGoals, _) ← insertImplicitArgs 16 mConst mTy []
          solveInstGoals fuel instGoals.reverse
          return Expr.mkApp applied baseExpr
        else
          -- Fallback to `Elab.V2.DotNotation` generalized method / parent projection
          let ctxNow ← read
          let ps := toPostponeStateLight st
          match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
          | (some dotRes, ps1) =>
            set ps1.metaState.elabState
            return dotRes.expr
          | (none, _) =>
            throwElabError (str% "unknown field on type") (some fieldStx)
    | .forallE .. =>
      -- Lean 4 function dot-notation: `f.Injective` → `Function.Injective f`, `f.Surjective`, etc.!
      let fnMethod := Name.append (Name.simple (str% "Function")) fieldId
      if st.env.contains fnMethod then
        let (mConst, mTy) ← mkConstWithFreshMVarLevels fnMethod
        let (applied, instGoals, _) ← insertImplicitArgs 16 mConst mTy []
        solveInstGoals fuel instGoals.reverse
        return Expr.mkApp applied baseExpr
      else
        throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
    | _ =>
      throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)

/-- First-order helper: apply a chain of field projections `fStrs` onto `curExpr` (zero closure param). -/
def applyFieldProjChain (fuel : Nat) : List String → Ix.Expr → IxElabM Ix.Expr
  | [], cur => pure cur
  | fStr :: rest, cur => do
    let cur' ← elabProjOnExpr fuel cur (Syntax.mkSimpleIdent (Name.simple fStr))
    applyFieldProjChain fuel rest cur'

/-- Split a hierarchical `Ix.Name` into `(rootComponentName, remainingFieldStrings)`. -/
def splitRootAndFields (n : Ix.Name) : Option (Ix.Name × List String) :=
  match Name.components n with
  | root :: rest@(_ :: _) => some (Name.simple root, rest)
  | _ => none

/-- Canonical Mathlib Unicode blackboard-bold & lattice notation aliases used when an
    identifier is not shadowed locally or bound directly in `env`. -/
def mathlibUnicodeIdentAlias? (env : IxElabEnv) (rawId : Ix.Name) : Option Ix.Name :=
  match rawId with
  | .str (.anonymous _) s _ =>
    let tryNames (cands : List Ix.Name) : Option Ix.Name :=
      cands.find? fun nm => env.contains nm
    if s == (str% "ℕ") then tryNames [Name.simple (str% "Nat")]
    else if s == (str% "ℤ") then tryNames [Name.simple (str% "Int")]
    else if s == (str% "ℚ") then tryNames [Name.simple (str% "Rat")]
    else if s == (str% "ℝ") then tryNames [Name.simple (str% "Real")]
    else if s == (str% "ℂ") then tryNames [Name.simple (str% "Complex")]
    else if s == (str% "ℝ≥0") then tryNames [Name.simple (str% "NNReal")]
    else if s == (str% "ℝ≥0∞") then tryNames [Name.simple (str% "ENNReal")]
    else if s == (str% "⊤") then tryNames [Name.mkStr2 (str% "Top") (str% "top"), Name.simple (str% "True")]
    else if s == (str% "⊥") then tryNames [Name.mkStr2 (str% "Bot") (str% "bot"), Name.simple (str% "False")]
    else if s == (str% "∅") then tryNames [Name.mkStr2 (str% "EmptyCollection") (str% "emptyCollection")]
    else if s == (str% "∞") then tryNames [Name.mkStr2 (str% "Top") (str% "top")]
    else if s == (str% "𝓝") then tryNames [Name.simple (str% "nhds")]
    else if s == (str% "π") then tryNames [Name.mkStr2 (str% "Real") (str% "pi")]
    else none
  | _ => none

/-- Resolve and elaborate an identifier (with optional explicit `.{u, v}` levels),
    returning both `(expr, type)` so callers never need to re-run `inferType`. -/
def elabIdentWithLevelsAndType (fuel : Nat) (idStx : Stx)
    (explicitLvls? : Option (Array Ix.Level)) : IxElabM (Ix.Expr × Ix.Expr) := withRef idStx do
  let rawId := Syntax.getId idStx
  let ctx ← read
  let st ← get
  -- 1. Check local context for exact match
  match ctx.lctx.findUserName? rawId with
  | some decl =>
    return (Expr.mkFVar decl.fvarId, decl.type)
  | none =>
    -- 2. Check if `rawId` is `localVar.field1.field2` where `localVar` is in `ctx.lctx`
    match splitRootAndFields rawId with
    | some (rootName, fieldStrs) =>
      match ctx.lctx.findUserName? rootName with
      | some rootDecl =>
        let curExpr ← applyFieldProjChain fuel fieldStrs (Expr.mkFVar rootDecl.fvarId)
        let curTy ← inferType fuel curExpr
        return (curExpr, curTy)
      | none =>
        -- Fall through to global constant resolution
        let resolved := resolveIdentInScope ctx.scope ctx.modIdx (fun n => st.env.contains n) rawId
        let mappedResolved :=
          if st.env.contains resolved then resolved
          else match ctx.modIdx.importMap.lookupName? resolved <|> st.env.importMap.lookupName? resolved with
            | some addr =>
              (st.env.constOrder.find? fun nm =>
                Name.computeHash nm == addr || st.env.importMap.lookupName? nm == some addr).getD resolved
            | none => resolved
        if st.env.contains mappedResolved then
          match explicitLvls? with
          | some lvls =>
            let cExpr := Expr.mkConst mappedResolved lvls
            let cTy ← inferType fuel cExpr
            return (cExpr, cTy)
          | none =>
            mkConstWithFreshMVarLevels mappedResolved
        else
          throwElabError (str% "unknown identifier") (some idStx)
    | none =>
      -- 3. Global constant resolution in `scope`
      let resolved := resolveIdentInScope ctx.scope ctx.modIdx (fun n => st.env.contains n) rawId
      let mappedResolved :=
        if st.env.contains resolved then resolved
        else match ctx.modIdx.importMap.lookupName? resolved <|> st.env.importMap.lookupName? resolved with
          | some addr =>
            (st.env.constOrder.find? fun nm =>
              Name.computeHash nm == addr || st.env.importMap.lookupName? nm == some addr).getD resolved
          | none => (mathlibUnicodeIdentAlias? st.env rawId).getD resolved
      if st.env.contains mappedResolved then
        match explicitLvls? with
        | some lvls =>
          let cExpr := Expr.mkConst mappedResolved lvls
          let cTy ← inferType fuel cExpr
          return (cExpr, cTy)
        | none =>
          mkConstWithFreshMVarLevels mappedResolved
      else if rawId == Name.simple (str% "true") && st.env.contains (Name.mkStr2 (str% "Bool") (str% "true")) then
        return (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[],
                Expr.mkConst (Name.simple (str% "Bool")) #[])
      else if rawId == Name.simple (str% "false") && st.env.contains (Name.mkStr2 (str% "Bool") (str% "false")) then
        return (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[],
                Expr.mkConst (Name.simple (str% "Bool")) #[])
      else
        throwElabError (str% "unknown identifier") (some idStx)

/-- Resolve and elaborate an identifier (with optional explicit `.{u, v}` levels). -/
def elabIdentWithLevels (fuel : Nat) (idStx : Stx) (explicitLvls? : Option (Array Ix.Level)) :
    IxElabM Ix.Expr := do
  let (e, _) ← elabIdentWithLevelsAndType fuel idStx explicitLvls?
  return e

/-! ## Implicit Argument Insertion & Expected Type Coercion -/

/-- Ensure `ty` is a `Sort`, skipping redundant re-checks on `.forallE` nodes whose
    domain and codomain were already checked when constructed. -/
def ensureSortIfNotForall (fuel : Nat) (ty : Ix.Expr) : IxElabM Unit :=
  match stripMData ty with
  | .forallE _ _ _ _ _ => return ()
  | _                  => do let _ ← ensureSort fuel ty

def findBuiltinArithOp? (sym : String) : Option Ix.Name :=
  if sym == (str% "=")        then some (Name.simple (str% "Eq"))
  else if sym == (str% "≠")   then some (Name.simple (str% "Ne"))
  else if sym == (str% "+")   then some (Name.mkStr2 (str% "HAdd") (str% "hAdd"))
  else if sym == (str% "-")   then some (Name.mkStr2 (str% "HSub") (str% "hSub"))
  else if sym == (str% "*")   then some (Name.mkStr2 (str% "HMul") (str% "hMul"))
  else if sym == (str% "/")   then some (Name.mkStr2 (str% "HDiv") (str% "hDiv"))
  else if sym == (str% "%")   then some (Name.mkStr2 (str% "HMod") (str% "hMod"))
  else if sym == (str% "^")   then some (Name.mkStr2 (str% "HPow") (str% "hPow"))
  else if sym == (str% "++")  then some (Name.mkStr2 (str% "HAppend") (str% "hAppend"))
  else if sym == (str% "::")  then some (Name.mkStr2 (str% "List") (str% "cons"))
  else none

def findBuiltinCmpLogicOp? (sym : String) : Option Ix.Name :=
  if sym == (str% "==")       then some (Name.mkStr2 (str% "BEq") (str% "beq"))
  else if sym == (str% "!=")  then some (Name.mkStr2 (str% "BEq") (str% "bne"))
  else if sym == (str% "<")   then some (Name.mkStr2 (str% "LT") (str% "lt"))
  else if sym == (str% "≤") || sym == (str% "<=") then some (Name.mkStr2 (str% "LE") (str% "le"))
  else if sym == (str% ">")   then some (Name.mkStr2 (str% "GT") (str% "gt"))
  else if sym == (str% "≥") || sym == (str% ">=") then some (Name.mkStr2 (str% "GE") (str% "ge"))
  else if sym == (str% "&&")  then some (Name.simple (str% "and"))
  else if sym == (str% "||")  then some (Name.simple (str% "or"))
  else if sym == (str% "∧") || sym == (str% "/\\") then some (Name.simple (str% "And"))
  else if sym == (str% "∨") || sym == (str% "\\/") then some (Name.simple (str% "Or"))
  else if sym == (str% "↔") || sym == (str% "<->") then some (Name.simple (str% "Iff"))
  else none

def findBuiltinMonadOp? (sym : String) : Option Ix.Name :=
  if sym == (str% "×")        then some (Name.simple (str% "Prod"))
  else if sym == (str% "∘")   then some (Name.mkStr2 (str% "Function") (str% "comp"))
  else if sym == (str% "<|>") then some (Name.mkStr2 (str% "HOrElse") (str% "hOrElse"))
  else if sym == (str% ">>")  then some (Name.mkStr2 (str% "HAndThen") (str% "hAndThen"))
  else if sym == (str% ">>=") then some (Name.mkStr2 (str% "Bind") (str% "bind"))
  else if sym == (str% "<$>") then some (Name.mkStr2 (str% "Functor") (str% "map"))
  else if sym == (str% "<*>") then some (Name.mkStr2 (str% "Seq") (str% "seq"))
  else none

/-- Fast pure lookup for built-in binary operators without rebuilding `defaultParserEnv`. -/
def findBuiltinOpTarget? (sym : String) : Option Ix.Name :=
  match findBuiltinArithOp? sym with
  | some n => some n
  | none =>
    match findBuiltinCmpLogicOp? sym with
    | some n => some n
    | none => findBuiltinMonadOp? sym

/-- Concise, pure pretty-printer for `Ix.Expr` in error messages (avoids `Repr Ix.Expr`). -/
def ppExprShort : Nat → Ix.Expr → String
  | 0, _ => (str% "...")
  | _, .bvar i _ => s!"#{i}"
  | _, .fvar n _ => Name.toStringTotal n
  | _, .mvar n _ => s!"?{Name.toStringTotal n}"
  | _, .sort _ _ => (str% "Sort")
  | _, .const n _ _ => Name.toStringTotal n
  | fuel + 1, .app f a _ => s!"({ppExprShort fuel f} {ppExprShort fuel a})"
  | fuel + 1, .lam n t b _ _ => s!"(fun {Name.toStringTotal n} : {ppExprShort fuel t} => {ppExprShort fuel b})"
  | fuel + 1, .forallE n t b _ _ =>
    if Name.isAnonymous n then s!"({ppExprShort fuel t} → {ppExprShort fuel b})"
    else s!"(({Name.toStringTotal n} : {ppExprShort fuel t}) → {ppExprShort fuel b})"
  | fuel + 1, .letE n _ v b _ _ => s!"(let {Name.toStringTotal n} := {ppExprShort fuel v}; {ppExprShort fuel b})"
  | _, .lit (.natVal n) _ => s!"{n}"
  | _, .lit (.strVal s) _ => s!"\"{s}\""
  | fuel + 1, .mdata _ x _ => ppExprShort fuel x
  | fuel + 1, .proj s i x _ => s!"{ppExprShort fuel x}.{Name.toStringTotal s}.{i}"

/-- Check that `expr` with already-computed type `actualTy` is definitionally equal to `expectedType`. -/
def ensureHasKnownType (fuel : Nat) (stx : Stx) (expr : Ix.Expr)
    (actualTy : Ix.Expr) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  match expectedType? with
  | none => instantiateMVars 16 expr
  | some expTy =>
    let expTyWhnf ← whnfForall fuel expTy
    -- If `expTyWhnf` is NOT an implicit forall, peel implicit binders on `actualTy`
    let shouldPeelImplicits : Bool := match stripMData expTyWhnf with
      | .forallE _ _ _ bi _ => bi == .default
      | _                   => true
    let (expr', instGoals, actualTy') ←
      if shouldPeelImplicits then insertImplicitArgs 16 expr actualTy []
      else pure (expr, [], actualTy)
    let ok ← isDefEq fuel actualTy' expTy
    if !ok then
      let actNorm ← instantiateMVars 16 actualTy'
      let expNorm ← instantiateMVars 16 expTy
      let actWhnf ← whnf fuel actNorm
      let expWhnf ← whnf fuel expNorm
      let st ← get
      -- 1. Try parent structure subobject coercion (`<Child>.to<Parent> expr'`)
      let parentCoerced? : Option Ix.Expr ← do
        let (actHead, _) := getAppFnArgs actWhnf
        let (expHead, _) := getAppFnArgs expWhnf
        match actHead, expHead with
        | .const actStruct _ _, .const expStruct _ _ =>
          match st.env.structTable.get? actStruct with
          | some sInfo =>
            if sInfo.parents.contains expStruct then
              let pShort := (Name.components expStruct).getLastD (str% "")
              let toParentName := Name.mkStr actStruct (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
              if st.env.contains toParentName then
                let (tpConst, tpTy) ← mkConstWithFreshMVarLevels toParentName
                let (tpApp, tpInsts, tpAfterTy) ← insertImplicitArgs 16 tpConst tpTy []
                match stripMData (← whnf fuel tpAfterTy) with
                | .forallE _ d b _ _ =>
                  let dOk ← isDefEq fuel actNorm d
                  let coerced := Expr.mkApp tpApp expr'
                  let retTy := instantiate1 b expr'
                  let rOk ← isDefEq fuel retTy expTy
                  if dOk && rOk then
                    solveInstGoals fuel tpInsts.reverse
                    pure (some coerced)
                  else pure none
                | _ => pure none
              else pure none
            else pure none
          | none => pure none
        | _, _ => pure none
      match parentCoerced? with
      | some coerced =>
        solveInstGoals fuel instGoals.reverse
        return (← instantiateMVars 16 coerced)
      | none =>
        -- 2. Try `Coe.coe` typeclass coercion (`@Coe.coe α β inst expr'`)
        let coeFnName := Name.mkStr2 (str% "Coe") (str% "coe")
        let coeClsName := Name.simple (str% "Coe")
        let coeCoerced? : Option Ix.Expr ←
          if st.env.contains coeFnName && st.env.contains coeClsName then do
            let (coeConst, coeTy) ← mkConstWithFreshMVarLevels coeFnName
            let (coeApp, coeInsts, coeAfterTy) ← insertImplicitArgs 16 coeConst coeTy []
            match stripMData (← whnf fuel coeAfterTy) with
            | .forallE _ dom b _ _ =>
              let dOk ← isDefEq fuel actNorm dom
              let coerced := Expr.mkApp coeApp expr'
              let retTy := instantiate1 b expr'
              let rOk ← isDefEq fuel retTy expTy
              if dOk && rOk then
                let allSolved ← solveAllInstGoals fuel coeInsts.reverse
                if allSolved then pure (some coerced) else pure none
              else pure none
            | _ => pure none
          else pure none
        match coeCoerced? with
        | some coerced =>
          solveInstGoals fuel instGoals.reverse
          return (← instantiateMVars 16 coerced)
        | none =>
          -- 2b. Lean 4 `Bool → Prop` (`b ↦ Eq b Bool.true`) canonical coercion!
          let boolConst := Expr.mkConst (Name.simple (str% "Bool")) #[]
          if actWhnf == boolConst && expWhnf == Expr.mkProp &&
             st.env.contains (Name.simple (str% "Eq")) &&
             st.env.contains (Name.mkStr2 (str% "Bool") (str% "true")) then
            solveInstGoals fuel instGoals.reverse
            let eqTrue := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[Level.mkSucc Level.mkZero])
              #[boolConst, expr', Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[]]
            return (← instantiateMVars 16 eqTrue)
          -- 3. Full Lean 4.37 coercion hierarchy (`CoeT`/`CoeHTCT`/`CoeTC`/`CoeOut`/`CoeHead`/`CoeTail`/`CoeFun`/`CoeSort` + BFS chains!)
          --    Skip BFS coercion search when either type is still an unassigned MVar or has a `.forallE`/`.sort` mismatch without coercions.
          let ctxNow ← read
          let stNow ← get
          let hasAnyCoeInst := coeClassSeeds.any fun c => !(stNow.env.instancesByClass.get? c |>.getD []).isEmpty
          let actIsArrow := match stripMData actWhnf with | .forallE .. => true | _ => false
          if !hasAnyCoeInst || hasExprMVar actWhnf || hasExprMVar expWhnf || actIsArrow then
            throwElabError (str% "type mismatch") (some stx)
          else
            let ps := toPostponeStateForClassesCap stNow coeClassSeeds 8 48
            match Ix.Frontend.Elab.V2.coerceTermV2 ctxNow ps expr' actNorm expNorm false with
            | (some cRes, ps1) =>
              set ps1.metaState.elabState
              solveInstGoals fuel instGoals.reverse
              return (← instantiateMVars 16 cRes.expr)
            | (none, _) =>
              throwElabError (str% "type mismatch") (some stx)
    solveInstGoals fuel instGoals.reverse
    instantiateMVars 16 expr'

/-- Check that `expr` has type definitionally equal to `expectedType` (inserting trailing
    implicit arguments if `expr`'s type has leading implicit binders while `expectedType` does not). -/
def ensureHasType (fuel : Nat) (stx : Stx) (expr : Ix.Expr)
    (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  match expectedType? with
  | none => instantiateMVars 16 expr
  | some _ =>
    let actualTy ← inferType fuel expr
    ensureHasKnownType fuel stx expr actualTy expectedType?

/-! ## Core Bidirectional Term Elaborator (`elabTerm`) -/

/-- Flatten nested `SyntaxKind.appTerm` nodes into `(headStx, #[arg₁, ..., argₙ])`,
    unpacking multi-arg `nullKind` nodes produced by Mathlib bracket delimiters (`⁅x, y⁆`, `‖x‖`, `⟪x, y⟫`). -/
def flattenAppSyntax : Nat → Stx → List Stx → Stx × Array Stx
  | 0, stx, acc => (stx, Array.mk acc)
  | fuel + 1, stx@(.node _ k args), acc =>
    if k == SyntaxKindF.appTerm && args.size == 2 then
      let fnS := Syntax.listGetD args.toList 0 .missing
      let argS := Syntax.listGetD args.toList 1 .missing
      let acc' :=
        if Syntax.isOfKindF argS SyntaxKindF.nullKind then
          (Syntax.getArgs argS).toList ++ acc
        else
          argS :: acc
      flattenAppSyntax fuel fnS acc'
    else
      (stx, Array.mk acc)
  | _, stx, acc => (stx, Array.mk acc)

/-- A single flattened binder variable with its optional syntax domain, `BinderInfo`, and `BinderContract`. -/
structure FlatBinderItem where
  name       : Ix.Name
  typeStx?   : Option Stx
  binderInfo : Lean.BinderInfo
  contract   : Ixon.BinderContract

def flattenBinderGroupNames (grp : ParsedBinderGroup) :
    List Ix.Name → List FlatBinderItem → List FlatBinderItem
  | [], rev => rev
  | nm :: rest, rev =>
    flattenBinderGroupNames grp rest
      ({ name := nm, typeStx? := grp.typeStx?, binderInfo := grp.binderInfo, contract := grp.contract } :: rev)

def flattenBinderGroupsAcc : List ParsedBinderGroup → List FlatBinderItem → List FlatBinderItem
  | [], rev => rev.reverse
  | grp :: rest, rev => flattenBinderGroupsAcc rest (flattenBinderGroupNames grp grp.names.toList rev)

/-- Flatten a list of `ParsedBinderGroup`s into a flat list of `FlatBinderItem`s (first-order). -/
def flattenBinderGroups (groups : List ParsedBinderGroup) : List FlatBinderItem :=
  flattenBinderGroupsAcc groups []

/-- Non-CPS elaboration of a flat list of `FlatBinderItem`s returning `(fvarIds, extendedCtx)`. -/
def elabFlatBinderItemsDirect (elabTermRec : Stx → Option Ix.Expr → IxElabM Ix.Expr) :
    List FlatBinderItem → List Ix.Name → ElabContext → ElabState → ElabRes (Array Ix.Name × ElabContext)
  | [], revFVars, ctx, st => .ok (Array.mk revFVars.reverse, ctx) st
  | item :: restItems, revFVars, ctx, st =>
    let domRes : ElabRes Ix.Expr := match item.typeStx? with
      | some tyStx =>
        match elabTermRec tyStx none ctx st with
        | .error e => .error e
        | .ok ty st1 =>
          match ensureSortPure ctx st1 32 ty with
          | .ok _ st2 => .ok ty st2
          | .error e =>
            match ensureSortWithCoe 32 ty ctx st1 with
            | .ok (coercedTy, _) st2 => .ok coercedTy st2
            | .error _ => .error e
      | none =>
        let (u, st1) := mkFreshTypeStarLevelMVarPure st
        let (mv, st2) := mkFreshExprMVarPure ctx st1 (Expr.mkSort u) item.name
        .ok mv st2
    match domRes with
    | .error e => .error e
    | .ok domTy st' =>
      let (fvId, _, ctx', st'') := pushLocalDeclPure ctx st' item.name domTy item.binderInfo item.contract none none false
      elabFlatBinderItemsDirect elabTermRec restItems (fvId :: revFVars) ctx' st''

/-- Elaborate a sequence of `ParsedBinderGroup`s, running `k fvarIds` inside the extended `LocalContext`. -/
@[inline] def elabBinderGroups (elabTermRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (groups : List ParsedBinderGroup) (accFVars : Array Ix.Name) (k : Array Ix.Name → IxElabM α) : IxElabM α :=
  fun ctx st =>
    match elabFlatBinderItemsDirect elabTermRec (flattenBinderGroups groups) accFVars.toList.reverse ctx st with
    | .error e => .error e
    | .ok (fvars, ctx') st' => k fvars ctx' st'

def decodePatternVarsLoop : List Stx → List Ix.Name → Array Ix.Name
  | [], rev => Array.mk rev.reverse
  | a :: rest, rev =>
    let nm :=
      if Syntax.isOfKind a SyntaxKind.holeTerm || Syntax.getAtomVal a == (str% "_") then Name.mkAnon
      else Syntax.getId a
    decodePatternVarsLoop rest (nm :: rev)

/-- Extract constructor pattern `(ctorName?, boundVarNames)` from a pattern `Syntax` (first-order). -/
def decodeConstructorPattern (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (pat : Stx) : Option (Ix.Name × Array Ix.Name) :=
  let (headStx, argStxs) := flattenAppSyntax 256 pat []
  if Syntax.isOfKind headStx SyntaxKind.numLit then
    let nStr := Syntax.getAtomVal (Syntax.getArg headStx 0)
    match parseNatLiteral nStr with
    | some n =>
      if Nat.beq n 0 then some (Name.mkStr2 (str% "Nat") (str% "zero"), #[]) else none
    | none => none
  else
    match headStx with
    | .ident _ _ idF =>
      let id := FName.toIxName idF
      let resolved := resolveIdentInScopeMap scope modIdx env.consts id
      if env.isCtor resolved || modIdx.isModuleCtor resolved then
        some (resolved, decodePatternVarsLoop argStxs.toList [])
      else
        none
    | _ => none

/-! ## Structural Recursion Lowering (`casesOn` -> `recOn`) -/

def exprListIdxOf? (target : Ix.Expr) : Nat → List Ix.Expr → Option Nat
  | _, [] => none
  | idx, x :: rest => if x == target then some idx else exprListIdxOf? target (idx + 1) rest

/-- If a single recursive definition or `let rec` / `where` binding `fnName`'s value is a lambda
    chain whose body calls `<Ind>.casesOn ... minor_0 ... minor_{m-1}` on one of its parameter
    binders, and a minor calls `fnName` (as either `.const fnName` or `.fvar fnName`) on a
    recursive field of that constructor, lower the `<Ind>.casesOn` call into `<Ind>.recOn`
    (generalizing the motive over any trailing accumulator parameters after `majorParamPos`)
    so that the definition is 100% self-reference-free and reduces in the kernel via ι-reduction (`rfl`)!
    100% first-order (zero `Id.run do` / `idxOf?`). -/
def tryLowerStructuralRecToRecOn (env : IxElabEnv) (fnName : Ix.Name)
    (value : Ix.Expr) : Ix.Expr :=
  -- Peel leading `.lam` binders into fresh FVars via structural recursion on `fuel`
  let rec peelLams : Nat → Nat → Ix.Expr → Array AuxLocalDecl → Array Ix.Expr →
      Ix.Expr × Array AuxLocalDecl × Array Ix.Expr
    | 0, _, cur, decls, fvars => (cur, decls, fvars)
    | fuel + 1, idx, cur, decls, fvars =>
      match stripMData cur with
      | .lam nm dom body bi _ =>
        let (fvId, fvExpr) := mkAuxFVar (str% "srl") idx
        let cur' := instantiate1 body fvExpr
        let decl : AuxLocalDecl := { fvarId := fvId, binderName := nm, domain := dom, binderInfo := bi }
        peelLams fuel (idx + 1) cur' (decls.push decl) (fvars.push fvExpr)
      | _ => (cur, decls, fvars)
  let (cur, lamDecls, lamFVars) := peelLams 32 0 value #[] #[]
  let (headFn, headArgs) := getAppFnArgs cur
  match headFn with
  | .const cName cUnivs _ =>
    let comps := Name.components cName
    if comps.getLast? != some (str% "casesOn") then value
    else
    let indName := Name.fromComponents comps.dropLast
    match env.find? indName with
    | some (.inductInfo ival) =>
      let recOnName := Name.mkStr indName (str% "recOn")
      if !env.contains recOnName then value
      else
      let nParams := ival.numParams
      let nIndices := ival.numIndices
      let nCtors := ival.ctors.size
      let majorPos := nParams + 1 + nIndices
      if headArgs.size != majorPos + 1 + nCtors then value
      else
      let majorArg := headArgs.getD majorPos cur
      match exprListIdxOf? majorArg 0 lamFVars.toList with
      | none => value
      | some majorParamPos =>
        let extraDecls := Stx.arraySlice lamDecls (majorParamPos + 1) lamDecls.size
        let extraFVars := Stx.arraySlice lamFVars (majorParamPos + 1) lamFVars.size
        let origMotive := headArgs.getD nParams cur
        let genMotive :=
          if extraDecls.isEmpty then origMotive
          else match stripMData origMotive with
            | .lam nm dom body bi _ =>
              Expr.mkLam nm dom (closeForalls extraDecls body) bi
            | _ => origMotive
        let rec peelMinorFields (cidx : Nat) :
            Nat → Nat → Ix.Expr → List AuxLocalDecl → List Ix.Expr →
            Ix.Expr × Array AuxLocalDecl × Array Ix.Expr
          | 0, _, mCur, revDs, revFVs => (mCur, Array.mk revDs.reverse, Array.mk revFVs.reverse)
          | rem + 1, fIdx, mCur, revDs, revFVs =>
            match stripMData mCur with
            | .lam nm dom body bi _ =>
              let (fvId, fvExpr) := mkAuxFVar (str% "srf") (cidx * 64 + fIdx)
              peelMinorFields cidx rem (fIdx + 1) (instantiate1 body fvExpr)
                ({ fvarId := fvId, binderName := nm, domain := dom, binderInfo := bi } :: revDs)
                (fvExpr :: revFVs)
            | _ => peelMinorFields cidx rem (fIdx + 1) mCur revDs revFVs
        let rec collectRecFieldIhs (cidx : Nat) :
            List AuxLocalDecl → List Ix.Expr → Nat →
            List AuxLocalDecl → NameMap Ix.Expr →
            Array AuxLocalDecl × NameMap Ix.Expr
          | [], _, _, revIhs, rMap => (Array.mk revIhs.reverse, rMap)
          | fDecl :: restDs, fVars, fIdx, revIhs, rMap =>
            let (fVar, restFVs) := match fVars with
              | v :: vs => (v, vs)
              | [] => (cur, [])
            let (fDomHead, _) := getAppFnArgs fDecl.domain
            match fDomHead with
            | .const dNm _ _ =>
              if dNm == indName then
                let (ihId, ihExpr) := mkAuxFVar (str% "srih") (cidx * 64 + fIdx)
                let ihDom := Expr.mkBeta (Expr.mkApp genMotive fVar)
                collectRecFieldIhs cidx restDs restFVs (fIdx + 1)
                  ({ fvarId := ihId, binderName := Name.simple (str% "ih"), domain := ihDom } :: revIhs)
                  (rMap.insert fDecl.fvarId ihExpr)
              else
                collectRecFieldIhs cidx restDs restFVs (fIdx + 1) revIhs rMap
            | _ =>
              collectRecFieldIhs cidx restDs restFVs (fIdx + 1) revIhs rMap
        let rec rewriteSelfCalls (recFieldMap : NameMap Ix.Expr) : Ix.Expr → Bool × Ix.Expr
          | .app f a _ =>
            let (c1, f') := rewriteSelfCalls recFieldMap f
            let (c2, a') := rewriteSelfCalls recFieldMap a
            let curApp := Expr.mkApp f' a'
            let (fnH, fnAs) := getAppFnArgs curApp
            let isSelfHead := match fnH with
              | .const nm _ _ => nm == fnName
              | .fvar fvId _  => fvId == fnName
              | _             => false
            if isSelfHead && fnAs.size == lamFVars.size then
              let argAtMaj := fnAs.getD majorParamPos f'
              match stripMData argAtMaj with
              | .fvar fvId _ =>
                match recFieldMap.get? fvId with
                | some ihExpr =>
                  let trailingArgs := Stx.arraySlice fnAs (majorParamPos + 1) fnAs.size
                  (true, Expr.mkAppN ihExpr trailingArgs)
                | none => (c1 || c2, curApp)
              | _ => (c1 || c2, curApp)
            else
              (c1 || c2, curApp)
          | .lam nm t b bi _ =>
            let (c1, t') := rewriteSelfCalls recFieldMap t
            let (c2, b') := rewriteSelfCalls recFieldMap b
            (c1 || c2, Expr.mkLam nm t' b' bi)
          | .forallE nm t b bi _ =>
            let (c1, t') := rewriteSelfCalls recFieldMap t
            let (c2, b') := rewriteSelfCalls recFieldMap b
            (c1 || c2, Expr.mkForallE nm t' b' bi)
          | .letE nm t v b nd _ =>
            let (c1, t') := rewriteSelfCalls recFieldMap t
            let (c2, v') := rewriteSelfCalls recFieldMap v
            let (c3, b') := rewriteSelfCalls recFieldMap b
            (c1 || c2 || c3, Expr.mkLetE nm t' v' b' nd)
          | .proj nm i s _ =>
            let (c1, s') := rewriteSelfCalls recFieldMap s
            (c1, Expr.mkProj nm i s')
          | .mdata md x _ =>
            let (c1, x') := rewriteSelfCalls recFieldMap x
            (c1, Expr.mkMData md x')
          | other => (false, other)
        let rec rewriteCtorsLoop :
            List Ix.Name → Nat → Bool → List Ix.Expr → Option (Bool × Array Ix.Expr)
          | [], _, changed, revMinors => some (changed, Array.mk revMinors.reverse)
          | ctorName :: restCtors, cidx, changed, revMinors =>
            let minorExpr := headArgs.getD (majorPos + 1 + cidx) cur
            match env.find? ctorName with
            | some (.ctorInfo cval) =>
              let (mCur, fDecls, fFVars) := peelMinorFields cidx cval.numFields 0 minorExpr [] []
              let (ihDecls, recFieldMap) := collectRecFieldIhs cidx fDecls.toList fFVars.toList 0 [] NameMap.empty
              let (didRewrite, mCur') := rewriteSelfCalls recFieldMap mCur
              let newMinor := closeLambdas (fDecls ++ ihDecls ++ extraDecls) mCur'
              rewriteCtorsLoop restCtors (cidx + 1) (changed || didRewrite) (newMinor :: revMinors)
            | _ => none
        match rewriteCtorsLoop ival.ctors.toList 0 false [] with
        | none => value
        | some (changed, newMinors) =>
          if !changed then value
          else
            let params := Stx.arraySlice headArgs 0 nParams
            let indicesAndMaj := Stx.arraySlice headArgs (nParams + 1) (majorPos + 1)
            let prefixArgs := params ++ #[genMotive] ++ indicesAndMaj
            let recOnCall := Expr.mkAppN (Expr.mkConst recOnName cUnivs) (prefixArgs ++ newMinors)
            let fullBody := Expr.mkAppN recOnCall extraFVars
            closeLambdas (Stx.arraySlice lamDecls 0 (majorParamPos + 1) ++ extraDecls) fullBody
    | _ => value
  | _ => value
where
  /-- Beta-reduce a single `(λ x => body) arg` application if `fn` is a lambda. -/
  Expr.mkBeta : Ix.Expr → Ix.Expr
    | .app (.lam _ _ b _ _) a _ => instantiate1 b a
    | other => other

/-- Helper: elaborate `fun binders => body`. -/
def elabTermFun (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let bindersNode := args.getD 1 .missing
  let bodyStx     := args.getD 3 .missing
  let groups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
  let items := flattenBinderGroups groups
  let rec elabFunItems (remItems : List FlatBinderItem) (curExp? : Option Ix.Expr)
      (curFVars : Array Ix.Name) : IxElabM Ix.Expr := do
    match remItems with
    | [] =>
      let bodyExpr ← elabRec bodyStx curExp?
      mkLambdaFVars curFVars bodyExpr
    | item :: restItems =>
      let (expDom?, nextExpFn?) ← match curExp? with
        | some eTy =>
          let eTyW ← whnf 32 eTy
          match stripMData eTyW with
          | .forallE _ d b _ _ => pure (some d, some b)
          | _                  => pure (none, none)
        | none => pure (none, none)
      let domTy ← match item.typeStx? with
        | some tyStx =>
          let t ← elabRec tyStx none
          let _ ← ensureSort 32 t
          if let some expD := expDom? then
            let _ ← isDefEq 32 t expD
          pure t
        | none =>
          match expDom? with
          | some expD => pure expD
          | none =>
            let u ← mkFreshLevelMVar
            mkFreshExprMVar (Expr.mkSort u) item.name
      withLocalDecl item.name domTy item.binderInfo item.contract fun fvId fvExpr => do
        let nextExp? := nextExpFn?.map fun b => instantiate1 b fvExpr
        elabFunItems restItems nextExp? (curFVars.push fvId)
  let lamExpr ← elabFunItems items expectedType? #[]
  ensureHasType fuel stx lamExpr expectedType?

/-- Helper: elaborate `let` and `let @[borrow]`. -/
def elabTermLet (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (kind : Ix.Name) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let isBorrow := kind == SyntaxKind.letBorrowTerm
  let bPrefNode   := if isBorrow then args.getD 2 .missing else args.getD 1 .missing
  let idStx       := if isBorrow then args.getD 3 .missing else args.getD 2 .missing
  let bindersNode := if isBorrow then args.getD 4 .missing else args.getD 3 .missing
  let optTyNode   := if isBorrow then args.getD 5 .missing else args.getD 4 .missing
  let valStx      := if isBorrow then args.getD 7 .missing else args.getD 6 .missing
  let bodyStx     := if isBorrow then args.getD 9 .missing else args.getD 8 .missing

  let letName :=
    let id := Syntax.getId idStx
    if Name.isAnonymous id then Name.simple (str% "x") else id
  let bParsed := decodeContractPrefix bPrefNode
  let (vParsed, optTyStx?) :=
    if Syntax.getNumArgs optTyNode >= 3 then
      let vp := decodeContractPrefix (Syntax.getArg optTyNode 1)
      (vp, some (Syntax.getArg optTyNode 2))
    else
      ({}, none)
  let merged := mergeParsedContracts bParsed vParsed
  let isBorrowMode := isBorrow || merged.isBorrow
  let binderContract : Ixon.BinderContract :=
    if isBorrowMode then
      { uses := merged.uses.getD .many, value := .localShared }
    else
      merged.toBinderContract
  let letKind : Ixon.LetKind := if isBorrowMode then .borrowShared else .value
  let paramGroups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
  let (letTy, letVal) ← elabBinderGroups elabRec paramGroups #[] fun fvars => do
    let expValTy? ← match optTyStx? with
      | some tyStx =>
        let t ← elabRec tyStx none
        let _ ← ensureSort 32 t
        pure (some t)
      | none => pure none
    let vExpr ← elabRec valStx expValTy?
    let vTy ← match expValTy? with
      | some t => pure t
      | none   => inferType fuel vExpr
    let fullTy ← mkForallFVars fvars vTy
    let fullVal ← mkLambdaFVars fvars vExpr
    return (fullTy, fullVal)
  withLetDecl letName letTy letVal binderContract letKind false fun fvId _ => do
    let bodyExpr ← elabRec bodyStx expectedType?
    let nonDep := !containsFVar fvId bodyExpr
    let absBody := abstractFVar fvId bodyExpr
    let lc : Ixon.LetContract := { nonDep, kind := letKind, binder := binderContract }
    modify fun st => { st with localLetContracts := st.localLetContracts.push lc }
    let letExpr := Expr.mkLetContract letName letTy letVal absBody nonDep binderContract letKind
    ensureHasType fuel stx letExpr expectedType?

/-- Helper: elaborate `let rec`. -/
def elabTermLetRec (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let bPrefNode   := args.getD 2 .missing
  let idStx       := args.getD 3 .missing
  let bindersNode := args.getD 4 .missing
  let optTyNode   := args.getD 5 .missing
  let valStx      := args.getD 7 .missing
  let bodyStx     := args.getD 9 .missing
  let letName :=
    let id := Syntax.getId idStx
    if Name.isAnonymous id then Name.simple (str% "recFn") else id
  let bParsed := decodeContractPrefix bPrefNode
  let (vParsed, optTyStx?) :=
    if Syntax.getNumArgs optTyNode >= 3 then
      let vp := decodeContractPrefix (Syntax.getArg optTyNode 1)
      (vp, some (Syntax.getArg optTyNode 2))
    else
      ({}, none)
  let merged := mergeParsedContracts bParsed vParsed
  let binderContract : Ixon.BinderContract := merged.toBinderContract
  let paramGroups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
  let letTy ← elabBinderGroups elabRec paramGroups #[] fun fvars => do
    let retTy ← match optTyStx? with
      | some tyStx =>
        let t ← elabRec tyStx none
        let _ ← ensureSortIfNotForall 32 t
        pure t
      | none =>
        let u ← mkFreshLevelMVar
        mkFreshExprMVar (Expr.mkSort u)
    mkForallFVars fvars retTy
  let (letTyInst, letVal) ← withLocalDecl letName letTy .default binderContract fun recFvId _ => do
    let rawVal ← elabBinderGroups elabRec paramGroups #[] fun fvars => do
      let expValTy? ← match optTyStx? with
        | some tyStx =>
          let t ← elabRec tyStx none
          let _ ← ensureSortIfNotForall 32 t
          pure (some t)
        | none => pure none
      let vExpr ←
        if Syntax.isOfKind valStx SyntaxKind.nullKind then
          let ctxNow ← read
          let rec stxMentions (nm : Ix.Name) (fuelM : Nat) (s : Stx) : Bool :=
            match fuelM with
            | 0 => false
            | f + 1 =>
              match s with
              | .ident _ _ idF => FName.toIxName idF == nm
              | .node _ _ as    => as.any (stxMentions nm f)
              | _               => false
          let targetFvId? :=
            (fvars.find? fun fvId =>
              match ctxNow.lctx.findFVar? fvId with
              | some d => d.binderInfo == .default && !stxMentions d.userName 64 valStx
              | none   => false).orElse (fun _ => fvars.back?)
          match targetFvId? with
          | some lastFvId =>
            let lastName := match ctxNow.lctx.findFVar? lastFvId with
              | some d => d.userName
              | none   => Name.simple (str% "x")
            let matchStx := Syntax.mkNode SyntaxKind.matchTerm
              #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[Syntax.mkSimpleIdent lastName],
                Syntax.mkSimpleAtom (str% "with"), valStx]
            elabRec matchStx expValTy?
          | none =>
            throwElabError "pattern-matching 'let rec' / 'where' requires at least one parameter" (some stx)
        else
          elabRec valStx expValTy?
      let vTy ← match expValTy? with
        | some t => pure t
        | none   => inferType fuel vExpr
      let fullTy ← mkForallFVars fvars vTy
      let eqOk ← isDefEq fuel letTy fullTy
      if !eqOk then
        throwElabError (str% "type mismatch in 'let rec' definition") (some stx)
      mkLambdaFVars fvars vExpr
    let rawValInst ← instantiateMVars 32 rawVal
    let tyInst ← instantiateMVars 32 letTy
    let stNow ← get
    let lowered := tryLowerStructuralRecToRecOn stNow.env recFvId rawValInst
    if containsFVar recFvId lowered then
      throwElabError (str% "unresolved local recursion in 'let rec'") (some stx)
    pure (tyInst, lowered)
  withLetDecl letName letTyInst letVal binderContract .value false fun fvId _ => do
    let bodyExpr ← elabRec bodyStx expectedType?
    let nonDep := !containsFVar fvId bodyExpr
    let absBody := abstractFVar fvId bodyExpr
    let lc : Ixon.LetContract := { nonDep, kind := .value, binder := binderContract }
    modify fun st => { st with localLetContracts := st.localLetContracts.push lc }
    let letExpr := Expr.mkLetContract letName letTyInst letVal absBody nonDep binderContract .value
    ensureHasType fuel stx letExpr expectedType?

/-- Helper: elaborate binary infix operators (including `<|` / `|>` pipeline desugaring via
    `Elab.V2.DotNotation.desugarPipelineStx` and Mathlib Unicode operator lookup!). -/
def elabTermBinOp (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let lhsStx := args.getD 0 .missing
  let opAtom := args.getD 1 .missing
  let rhsStx := args.getD 2 .missing
  let symS := Syntax.getAtomSym opAtom
  -- Bug #8: `<|` and `|>` pipeline operators desugared via `Elab.V2.DotNotation.desugarPipelineStx`!
  if Sym.beq symS (s% "<|") || Sym.beq symS (s% "|>") then
    let desugared := Ix.Frontend.Elab.V2.desugarPipelineStx 2 stx
    return ← elabRec desugared expectedType?
  let sym := Sym.toString symS
  -- Precedence recovery for `¬a ≠ b`, `¬a = b`, `¬a ≤ b`, `¬x ∈ s`, `¬s ⊆ t` (in Lean 4,
  -- `¬` has prec 40 < relation prec 50 so `¬a op b` means `¬(a op b)` when `a` is non-Prop!).
  let isRelOp : Bool :=
    sym == (str% "=") || sym == (str% "≠") || sym == (str% "≤") || sym == (str% "<=") ||
    sym == (str% "≥") || sym == (str% ">=") || sym == (str% "<") || sym == (str% ">") ||
    sym == (str% "∈") || sym == (str% "∉") || sym == (str% "⊆") || sym == (str% "⊂") ||
    sym == (str% "≈") || sym == (str% "∣") || sym == (str% "≍")
  if isRelOp && Syntax.isOfKind lhsStx SyntaxKind.unaryOpTerm &&
     Syntax.getAtomVal (Syntax.getArg lhsStx 0) == (str% "¬") then
    let innerLhs := Syntax.getArg lhsStx 1
    let reassocRel := Syntax.mkNode SyntaxKind.binOpTerm #[innerLhs, opAtom, rhsStx]
    let reassocNot := Syntax.mkNode SyntaxKind.unaryOpTerm #[Syntax.getArg lhsStx 0, reassocRel]
    if let some okRes ← observing? (elabRec reassocNot expectedType?) then
      return okRes
  let targetName? := (findBuiltinOpTarget? sym).orElse fun _ =>
    (((defaultOperators.find? (fun op => op.symbol == symS)).bind (·.targetFn)).orElse fun _ =>
      ((lookupMathlibInfixOp? symS 0).bind (·.targetFn))).map FName.toIxName
  let st ← get
  match targetName? with
  | some targetName =>
    let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
    let zLvl := Level.mkZero
    if (sym == (str% "=") && st.env.contains (Name.simple (str% "Eq"))) ||
       (sym == (str% "≠") && st.env.contains (Name.simple (str% "Ne"))) then
      let relName := if sym == (str% "=") then Name.simple (str% "Eq") else Name.simple (str% "Ne")
      let lhs ← elabRec lhsStx none
      let lhsTyRaw ← inferType fuel lhs
      let lhsTy ← instantiateMVars 16 lhsTyRaw
      let rhs ← elabRec rhsStx (some lhsTy)
      let lhsTyFinal ← instantiateMVars 16 lhsTy
      let uNorm ←
        if lhsTyFinal == natConst then
          pure (Level.mkSucc zLvl)
        else do
          let u ← ensureSort 32 lhsTyFinal
          pure (normalizeLevel u)
      let relExpr := Expr.mkAppN (Expr.mkConst relName #[uNorm]) #[lhsTyFinal, lhs, rhs]
      ensureHasKnownType fuel stx relExpr Expr.mkProp expectedType?
    else if (sym == (str% "+") && st.env.contains (Name.mkStr2 (str% "HAdd") (str% "hAdd")) &&
             st.env.contains (Name.simple (str% "instHAdd")) && st.env.contains (Name.simple (str% "instAddNat"))) ||
            (sym == (str% "^") && st.env.contains (Name.mkStr2 (str% "HPow") (str% "hPow")) &&
             st.env.contains (Name.simple (str% "instHPow")) && st.env.contains (Name.simple (str% "instPowNat")) &&
             st.env.contains (Name.simple (str% "instNatPowNat"))) ||
            ((sym == (str% "≤") || sym == (str% "<=")) && st.env.contains (Name.mkStr2 (str% "LE") (str% "le")) &&
             st.env.contains (Name.simple (str% "instLENat"))) ||
            ((sym == (str% "≥") || sym == (str% ">=")) && st.env.contains (Name.mkStr2 (str% "GE") (str% "ge")) &&
             st.env.contains (Name.simple (str% "instLENat"))) ||
            (sym == (str% "<") && st.env.contains (Name.mkStr2 (str% "LT") (str% "lt")) &&
             st.env.contains (Name.simple (str% "instLTNat"))) ||
            (sym == (str% ">") && st.env.contains (Name.mkStr2 (str% "GT") (str% "gt")) &&
             st.env.contains (Name.simple (str% "instLTNat"))) then
      let lhs ← elabRec lhsStx (if sym == (str% "+") || sym == (str% "^") then expectedType? else none)
      let lhsTyRaw ← inferType fuel lhs
      let lhsTy ← instantiateMVars 16 lhsTyRaw
      if lhsTy == natConst then
        let rhs ← elabRec rhsStx (some natConst)
        if sym == (str% "+") then
          let instAdd := Expr.mkConst (Name.simple (str% "instAddNat")) #[]
          let instHAdd := Expr.mkAppN (Expr.mkConst (Name.simple (str% "instHAdd")) #[zLvl]) #[natConst, instAdd]
          let addExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "HAdd") (str% "hAdd")) #[zLvl, zLvl, zLvl])
            #[natConst, natConst, natConst, instHAdd, lhs, rhs]
          ensureHasKnownType fuel stx addExpr natConst expectedType?
        else if sym == (str% "^") then
          let instNatPow := Expr.mkConst (Name.simple (str% "instNatPowNat")) #[]
          let instPow := Expr.mkAppN (Expr.mkConst (Name.simple (str% "instPowNat")) #[zLvl]) #[natConst, instNatPow]
          let instHPow := Expr.mkAppN (Expr.mkConst (Name.simple (str% "instHPow")) #[zLvl, zLvl]) #[natConst, natConst, instPow]
          let powExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "HPow") (str% "hPow")) #[zLvl, zLvl, zLvl])
            #[natConst, natConst, natConst, instHPow, lhs, rhs]
          ensureHasKnownType fuel stx powExpr natConst expectedType?
        else if sym == (str% "≤") || sym == (str% "<=") then
          let instLE := Expr.mkConst (Name.simple (str% "instLENat")) #[]
          let leExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "LE") (str% "le")) #[zLvl]) #[natConst, instLE, lhs, rhs]
          ensureHasKnownType fuel stx leExpr Expr.mkProp expectedType?
        else if sym == (str% "≥") || sym == (str% ">=") then
          let instLE := Expr.mkConst (Name.simple (str% "instLENat")) #[]
          let geExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "GE") (str% "ge")) #[zLvl]) #[natConst, instLE, lhs, rhs]
          ensureHasKnownType fuel stx geExpr Expr.mkProp expectedType?
        else if sym == (str% "<") then
          let instLT := Expr.mkConst (Name.simple (str% "instLTNat")) #[]
          let ltExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "LT") (str% "lt")) #[zLvl]) #[natConst, instLT, lhs, rhs]
          ensureHasKnownType fuel stx ltExpr Expr.mkProp expectedType?
        else
          let instLT := Expr.mkConst (Name.simple (str% "instLTNat")) #[]
          let gtExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "GT") (str% "gt")) #[zLvl]) #[natConst, instLT, lhs, rhs]
          ensureHasKnownType fuel stx gtExpr Expr.mkProp expectedType?
      else
        let fnIdStx := Syntax.mkSimpleIdent targetName
        let appStx := Syntax.mkNode SyntaxKind.appTerm
          #[Syntax.mkNode SyntaxKind.appTerm #[fnIdStx, lhsStx], rhsStx]
        elabRec appStx expectedType?
    else
      let actualFnName? : Option Ix.Name :=
        if st.env.contains targetName then some targetName
        else if sym == (str% "+") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "add")) then some (Name.mkStr2 (str% "Nat") (str% "add")) else none
        else if sym == (str% "-") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "sub")) then some (Name.mkStr2 (str% "Nat") (str% "sub")) else none
        else if sym == (str% "*") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "mul")) then some (Name.mkStr2 (str% "Nat") (str% "mul")) else none
        else if sym == (str% "/") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "div")) then some (Name.mkStr2 (str% "Nat") (str% "div")) else none
        else if sym == (str% "%") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "mod")) then some (Name.mkStr2 (str% "Nat") (str% "mod")) else none
        else if sym == (str% "^") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "pow")) then some (Name.mkStr2 (str% "Nat") (str% "pow")) else none
        else if sym == (str% "==") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "beq")) then some (Name.mkStr2 (str% "Nat") (str% "beq")) else none
        else if sym == (str% "≤") || sym == (str% "<=") then if st.env.contains (Name.mkStr2 (str% "Nat") (str% "ble")) then some (Name.mkStr2 (str% "Nat") (str% "ble")) else none
        else none
      match actualFnName? with
      | some fnName =>
        let fnIdStx := Syntax.mkSimpleIdent fnName
        let appStx := Syntax.mkNode SyntaxKind.appTerm
          #[Syntax.mkNode SyntaxKind.appTerm #[fnIdStx, lhsStx], rhsStx]
        elabRec appStx expectedType?
      | none =>
        let short := match Name.components targetName with
          | _ :: s :: _ => Name.simple s
          | [s]         => Name.simple s
          | []          => targetName
        let fnIdStx := Syntax.mkSimpleIdent short
        let appStx := Syntax.mkNode SyntaxKind.appTerm
          #[Syntax.mkNode SyntaxKind.appTerm #[fnIdStx, lhsStx], rhsStx]
        elabRec appStx expectedType?
  | none =>
    throwElabError (str% "unknown binary operator") (some stx)

/-- Helper: elaborate anonymous constructor `⟨a₁, ..., aₙ⟩`. -/
def elabTermAnonCtor (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let elemStxs := Syntax.getArgs (args.getD 1 .missing)
  match expectedType? with
  | none =>
    throwElabError "anonymous constructor ⟨...⟩ requires a known expected type" (some stx)
  | some expTy =>
    let expTyWhnf ← whnf fuel expTy
    let (headFn, expArgs) := getAppFnArgs expTyWhnf
    let st ← get
    match headFn with
    | .const indName _ _ =>
      match st.env.find? indName with
      | some (.inductInfo ival) =>
        match ival.ctors[0]? with
        | some ctorName =>
          let numFields? := match st.env.find? ctorName with
            | some (.ctorInfo cval) => some cval.numFields
            | _ => none
          let effectiveElems : Array Stx :=
            match numFields? with
            | some nf =>
              if nf >= 2 && elemStxs.size > nf then
                let pre := elemStxs.extract 0 (nf - 1)
                let rest := elemStxs.extract (nf - 1) elemStxs.size
                let nestedAnon := Syntax.mkNode SyntaxKind.anonCtor
                  #[Syntax.mkSimpleAtom (str% "⟨"), Syntax.mkNullNode rest, Syntax.mkSimpleAtom (str% "⟩")]
                pre.push nestedAnon
              else
                elemStxs
            | none => elemStxs
          let (ctorConst, ctorTy) ← mkConstWithFreshMVarLevels ctorName
          let (ctorApplied, instGoals, afterParamsTy) ← insertImplicitArgs 16 ctorConst ctorTy []
          let (_, ctorParamMVars) := getAppFnArgs ctorApplied
          unifyExprPairs fuel (ctorParamMVars.toList.zip (expArgs.toList.take ival.numParams))
          let rec elabAnonElems : List Stx → Ix.Expr → Ix.Expr → IxElabM Ix.Expr
            | [], curFn, _ => pure curFn
            | eStx :: rest, curFn, curTy => do
              let curTyInst ← instantiateMVars 16 curTy
              let curTyWhnf ← whnf fuel curTyInst
              let (domTy, nextBody) ← match stripMData curTyWhnf with
                | .forallE _ d b _ _ => pure (betaReduceExpr d, b)
                | _ => throwElabError (str% "too many arguments in anonymous constructor") (some stx)
              let fValExpr ← elabRec eStx (some domTy)
              elabAnonElems rest (Expr.mkApp curFn fValExpr) (instantiate1 nextBody fValExpr)
          let curFn ← elabAnonElems effectiveElems.toList ctorApplied afterParamsTy
          solveInstGoals fuel instGoals
          let res ← instantiateMVars 32 curFn
          ensureHasType fuel stx res (some expTyWhnf)
        | none => throwElabError (str% "inductive has no constructors") (some stx)
      | _ => throwElabError (str% "expected inductive/structure type") (some stx)
    | _ => throwElabError (str% "expected known inductive or structure type") (some stx)

/-- Helper: elaborate structure instance `{ [base with] field₁ := val₁, ... }`. -/
def elabTermStructInst (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let withNode    := args.getD 1 .missing
  let assignsNode := args.getD 2 .missing
  let baseExpr? ←
    if Syntax.isNone withNode || Syntax.isMissing withNode then
      pure none
    else
      let bStx :=
        if Syntax.isOfKind withNode SyntaxKind.nullKind then
          Syntax.getArg withNode 0
        else
          withNode
      let b ← elabRec bStx expectedType?
      pure (some b)
  let expTy ← match expectedType?, baseExpr? with
    | _, some b =>
      let bTy ← inferType fuel b
      whnf fuel bTy
    | some t, none => whnf fuel t
    | none, none =>
      throwElabError "structure literal '{ ... }' requires an expected structure type" (some stx)
  let (headFn, expArgs) := getAppFnArgs expTy
  let st ← get
  match headFn with
  | .const structName _ _ =>
    match st.env.structTable.get? structName with
    | none =>
      throwElabError (str% "not a registered structure") (some stx)
    | some sInfo =>
      let assignedMap : NameMap Stx :=
        (Syntax.getArgs assignsNode).toList.foldl (fun acc assignStx =>
          let fId := Syntax.getId (Syntax.getArg assignStx 0)
          let vStx := Syntax.getArg assignStx 2
          acc.insert fId vStx) NameMap.empty
      let (ctorConst, ctorTy) ← mkConstWithFreshMVarLevels sInfo.ctorName
      let (ctorApplied, instGoals, afterParamsTy) ← insertImplicitArgs 16 ctorConst ctorTy []
      let (_, ctorParamMVars) := getAppFnArgs ctorApplied
      unifyExprPairs fuel (ctorParamMVars.toList.zip expArgs.toList)
      let rec elabStructFieldsLoop : List StructFieldInfo → Ix.Expr → Ix.Expr → IxElabM Ix.Expr
        | [], curFn, _ => pure curFn
        | fInfo :: rest, curFn, curTy => do
          let curTyWhnf ← whnf fuel curTy
          let (domTy, nextBody) ← match stripMData curTyWhnf with
            | .forallE _ d b _ _ => pure (d, b)
            | _ => throwElabError (str% "unexpected constructor type for structure") (some stx)
          let fValExpr ← match assignedMap.get? fInfo.fieldName with
            | some vStx => elabRec vStx (some domTy)
            | none =>
              match baseExpr?, fInfo.defaultVal with
              | some bExpr, _ =>
                pure (Expr.mkProj structName fInfo.fieldIdx bExpr)
              | none, some defStx =>
                elabRec defStx (some domTy)
              | none, none =>
                throwElabError (str% "missing field in structure") (some stx)
          elabStructFieldsLoop rest (Expr.mkApp curFn fValExpr) (instantiate1 nextBody fValExpr)
      let curFn ← elabStructFieldsLoop sInfo.fields.toList ctorApplied afterParamsTy
      solveInstGoals fuel instGoals.reverse
      ensureHasType fuel stx curFn (some expTy)
  | _ =>
    throwElabError "structure literal '{ ... }' requires a known structure type" (some stx)

/-- Helper: elaborate `if [h :] cond then t else e`. -/
def elabTermIf (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let isDep := args.size == 8
  let condStx := if isDep then args.getD 3 .missing else args.getD 2 .missing
  let thenStx := if isDep then args.getD 5 .missing else args.getD 4 .missing
  let elseStx := if isDep then args.getD 7 .missing else args.getD 6 .missing
  let st ← get
  if isDep then
    let hId :=
      let raw := Syntax.getId (args.getD 1 .missing)
      if Name.isAnonymous raw then Name.simple (str% "h") else raw
    let condProp ← elabRec condStx (some Expr.mkProp)
    let notCondProp := Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) condProp
    let branchTy ← match expectedType? with
      | some t => pure t
      | none =>
        let u ← mkFreshLevelMVar
        mkFreshExprMVar (Expr.mkSort u)
    let thenLam ← withLocalDecl hId condProp .default default fun hFv _ => do
      let tVal ← elabRec thenStx (some branchTy)
      mkLambdaFVars #[hFv] tVal
    let elseLam ← withLocalDecl hId notCondProp .default default fun hFv _ => do
      let eVal ← elabRec elseStx (some branchTy)
      mkLambdaFVars #[hFv] eVal
    let branchSort ← ensureSort 32 branchTy
    let decTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Decidable")) #[]) condProp
    let decInst ← match ← synthInstanceWithV2 8 decTy with
      | some inst => pure inst
      | none      => mkFreshExprMVar decTy
    let diteConst := Expr.mkConst (Name.simple (str% "dite")) #[branchSort]
    let res := Expr.mkAppN diteConst #[branchTy, condProp, decInst, thenLam, elseLam]
    ensureHasType fuel stx res expectedType?
  else if st.env.contains (Name.mkStr2 (str% "Bool") (str% "casesOn")) then
    let boolAttempt? ← observing? do
      let boolTy := Expr.mkConst (Name.simple (str% "Bool")) #[]
      let condExpr ← elabRec condStx (some boolTy)
      let branchTy ← match expectedType? with
        | some t => pure t
        | none =>
          let u ← mkFreshLevelMVar
          mkFreshExprMVar (Expr.mkSort u)
      let thenExpr ← elabRec thenStx (some branchTy)
      let elseExpr ← elabRec elseStx (some branchTy)
      let branchSort ← ensureSort 32 branchTy
      let motive := Expr.mkLam (Name.simple (str% "b")) boolTy (liftLooseBVars branchTy 1) .default
      let casesOnConst := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "casesOn")) #[branchSort]
      let res := Expr.mkAppN casesOnConst #[motive, condExpr, elseExpr, thenExpr]
      ensureHasType fuel stx res expectedType?
    match boolAttempt? with
    | some res => pure res
    | none =>
      let iteId := Syntax.mkSimpleIdent (Name.simple (str% "ite"))
      let appStx := #[condStx, thenStx, elseStx].foldl
        (fun acc a => Syntax.mkNode SyntaxKind.appTerm #[acc, a]) iteId
      elabRec appStx expectedType?
  else
    let iteId := Syntax.mkSimpleIdent (Name.simple (str% "ite"))
    let appStx := #[condStx, thenStx, elseStx].foldl
      (fun acc a => Syntax.mkNode SyntaxKind.appTerm #[acc, a]) iteId
    elabRec appStx expectedType?

/-- Helper: elaborate `match d with | pat => rhs ...`. -/
def elabTermMatch (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let discrs := Syntax.getArgs (args.getD 1 .missing)
  let alts   := Syntax.getArgs (args.getD 3 .missing)
  if discrs.isEmpty then
    throwElabError "match expression requires at least one discriminant" (some stx)
  let discrStx := discrs.getD 0 .missing
  let discrExpr ← elabRec discrStx none
  let discrTy ← inferType fuel discrExpr
  let discrTyWhnf ← whnf fuel discrTy
  let (headFn, headArgs) := getAppFnArgs discrTyWhnf
  let resTy ← match expectedType? with
    | some t => pure t
    | none =>
      let u ← mkFreshLevelMVar
      mkFreshExprMVar (Expr.mkSort u)
  let ctx ← read
  let st ← get
  match headFn with
  | .const indName indUnivs _ =>
    match st.env.find? indName with
    | some (.inductInfo ival) =>
      let casesOnName := Name.mkStr indName (str% "casesOn")
      match st.env.find? casesOnName with
      | some (.defnInfo casesOnDef) =>
        let casesOnUnivs ←
          if casesOnDef.cnst.levelParams.size == indUnivs.size + 1 then
            let uMot ← ensureSort 32 resTy
            pure (#[uMot] ++ indUnivs)
          else
            pure indUnivs
        let params := headArgs.extract 0 ival.numParams
        let indices := headArgs.extract ival.numParams headArgs.size
        let afterParamsInst := params.foldl (fun cur p =>
          match stripMData cur with
          | .forallE _ _ b _ _ => instantiate1 b p
          | other => other) (substExprLevelParams ival.cnst.levelParams indUnivs ival.cnst.type)
        let (idxFVars, idxDecls, _) := openForallTelescope ival.numIndices afterParamsInst (str% "midx") 0 #[] #[]
        let majDom := Expr.mkAppN (Expr.mkConst indName indUnivs) (params ++ idxFVars)
        let (majFvId, _) := mkAuxFVar (str% "mmaj") 0
        let majDecl : AuxLocalDecl := { fvarId := majFvId, binderName := Name.simple (str% "x"), domain := majDom }
        let motiveLam := closeLambdas (idxDecls.push majDecl) resTy
        let rec elabMatchCtors : List Ix.Name → List Ix.Expr → IxElabM (Array Ix.Expr)
          | [], revMinors => pure (Array.mk revMinors.reverse)
          | ctorName :: restCtors, revMinors => do
            match st.env.find? ctorName with
            | some (.ctorInfo cval) =>
              let matchedAlt? := alts.findSome? fun altStx =>
                let pats := Syntax.getArgs (Syntax.getArg altStx 1)
                let pat0 := pats.getD 0 .missing
                let rhsStx := Syntax.getArg altStx 3
                if Syntax.isOfKind pat0 SyntaxKind.anonCtor && ival.ctors.size == 1 then
                  let pElems := Syntax.getArgs (Syntax.getArg pat0 1)
                  if cval.numFields >= 2 && pElems.size > cval.numFields then
                    let preIds := (pElems.extract 0 (cval.numFields - 1)).map fun a =>
                      if Syntax.isOfKind a SyntaxKind.holeTerm || Syntax.getAtomVal a == (str% "_") then Name.mkAnon
                      else Syntax.getId a
                    let restElems := pElems.extract (cval.numFields - 1) pElems.size
                    let tmpId := Name.mkNat (Name.simple (str% "_anon_pat")) restElems.size
                    let nestedPat := Syntax.mkNode SyntaxKind.anonCtor
                      #[Syntax.mkSimpleAtom (str% "⟨"), Syntax.mkNullNode restElems, Syntax.mkSimpleAtom (str% "⟩")]
                    let nestedAlt := Syntax.mkNode SyntaxKind.matchAlt
                      #[Syntax.mkSimpleAtom (str% "|"), Syntax.mkNullNode #[nestedPat],
                        Syntax.mkSimpleAtom (str% "=>"), rhsStx]
                    let nestedMatch := Syntax.mkNode SyntaxKind.matchTerm
                      #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[Syntax.mkSimpleIdent tmpId],
                        Syntax.mkSimpleAtom (str% "with"), Syntax.mkNullNode #[nestedAlt]]
                    some (some (preIds.push tmpId), none, nestedMatch)
                  else
                    let varNames := pElems.map fun a =>
                      if Syntax.isOfKind a SyntaxKind.holeTerm || Syntax.getAtomVal a == (str% "_") then Name.mkAnon
                      else Syntax.getId a
                    some (some varNames, none, rhsStx)
                else
                  match decodeConstructorPattern ctx.scope ctx.modIdx st.env pat0 with
                  | some (patCtor, varNames) =>
                    if patCtor == ctorName then some (some varNames, none, rhsStx)
                    else none
                  | none =>
                    let catchVar :=
                      if Syntax.isOfKind pat0 SyntaxKind.holeTerm || Syntax.getAtomVal pat0 == (str% "_") then
                        Name.mkAnon
                      else
                        Syntax.getId pat0
                    some (none, some catchVar, rhsStx)
              match matchedAlt? with
              | none =>
                throwElabError (str% "non-exhaustive match") (some stx)
              | some (ctorVars?, catchVar?, rhsStx) =>
                let ctorInstTy := params.foldl (fun cur p =>
                  match stripMData cur with
                  | .forallE _ _ b _ _ => instantiate1 b p
                  | other => other) (substExprLevelParams cval.cnst.levelParams indUnivs cval.cnst.type)
                let rec elabCtorFields (remFields : Nat) (curCtorTy : Ix.Expr)
                    (fIdx : Nat) (fvarIds : Array Ix.Name) (fvarExprs : Array Ix.Expr) : IxElabM Ix.Expr := do
                  match remFields with
                  | 0 =>
                    match catchVar? with
                    | some vName =>
                      if !Name.isAnonymous vName then
                        let ctorApp := Expr.mkAppN (Expr.mkConst ctorName indUnivs) (params ++ fvarExprs)
                        let ctorAppTy ← inferType fuel ctorApp
                        withLetDecl vName ctorAppTy ctorApp default .value false fun _ _ => do
                          let rhsExpr ← elabRec rhsStx (some resTy)
                          mkLambdaFVars fvarIds rhsExpr
                      else
                        let rhsExpr ← elabRec rhsStx (some resTy)
                        mkLambdaFVars fvarIds rhsExpr
                    | none =>
                      let rhsExpr ← elabRec rhsStx (some resTy)
                      mkLambdaFVars fvarIds rhsExpr
                  | rem + 1 =>
                    let curW ← whnf fuel curCtorTy
                    match stripMData curW with
                    | .forallE defName fDom fBody _ _ =>
                      let userVarName := match ctorVars? with
                        | some vs =>
                          let vn := vs.getD fIdx Name.mkAnon
                          if Name.isAnonymous vn then defName else vn
                        | none => defName
                      withLocalDecl userVarName fDom .default default fun fvId fvExpr =>
                        elabCtorFields rem (instantiate1 fBody fvExpr) (fIdx + 1)
                          (fvarIds.push fvId) (fvarExprs.push fvExpr)
                    | _ =>
                      throwElabError (str% "unexpected constructor type") (some stx)
                let minorLam ← elabCtorFields cval.numFields ctorInstTy 0 #[] #[]
                elabMatchCtors restCtors (minorLam :: revMinors)
            | _ =>
              throwElabError (str% "missing constructor info") (some stx)
        let minorExprs ← elabMatchCtors ival.ctors.toList []
        let casesOnConst := Expr.mkConst casesOnName casesOnUnivs
        let fullApp := Expr.mkAppN casesOnConst
          (params ++ #[motiveLam] ++ indices ++ #[discrExpr] ++ minorExprs)
        ensureHasType fuel stx fullApp (some resTy)
      | _ =>
        throwElabError (str% "casesOn not found for match expression") (some stx)
    | _ =>
      throwElabError (str% "discriminant type is not an inductive type") (some stx)
  | _ =>
    throwElabError (str% "match discriminant must have an inductive type") (some discrStx)

/-- Helper: elaborate function application `f a₁ ... aₙ`, supporting leading-dot
    constructors (`.cons h t`), generalized dot-notation method insertion (`x.f a₁ ...`),
    and `CoeFun` coercion on functional structures (`FunLike`, `MonoidHom`, `Equiv`)! -/
def elabTermApp (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let (fnStx, argStxs) := flattenAppSyntax 256 stx []
  -- 1. Leading-dot constructor / method application: `.cons h t`, `.mk a b`, `.inl x`
  if Syntax.isOfKind fnStx SyntaxKind.projTerm &&
     Syntax.isOfKind (Syntax.getArg fnStx 0) SyntaxKind.holeTerm then
    let fieldId := Syntax.getId (Syntax.getArg fnStx 2)
    let ctxNow ← read
    let stNow ← get
    let ps0 := toPostponeStateV2 stNow
    let resolvedHead? : Option Ix.Name := match expectedType? with
      | some expTy =>
        let (hInfo?, _, _) := Ix.Frontend.Elab.V2.extractExpectedTypeHead ctxNow ps0 expTy
        match hInfo? with
        | some (tyNm, _) =>
          let cand := Name.append tyNm fieldId
          if stNow.env.contains cand then some cand else none
        | none => none
      | none => none
    if let some ctorNm := resolvedHead? then
      let newApp := argStxs.foldl
        (fun acc a => Syntax.mkNode SyntaxKind.appTerm #[acc, a])
        (Syntax.mkSimpleIdent ctorNm)
      return ← elabRec newApp expectedType?
  let isExplicitAt :=
    Syntax.isOfKind fnStx SyntaxKind.explicitTerm &&
    Syntax.getAtomVal (Syntax.getArg fnStx 0) == (str% "@")
  -- 2. Generalized dot-notation application `base.method a₁ ... aₙ` where `base` may go into a non-first explicit parameter!
  if !isExplicitAt && Syntax.isOfKind fnStx SyntaxKind.projTerm && !argStxs.isEmpty then
    let baseStx := Syntax.getArg fnStx 0
    let fieldStx := Syntax.getArg fnStx 2
    if !Syntax.isOfKind baseStx SyntaxKind.holeTerm && !Syntax.isOfKind fieldStx SyntaxKind.numLit then
      let dotAttempt? ← observing? do
        let baseExpr ← elabRec baseStx none
        let fieldId := Syntax.getId fieldStx
        let mut extraPairs : List (Ix.Expr × Ix.Expr) := []
        for aStx in argStxs do
          let aE ← elabRec aStx none
          let aT ← inferType fuel aE
          extraPairs := extraPairs ++ [(aE, aT)]
        let ctxNow ← read
        let stNow ← get
        let ps := toPostponeStateLight stNow
        match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId extraPairs expectedType? false with
        | (some dotRes, ps1) =>
          set ps1.metaState.elabState
          ensureHasKnownType fuel stx dotRes.expr dotRes.resultType expectedType?
        | (none, _) =>
          throwElabError (str% "generalized dot notation fallback") (some stx)
      if let some res := dotAttempt? then
        return res
  let (fnExpr, fnTy) ← match fnStx with
    | .ident .. => elabIdentWithLevelsAndType fuel fnStx none
    | _ => do
      let e ← elabRec fnStx none
      let t ← inferType fuel e
      pure (e, t)
  let rec applyAppArgs : List Stx → Ix.Expr → Ix.Expr → List Ix.Expr → IxElabM (Ix.Expr × Ix.Expr × List Ix.Expr)
    | [], curFn, curTy, pending => pure (curFn, curTy, pending)
    | argStx :: rest, curFn, curTy, pending => do
      let (curFn, pending, curTy) ←
        if !isExplicitAt then insertImplicitArgs 16 curFn curTy pending
        else pure (curFn, pending, curTy)
      let curTyWhnf ← whnfForall fuel curTy
      match stripMData curTyWhnf with
      | .forallE _ dom body _ _ =>
        let argExpr ← elabRec argStx (some dom)
        applyAppArgs rest (Expr.mkApp curFn argExpr) (instantiate1 body argExpr) pending
      | _ =>
        -- Try `CoeFun` coercion via `Elab.V2.Coe.coerceToFunctionV2` (for `FunLike`, `Equiv`, `MonoidHom`, etc.),
        -- skipping `Prop`-headed types (e.g. `Membership.mem`, `Eq`, `LE.le`) which are never `CoeFun` carriers!
        let ctxNow ← read
        let stNow ← get
        let skipCoeFun : Bool := match getAppFn (stripMData curTyWhnf) with
          | .const nm _ _ =>
            nm == Name.simple (str% "Eq") || nm == Name.simple (str% "Ne") ||
            nm == Name.simple (str% "And") || nm == Name.simple (str% "Or") ||
            nm == Name.simple (str% "Iff") || nm == Name.simple (str% "Not") ||
            nm == Name.mkStr2 (str% "Membership") (str% "mem") ||
            nm == Name.mkStr2 (str% "LE") (str% "le") || nm == Name.mkStr2 (str% "LT") (str% "lt")
          | .mvar _ _ => true
          | _ => false
        let coeFunAttempt? :=
          if skipCoeFun then (none, toPostponeStateLight stNow)
          else
            let ps := toPostponeStateForClassesCap stNow [Name.simple (str% "CoeFun"), Name.simple (str% "DFunLike")] 8 48
            Ix.Frontend.Elab.V2.coerceToFunctionV2 ctxNow ps curFn curTyWhnf
        match coeFunAttempt? with
        | (some coeFunRes, ps1) =>
          set ps1.metaState.elabState
          let coercedTyW ← whnfForall fuel coeFunRes.resultType
          match stripMData coercedTyW with
          | .forallE _ dom body _ _ =>
            let argExpr ← elabRec argStx (some dom)
            applyAppArgs rest (Expr.mkApp coeFunRes.expr argExpr) (instantiate1 body argExpr) pending
          | _ =>
            throwElabError (str% "application function expected") (some argStx)
        | (none, _) =>
          let u1 ← mkFreshLevelMVar
          let u2 ← mkFreshLevelMVar
          let domMVar ← mkFreshExprMVar (Expr.mkSort u1)
          let codMVar ← mkFreshExprMVar (Expr.mkSort u2)
          let arrowTy := Expr.mkArrow domMVar (liftLooseBVars codMVar 1)
          let eqOk ← isDefEq fuel curTyWhnf arrowTy
          unless eqOk do
            throwElabError (str% "application function expected") (some argStx)
          let argExpr ← elabRec argStx (some domMVar)
          applyAppArgs rest (Expr.mkApp curFn argExpr) codMVar pending
  let (curFn, curTy, pendingInstGoals) ← applyAppArgs argStxs.toList fnExpr fnTy []
  -- When `expectedType?` is `none` (e.g. binder types `[NormedSpace ℂ E]`, `[CompleteSpace F]`,
  -- `instance : LawfulFunctor Set`, predicates `BddAbove s`), insert trailing implicit/instance
  -- arguments if ALL remaining binders are non-explicit!
  let (curFn, pendingInstGoals, curTy) ←
    if !isExplicitAt && expectedType?.isNone then
      if ← hasOnlyTrailingImplicitBinders fuel curTy then
        insertImplicitArgs 16 curFn curTy pendingInstGoals
      else
        pure (curFn, pendingInstGoals, curTy)
    else
      pure (curFn, pendingInstGoals, curTy)
  solveInstGoals fuel pendingInstGoals.reverse
  ensureHasKnownType fuel stx curFn curTy expectedType?

/-- Main bidirectional term elaborator, parameterized by a tactic handler
    and structurally recursive on `fuel : Nat`. -/
def elabTermWith
    (evalTacticFn : (Stx → Option Ix.Expr → IxElabM Ix.Expr) → Nat → Stx → Ix.Name → IxElabM Unit) :
    Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr
  | 0, stx, _ => throwElabError (str% "elaborator fuel exhausted in term") (some stx)
  | fuel + 1, stx0, expectedType? => withRef stx0 do
    let stx ← expandMacroM 16 stx0
    let elabRec (s : Stx) (exp? : Option Ix.Expr) : IxElabM Ix.Expr :=
      elabTermWith evalTacticFn fuel s exp?
    match stx with
    | .missing | .snil | .scons .. =>
      throwElabError "missing syntax node in term"
    -- 1. Bare identifier
    | .ident .. =>
      let (e, eTy) ← elabIdentWithLevelsAndType fuel stx none
      ensureHasKnownType fuel stx e eTy expectedType?
    -- 2. Bare `true` / `false` atoms
    | .atom _ valSym =>
      let val := Sym.toString valSym
      if val == (str% "true") || val == (str% "false") then
        let boolCtor := Name.mkStr2 (str% "Bool") val
        let st ← get
        let targetName := if st.env.contains boolCtor then boolCtor else Name.simple val
        let (e, _) ← mkConstWithFreshMVarLevels targetName
        ensureHasType fuel stx e expectedType?
      else
        throwElabError (str% "unexpected atom in term") (some stx)
    -- 3. Composite syntax nodes
    | .node _ kindF args =>
      let kind := FName.toIxName kindF
      -- 3.1. Hole `_`
      if kind == SyntaxKind.holeTerm then
        let ty ← match expectedType? with
          | some t => pure t
          | none   =>
            let u ← mkFreshLevelMVar
            mkFreshExprMVar (Expr.mkSort u)
        mkFreshExprMVar ty
      -- 3.2. `Prop` (`Sort 0`)
      else if kind == SyntaxKind.propTerm then
        ensureHasType fuel stx Expr.mkProp expectedType?
      -- 3.3. `Type [u]` / `Type*` / `Type _` (`Sort (u + 1)`)
      else if kind == SyntaxKind.typeTerm then
        let argNode := args.getD 1 .missing
        let lvl ←
          if Syntax.isNone argNode || Syntax.isMissing argNode then
            pure Level.mkZero
          else if Syntax.isOfKind argNode SyntaxKind.nullKind then
            match Syntax.getOptional? argNode with
            | some lStx =>
              if Syntax.getId lStx == Name.simple (str% "_") then mkFreshTypeStarLevelMVar
              else elabLevel fuel lStx
            | none      => pure Level.mkZero
          else if Syntax.getId argNode == Name.simple (str% "_") then
            mkFreshTypeStarLevelMVar
          else
            elabLevel fuel argNode
        let res := Expr.mkSort (Level.mkSucc lvl)
        ensureHasType fuel stx res expectedType?
      -- 3.4. `Sort [u]` / `Sort*` / `Sort _`
      else if kind == SyntaxKind.sortTerm then
        let optNode := args.getD 1 .missing
        let lvl ← match Syntax.getOptional? optNode with
          | some lStx =>
            if Syntax.getId lStx == Name.simple (str% "_") then mkFreshTypeStarLevelMVar
            else elabLevel fuel lStx
          | none      => pure Level.mkZero
        let res := Expr.mkSort lvl
        ensureHasType fuel stx res expectedType?
      -- 3.5. Numeric literal (with `Elab.V2.Coe.elabNatLitCoeV2` for non-`Nat` `OfNat` expected types!)
      else if kind == SyntaxKind.numLit then
        let numStr := Syntax.getAtomVal (args.getD 0 .missing)
        let n := (parseNatLiteral numStr).getD 0
        let rawLit := Expr.mkNatLit n
        let st ← get
        let ofNatName := Name.mkStr2 (str% "OfNat") (str% "ofNat")
        let instOfNatNatName := Name.simple (str% "instOfNatNat")
        let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
        -- If expected type is known and NOT `Nat`, try `Elab.V2.Coe.elabNatLitCoeV2` (`OfNat α n`)
        -- and algebraic `Zero.zero` (`0`) / `One.one` (`1`) fallback for Mathlib monoids/rings!
        let v2Lit? : Option Ix.Expr ← match expectedType? with
          | some expTy =>
            let expW ← whnf fuel (← instantiateMVars 16 expTy)
            if expW != natConst && !hasExprMVar expW && st.env.contains (Name.simple (str% "OfNat")) then
              let ctxNow ← read
              let ps := toPostponeStateForClasses st [Name.simple (str% "OfNat"), Name.simple (str% "Zero"), Name.simple (str% "One")]
              match Ix.Frontend.Elab.V2.elabNatLitCoeV2 ctxNow ps n (some expW) with
              | (some cRes, ps1) =>
                set ps1.metaState.elabState
                pure (some cRes.expr)
              | (none, _) =>
                -- Direct algebraic `0 : α` via `Zero.zero` / `1 : α` via `One.one` when `[Zero α]`/`[One α]` is reachable!
                let tryAlgLit (clsNm fnNm : Ix.Name) : IxElabM (Option Ix.Expr) := do
                  if !st.env.contains clsNm || !st.env.contains fnNm then return none
                  let (_, uExp) ← ensureSortWithCoe 32 expW
                  let uParam := match normalizeLevel uExp with | .succ p _ => p | other => other
                  let clsGoal := Expr.mkApp (Expr.mkConst clsNm #[uParam]) expW
                  match ← synthInstanceWithV2 8 clsGoal with
                  | some instVal =>
                    pure (some (Expr.mkAppN (Expr.mkConst fnNm #[uParam]) #[expW, instVal]))
                  | none => pure none
                if n == 0 then tryAlgLit (Name.simple (str% "Zero")) (Name.mkStr2 (str% "Zero") (str% "zero"))
                else if n == 1 then tryAlgLit (Name.simple (str% "One")) (Name.mkStr2 (str% "One") (str% "one"))
                else pure none
            else pure none
          | none => pure none
        match v2Lit? with
        | some litV2 =>
          ensureHasType fuel stx litV2 expectedType?
        | none =>
          let litExpr :=
            if st.env.contains ofNatName && st.env.contains instOfNatNatName then
              let instExpr := Expr.mkApp (Expr.mkConst instOfNatNatName #[]) rawLit
              Expr.mkAppN (Expr.mkConst ofNatName #[Level.mkZero]) #[natConst, rawLit, instExpr]
            else
              rawLit
          ensureHasKnownType fuel stx litExpr natConst expectedType?
      -- 3.6. String literal
      else if kind == SyntaxKind.strLit then
        let strVal := Syntax.getAtomVal (args.getD 0 .missing)
        let litExpr := Expr.mkStrLit strVal
        ensureHasType fuel stx litExpr expectedType?
      -- 3.7. Character literal `'c'` (`Char.ofNat code` or nat literal fallback)
      else if kind == SyntaxKind.charLit then
        let chStr := Syntax.getAtomVal (args.getD 0 .missing)
        let code := match decodeUtf8Codepoints (Sym.ofString chStr) with
          | c :: _ => c
          | []     => 0
        let st ← get
        let charOfNat := Name.mkStr2 (str% "Char") (str% "ofNat")
        let res :=
          if st.env.contains charOfNat then
            Expr.mkApp (Expr.mkConst charOfNat #[]) (Expr.mkNatLit code)
          else
            Expr.mkNatLit code
        ensureHasType fuel stx res expectedType?
      -- 3.8. Content-hash reference `#<64-hex>`
      else if kind == SyntaxKind.hashRef then
        let hexStr := Syntax.getAtomVal (args.getD 0 .missing)
        match parseHexAddress hexStr with
        | none => throwElabError (str% "invalid 64-hex-char content address") (some stx)
        | some addr =>
          let st ← get
          let foundName? := st.env.constOrder.find? fun nm =>
            Name.computeHash nm == addr || st.env.importMap.lookupName? nm == some addr
          match foundName? with
          | some nm =>
            let (e, _) ← mkConstWithFreshMVarLevels nm
            ensureHasType fuel stx e expectedType?
          | none =>
            throwElabError (str% "unresolved content address") (some stx)
      -- 3.9. Explicit `@ident.{u, v}` or `ident.{u, v}` (`SyntaxKind.explicitTerm`)
      else if kind == SyntaxKind.explicitTerm then
        let isAt := Syntax.getAtomVal (args.getD 0 .missing) == (str% "@")
        let idStx := if isAt then args.getD 1 .missing else args.getD 0 .missing
        let univsNode := if isAt then args.getD 2 .missing else args.getD 1 .missing
        let explicitLvls? ←
          if Syntax.isNone univsNode then
            pure none
          else
            let ls ← elabLevelList fuel (Syntax.getArgs univsNode).toList []
            pure (some ls)
        let e ← elabIdentWithLevels fuel idStx explicitLvls?
        if isAt then
          match expectedType? with
          | none => return e
          | some expTy =>
            let actTy ← inferType fuel e
            let ok ← isDefEq fuel actTy expTy
            if !ok then throwElabError "type mismatch on @-explicit term" (some stx)
            instantiateMVars 16 e
        else
          ensureHasType fuel stx e expectedType?
      -- 3.10. Type ascription `(e : vPref T)`
      else if kind == SyntaxKind.typeAscription then
        let termStx := args.getD 1 .missing
        let tyStx   := args.getD 4 .missing
        let ascTy ← elabRec tyStx none
        let _ ← ensureSort 32 ascTy
        let e ← elabRec termStx (some ascTy)
        ensureHasType fuel stx e expectedType?
      -- 3.11. Non-dependent function arrow `A → !B` (`SyntaxKind.arrowTerm`)
      else if kind == SyntaxKind.arrowTerm then
        let domStx    := args.getD 0 .missing
        let vPrefNode := args.getD 2 .missing
        let codStx    := args.getD 3 .missing
        let isExpProp : Bool := match expectedType? with
          | some (.sort (.zero _) _) => true
          | _ => false
        let domTy ← elabRec domStx none
        let _ ← ensureSortIfNotForall 32 domTy
        let retContract := (decodeContractPrefix vPrefNode).toValueContract
        let codTy ← withLocalDecl Name.mkAnon domTy .default default fun fvId _ => do
          let cTy ← elabRec codStx (if isExpProp then some Expr.mkProp else none)
          if !isExpProp then
            let _ ← ensureSortIfNotForall 32 cTy
          return abstractFVar fvId cTy
        let arrowExpr := Expr.mkForallContract Name.mkAnon domTy codTy .default default retContract
        if isExpProp then
          instantiateMVars 16 arrowExpr
        else
          ensureHasType fuel stx arrowExpr expectedType?
      -- 3.12. Dependent Pi `forall binders, vPref body` or `(binders) → vPref body` (`SyntaxKind.forallTerm`)
      else if kind == SyntaxKind.forallTerm then
        let isKw := match args[0]? with
          | some (.atom _ kw) => Sym.beq kw (s% "forall") || Sym.beq kw (s% "∀")
          | _ => false
        let bindersNode := if isKw then args.getD 1 .missing else args.getD 0 .missing
        let vPrefNode   := if isKw then args.getD 3 .missing else args.getD 2 .missing
        let bodyStx     := if isKw then args.getD 4 .missing else args.getD 3 .missing
        let retContract := (decodeContractPrefix vPrefNode).toValueContract
        let isExpProp : Bool := match expectedType? with
          | some (.sort (.zero _) _) => true
          | _ => false
        let groups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
        let piExpr ← elabBinderGroups elabRec groups #[] fun fvars => do
          let bodyTy ← elabRec bodyStx (if isExpProp then some Expr.mkProp else none)
          if !isExpProp then
            let _ ← ensureSortIfNotForall 32 bodyTy
          mkForallFVars fvars bodyTy retContract
        if isExpProp then
          instantiateMVars 16 piExpr
        else
          ensureHasType fuel stx piExpr expectedType?
      -- 3.13. Lambda `fun binders => body`
      else if kind == SyntaxKind.funTerm then
        elabTermFun fuel elabRec stx args expectedType?
      -- 3.14. `let` and `let borrow`
      else if kind == SyntaxKind.letTerm || kind == SyntaxKind.letBorrowTerm then
        elabTermLet fuel elabRec stx kind args expectedType?
      -- 3.14b. `let rec`
      else if kind == SyntaxKind.letRecTerm then
        elabTermLetRec fuel elabRec stx args expectedType?
      -- 3.15. `have h [: T] := v; body`
      else if kind == SyntaxKind.haveTerm then
        let idStx     := args.getD 1 .missing
        let optTyNode := args.getD 2 .missing
        let valStx    := args.getD 4 .missing
        let bodyStx   := args.getD 6 .missing
        let hName :=
          let id := Syntax.getId idStx
          if Name.isAnonymous id then Name.simple (str% "h") else id
        let expTy? ←
          if Syntax.getNumArgs optTyNode >= 2 then
            let t ← elabRec (Syntax.getArg optTyNode 1) none
            let _ ← ensureSort 32 t
            pure (some t)
          else
            pure none
        let vExpr ← elabRec valStx expTy?
        let vTy ← match expTy? with
          | some t => pure t
          | none   => inferType fuel vExpr
        withLetDecl hName vTy vExpr default .value true fun fvId _ => do
          let bodyExpr ← elabRec bodyStx expectedType?
          let absBody := abstractFVar fvId bodyExpr
          let lc : Ixon.LetContract := { nonDep := true, kind := .value, binder := default }
          modify fun st => { st with localLetContracts := st.localLetContracts.push lc }
          let res := Expr.mkLetE hName vTy vExpr absBody true
          ensureHasType fuel stx res expectedType?
      -- 3.16. Projection `base.field`, `base.0`, or expected-type leading-dot `.ctor` (`Elab.V2.DotNotation`!)
      else if kind == SyntaxKind.projTerm then
        let baseStx  := args.getD 0 .missing
        let fieldStx := args.getD 2 .missing
        if Syntax.isOfKind baseStx SyntaxKind.holeTerm then
          let fieldId := Syntax.getId fieldStx
          let ctxNow ← read
          let stNow ← get
          let ps := toPostponeStateLight stNow
          match Ix.Frontend.Elab.V2.elabLeadingDotV2 ctxNow ps fieldId [] expectedType? false with
          | (some dotRes, ps1) =>
            set ps1.metaState.elabState
            ensureHasKnownType fuel stx dotRes.expr dotRes.resultType expectedType?
          | (none, _) =>
            throwElabError (str% "cannot resolve leading-dot notation without known expected type") (some stx)
        else
          let baseExpr ← elabRec baseStx none
          let projExpr ← elabProjOnExpr fuel baseExpr fieldStx
          ensureHasType fuel stx projExpr expectedType?
      -- 3.17. Binary infix operator `lhs op rhs`
      else if kind == SyntaxKind.binOpTerm then
        elabTermBinOp fuel elabRec stx args expectedType?
      -- 3.18. Unary operator (`¬`, `!`, `-`, plus Mathlib prefix ops `↑`, `⇑`, `↥`, `~`, `√`, ...)
      else if kind == SyntaxKind.unaryOpTerm then
        let opAtom := args.getD 0 .missing
        let opSymS := Syntax.getAtomSym opAtom
        let opSym := Sym.toString opSymS
        let argStx := args.getD 1 .missing
        if opSym == (str% "↑") then
          -- Explicit coercion `↑x`: try `V2.Coe.coerceTermV2` when expected type is known, else `Coe.coe`
          match expectedType? with
          | some expTy =>
            let argE ← elabRec argStx none
            ensureHasType fuel stx argE (some expTy)
          | none =>
            let appStx := Syntax.mkNode SyntaxKind.appTerm
              #[Syntax.mkSimpleIdent (Name.mkStr2 (str% "Coe") (str% "coe")), argStx]
            elabRec appStx expectedType?
        else
          let fnName :=
            if opSym == (str% "¬") then Name.simple (str% "Not")
            else if opSym == (str% "!") then Name.mkStr2 (str% "Bool") (str% "not")
            else if opSym == (str% "-") then Name.mkStr2 (str% "Neg") (str% "neg")
            else match (lookupMathlibPrefixOp? opSymS).bind (·.targetFn) with
              | some f => FName.toIxName f
              | none   => Name.mkStr2 (str% "Neg") (str% "neg")
          let appStx := Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent fnName, argStx]
          elabRec appStx expectedType?
      -- 3.19. Anonymous constructor `⟨a₁, ..., aₙ⟩`
      else if kind == SyntaxKind.anonCtor then
        elabTermAnonCtor fuel elabRec stx args expectedType?
      -- 3.20. Structure instance `{ [base with] field₁ := val₁, ... }`
      else if kind == SyntaxKind.structInst then
        elabTermStructInst fuel elabRec stx args expectedType?
      -- 3.21. Tuple `(a, b, ...)`
      else if kind == SyntaxKind.tupleTerm then
        if args.size == 2 then
          let st ← get
          let unitCtor :=
            if st.env.contains (Name.mkStr2 (str% "Unit") (str% "unit")) then Name.mkStr2 (str% "Unit") (str% "unit")
            else Name.mkStr2 (str% "PUnit") (str% "unit")
          let (e, _) ← mkConstWithFreshMVarLevels unitCtor
          ensureHasType fuel stx e expectedType?
        else
          let first := args.getD 1 .missing
          let rest := (Syntax.getArgs (args.getD 3 .missing)).toList
          let allElems := first :: rest
          let rec buildPairs : List Stx → Stx
            | []      => Syntax.mkSimpleIdent (Name.mkStr2 (str% "Unit") (str% "unit"))
            | [x]     => x
            | x :: xs =>
              let rhs := buildPairs xs
              let prodMk := Syntax.mkSimpleIdent (Name.mkStr2 (str% "Prod") (str% "mk"))
              Syntax.mkNode SyntaxKind.appTerm
                #[Syntax.mkNode SyntaxKind.appTerm #[prodMk, x], rhs]
          elabRec (buildPairs allElems) expectedType?
      -- 3.22. List literal `[a, b, c]`
      else if kind == SyntaxKind.listLit then
        let elems := (Syntax.getArgs (args.getD 1 .missing)).toList
        let rec buildList : List Stx → Stx
          | []      => Syntax.mkSimpleIdent (Name.mkStr2 (str% "List") (str% "nil"))
          | x :: xs =>
            let tail := buildList xs
            let consId := Syntax.mkSimpleIdent (Name.mkStr2 (str% "List") (str% "cons"))
            Syntax.mkNode SyntaxKind.appTerm
              #[Syntax.mkNode SyntaxKind.appTerm #[consId, x], tail]
        elabRec (buildList elems) expectedType?
      -- 3.23. `if [h :] cond then t else e`
      else if kind == SyntaxKind.ifTerm then
        elabTermIf fuel elabRec stx args expectedType?
      -- 3.24. Pattern matching `match d with | pat => rhs ...`
      else if kind == SyntaxKind.matchTerm then
        elabTermMatch fuel elabRec stx args expectedType?
      -- 3.25. Tactic block `by tac₁; tac₂; ...`
      else if kind == SyntaxKind.byTactic then
        let tacSeq := args.getD 1 .missing
        let goalTy ← match expectedType? with
          | some t => pure t
          | none   =>
            let u ← mkFreshLevelMVar
            mkFreshExprMVar (Expr.mkSort u)
        let rootGoal ← mkFreshExprMVar goalTy (Name.simple (str% "goal"))
        let rootGoalId := match rootGoal with
          | .mvar id _ => id
          | _          => Name.mkAnon
        evalTacticFn elabRec fuel tacSeq rootGoalId
        let stAfter ← get
        let solved ← instantiateMVars 32 rootGoal
        if !stAfter.mctx.isExprAssigned rootGoalId || hasExprMVar solved then
          throwElabError (str% "unsolved tactic goals") (some stx)
        ensureHasType fuel stx solved expectedType?
      -- 3.26. Function application `f a₁ ... aₙ`
      else if kind == SyntaxKind.appTerm then
        elabTermApp fuel elabRec stx expectedType?
      else
        throwElabError (str% "unsupported syntax node in term") (some stx)

/-- Lightweight flat-monad core tactic evaluator for ZK circuits (`rfl`, `exact`,
    `assumption`, `trivial`, `done`, and sequential `;` / newline tactic blocks)
    with zero `Tactic.lean` / `StateT` / `omega` / `ring` / `simp` overhead. -/
def evalCoreTacticStep (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (fuel : Nat) (tac : Stx) (goalId : Ix.Name) : IxElabM Unit := do
  let st ← get
  let some gDecl := st.mctx.findDecl? goalId
    | throwElabError (str% "unknown goal metavariable") (some tac)
  let gTy ← instantiateMVars 32 gDecl.type
  let k := Syntax.getKind tac
  if k == SyntaxKind.tacticRfl || k == SyntaxKind.tacticTrivial then
    let gTyW ← withReader (fun ctx => { ctx with lctx := gDecl.lctx }) (whnf fuel gTy)
    let (hFn, hArgs) := getAppFnArgs gTyW
    match hFn with
    | .const cName cUnivs _ =>
      if cName == Name.simple (str% "Eq") && hArgs.size == 3 then
        let tyArg := hArgs.getD 0 gTyW
        let lhs   := hArgs.getD 1 gTyW
        let rhs   := hArgs.getD 2 gTyW
        let ok ← withReader (fun ctx => { ctx with lctx := gDecl.lctx }) (isDefEq fuel lhs rhs)
        if !ok then
          throwElabError (str% "'rfl' failed: sides are not definitionally equal") (some tac)
        let reflExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "refl")) #[cUnivs.getD 0 Level.mkZero]) #[tyArg, lhs]
        modify fun s => { s with mctx := s.mctx.assignExpr goalId reflExpr }
      else if cName == Name.simple (str% "True") && hArgs.isEmpty then
        modify fun s => { s with mctx := s.mctx.assignExpr goalId (Expr.mkConst (Name.mkStr2 (str% "True") (str% "intro")) #[]) }
      else
        throwElabError (str% "'rfl' failed: goal is not a reflexive equality") (some tac)
    | _ =>
      throwElabError (str% "'rfl' failed: goal is not an equality") (some tac)
  else if k == SyntaxKind.tacticExact then
    let termStx := Syntax.getArg tac 1
    let val ← withReader (fun ctx => { ctx with lctx := gDecl.lctx }) (elabRec termStx (some gTy))
    let valInst ← instantiateMVars 32 val
    modify fun s => { s with mctx := s.mctx.assignExpr goalId valInst }
  else if k == SyntaxKind.tacticAssumption then
    let rec findMatch : List LocalDecl → IxElabM (Option Ix.Expr)
      | [] => pure none
      | d :: rest => do
        let dTy ← instantiateMVars 16 d.type
        let ok ← withReader (fun ctx => { ctx with lctx := gDecl.lctx }) (isDefEq fuel dTy gTy)
        if ok then pure (some (Expr.mkFVar d.fvarId)) else findMatch rest
    match ← findMatch gDecl.lctx.revDecls with
    | some fv => modify fun s => { s with mctx := s.mctx.assignExpr goalId fv }
    | none => throwElabError (str% "'assumption' failed") (some tac)
  else if k == SyntaxKind.tacticDone then
    let stNow ← get
    let solved := instantiateMVarsPure stNow.mctx 32 (Expr.mkMVar goalId)
    if !stNow.mctx.isExprAssigned goalId || hasExprMVar solved then
      throwElabError (str% "tactic 'done' failed: unsolved goals remain") (some tac)
    pure ()
  else
    throwElabError (str% "tactic requires full tactic prover") (some tac)

def evalCoreTacticSeq (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (fuel : Nat) (tacSeq : Stx) (rootGoalId : Ix.Name) : IxElabM Unit := do
  let k := Syntax.getKind tacSeq
  if k == SyntaxKind.tacticSeq || k == SyntaxKind.nullKind then
    let rec runList : List Stx → IxElabM Unit
      | [] => pure ()
      | t :: rest => do
        evalCoreTacticStep elabRec fuel t rootGoalId
        runList rest
    runList (Syntax.getArgs tacSeq).toList
  else
    evalCoreTacticStep elabRec fuel tacSeq rootGoalId

/-- Full bidirectional term elaborator (with the complete tactic engine). -/
def elabTerm (fuel : Nat) (stx : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr :=
  elabTermWith evalTacticSeq fuel stx expectedType?

/-- Core bidirectional term elaborator (compact flat-monad core tactics for ZK circuits). -/
def elabTermCore (fuel : Nat) (stx : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr :=
  elabTermWith evalCoreTacticSeq fuel stx expectedType?

/-- First-order entry wrapper for `elabTermCore` (explicit `ctx`, `st`). -/
def elabTermCorePure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (stx : Stx)
    (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  elabTermCore fuel stx expectedType? ctx st

end Ix.Frontend.Elab
