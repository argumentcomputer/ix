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

/-- Bound-aware free identifier collector: collects all identifier references in `s` that are NOT
    bound in `bound` (properly tracking local binders in `fun`, `∀`/`forall`, `let`, `have`, and
    `_bigOp` so `instance : Union (Finset α) := ⟨fun s t => ...⟩` does NOT capture section variables
    `{s t : Finset α}` as phantom parameters!). -/
def collectFreeStxIdentNames (fuel : Nat) (s : Stx) (bound : NameSet) (acc : NameSet) : NameSet :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match s with
    | .ident _ _ idF =>
      let nm := FName.toIxName idF
      let rootNm := match Name.components nm with | r :: _ => Name.simple r | [] => nm
      if bound.contains nm || bound.contains rootNm then acc
      else
        let acc1 := acc.insert nm
        match Name.components nm with
        | r :: _ :: _ => acc1.insert (Name.simple r)
        | _ => acc1
    | .node _ kF args =>
      let kind := FName.toIxName kF
      let rec scanBinderGroups (b0 : NameSet) (a0 : NameSet) : List ParsedBinderGroup → NameSet × NameSet
        | [] => (b0, a0)
        | g :: rest =>
          let a1 := match g.typeStx? with
            | some ty => collectFreeStxIdentNames f ty b0 a0
            | none => a0
          let b1 := g.names.foldl (fun b nm => if Name.isAnonymous nm then b else b.insert nm) b0
          scanBinderGroups b1 a1 rest
      if kind == SyntaxKind.funTerm then
        let groups := (Syntax.getArgs (args.getD 1 .missing)).toList.map decodeBinderNode
        let (b1, a1) := scanBinderGroups bound acc groups
        collectFreeStxIdentNames f (args.getD 3 .missing) b1 a1
      else if kind == SyntaxKind.forallTerm then
        let isKw := match args[0]? with
          | some (.atom _ kw) => Sym.beq kw (s% "forall") || Sym.beq kw (s% "∀")
          | _ => false
        let bindersNode := if isKw then args.getD 1 .missing else args.getD 0 .missing
        let bodyStx     := if isKw then args.getD 4 .missing else args.getD 3 .missing
        let groups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
        let (b1, a1) := scanBinderGroups bound acc groups
        collectFreeStxIdentNames f bodyStx b1 a1
      else if kind == SyntaxKind.letTerm || kind == SyntaxKind.letBorrowTerm then
        let isBorrow := kind == SyntaxKind.letBorrowTerm
        let idStx       := if isBorrow then args.getD 3 .missing else args.getD 2 .missing
        let bindersNode := if isBorrow then args.getD 4 .missing else args.getD 3 .missing
        let optTyNode   := if isBorrow then args.getD 5 .missing else args.getD 4 .missing
        let valStx      := if isBorrow then args.getD 7 .missing else args.getD 6 .missing
        let bodyStx     := if isBorrow then args.getD 9 .missing else args.getD 8 .missing
        let groups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
        let (bInner, a1) := scanBinderGroups bound acc groups
        let a2 := collectFreeStxIdentNames f optTyNode bInner a1
        let a3 := collectFreeStxIdentNames f valStx bInner a2
        let nm := Syntax.getId idStx
        let bBody := if Name.isAnonymous nm then bound else bound.insert nm
        collectFreeStxIdentNames f bodyStx bBody a3
      else if kind == SyntaxKind.haveTerm then
        let idStx     := args.getD 1 .missing
        let optTyNode := args.getD 2 .missing
        let valStx    := args.getD 4 .missing
        let bodyStx   := args.getD 6 .missing
        let a1 := collectFreeStxIdentNames f optTyNode bound acc
        let a2 := collectFreeStxIdentNames f valStx bound a1
        let nm := Syntax.getId idStx
        let bBody := if Name.isAnonymous nm then bound else bound.insert nm
        collectFreeStxIdentNames f bodyStx bBody a2
      else
        let rec goArgs : List Stx → NameSet → NameSet
          | [], a => a
          | c :: cs, a => goArgs cs (collectFreeStxIdentNames f c bound a)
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
      collectFreeStxIdentNames 256 stx shadowed u) used0
    -- When `FunLike` appears in `usedInit` (from `M →ₛₗ[τ₁₂] M₂`, where Parser drops the
    -- semilinear ring-hom subscript `τ₁₂` from syntax!), treat `RingHom` (`→+*`) section variables
    -- whose carrier deps are used like `[instImplicit]` so `tryLinearMap` sees `τ₁₂` in `lctx`!
    let hasFunLikeRef := usedInit.contains (Name.simple (str% "FunLike"))
    let isImplicitRingHomGroup (g : ParsedBinderGroup) : Bool :=
      hasFunLikeRef && g.binderInfo != .default &&
      match g.typeStx? with
      | some ty =>
        let ids := collectStxIdentNames 64 ty NameSet.empty
        ids.contains (Name.simple (str% "FunLike")) || ids.contains (Name.simple (str% "RingHom"))
      | none => false
    -- Collect rings connected by a `RingHom` (`→+*`) section var (e.g. `{τ₁₂ : R →+* R₂}`), so when
    -- `hasFunLikeRef` holds (`M →ₛₗ[τ₁₂] M₂`, where parser drops `[τ₁₂]`), `[Module R₂ M₂]` with
    -- `M₂ ∈ used` pulls `R₂`, `[Semiring R₂]`, and `{τ₁₂ : R →+* R₂}` into `used`!
    let ringHomVarRings : NameSet :=
      if !hasFunLikeRef then NameSet.empty
      else varGroups.foldl (fun acc g =>
        if isImplicitRingHomGroup g then
          match g.typeStx? with
          | some ty =>
            let ids := collectStxIdentNames 64 ty NameSet.empty
            ids.foldl (fun s nm => if allVarNames.contains nm then s.insert nm else s) acc
          | none => acc
        else acc) NameSet.empty
    -- Check if an `[instImplicit]` binder's head class is an `outParam`-driven class
    -- (`FunLike`/`DFunLike`/`SetLike`/`EquivLike`/`*HomClass`/`*Class`/`CoeFun`/`CoeSort`)
    -- where ONLY the primary carrier argument (arg 0) needs to be in `used`, pulling `outParam`
    -- type variables (like `S` in `[FunLike F R S]`) transitively into `used`!
    let isOutParamInputMatch (ty : Stx) (used : NameSet) : Bool :=
      let rec peelApp : Nat → Stx → List Stx → Stx × List Stx
        | 0, s, acc => (s, acc)
        | k + 1, s, acc =>
          if Syntax.isOfKind s SyntaxKind.appTerm then
            peelApp k (Syntax.getArg s 0) (Syntax.getArg s 1 :: acc)
          else (s, acc)
      let (hdStx, argStxs) := peelApp 16 ty []
      match hdStx with
      | .ident _ _ idF =>
        let last := (Name.components (FName.toIxName idF)).getLastD (str% "")
        let isOutParamCls : Bool :=
          last.endsWith "Like" || last.endsWith "Class" ||
          last == (str% "CoeFun") || last == (str% "CoeSort") || last == (str% "CoeOut")
        if isOutParamCls then
          match argStxs[0]? with
          | some a0 =>
            let a0Deps := (collectStxIdentNames 32 a0 NameSet.empty).toList.filter fun nm => allVarNames.contains nm
            !a0Deps.isEmpty && a0Deps.all (fun nm => !shadowed.contains nm && used.contains nm)
          | none => false
        else if hasFunLikeRef && last == (str% "Module") && !ringHomVarRings.isEmpty then
          match argStxs[0]?, argStxs[1]? with
          | some rStx, some mStx =>
            let rDeps := (collectStxIdentNames 32 rStx NameSet.empty).toList.filter fun nm => allVarNames.contains nm
            let mDeps := (collectStxIdentNames 32 mStx NameSet.empty).toList.filter fun nm => allVarNames.contains nm
            !mDeps.isEmpty && mDeps.all (fun nm => !shadowed.contains nm && used.contains nm) &&
            !rDeps.isEmpty && rDeps.all (fun nm => !shadowed.contains nm && ringHomVarRings.contains nm)
          | _, _ => false
        else false
      | _ => false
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
        if g.binderInfo == .instImplicit || isImplicitRingHomGroup g then
          let nameHit := g.names.any fun nm => !Name.isAnonymous nm && !shadowed.contains nm && used.contains nm
          let depsMatch := match g.typeStx? with
            | none => false
            | some ty =>
              let ids := collectStxIdentNames 128 ty NameSet.empty
              let depVars := ids.toList.filter fun nm => allVarNames.contains nm
              (!depVars.isEmpty && depVars.all (fun nm => !shadowed.contains nm && used.contains nm)) ||
              (g.binderInfo == .instImplicit && isOutParamInputMatch ty used)
          if nameHit || depsMatch then
            let (u1, ch1) := addTyDeps used
            let (u2, ch2) :=
              if g.binderInfo == .instImplicit then (u1, ch1)
              else g.names.foldl (fun (acc, ch) nm =>
                if Name.isAnonymous nm || shadowed.contains nm || acc.contains nm then (acc, ch)
                else (acc.insert nm, true)) (u1, ch1)
            oneSweepRev rest u2 (changed || ch2)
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
              (!depVars.isEmpty && depVars.all (fun nm => !shadowed.contains nm && usedFinal.contains nm)) ||
              isOutParamInputMatch ty usedFinal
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
        let (instRem1, idt1, work1) := addEntries entries instRem idt work
        bfs fuel instRem1 work1 seen1 reg1 idt1
  let (reg, idt) := bfs maxClasses maxInsts seedClasses NameSet.empty
    Ix.Frontend.Elab.Meta.ClassRegistry.empty Ix.Frontend.Elab.Meta.InstanceDiscrTree.empty
  { metaState := Ix.Frontend.Elab.Meta.MetaV2State.ofElabState st
    idt, reg
    maxSynthSteps := 48 }

/-- Build a scoped `V2.PostponeState` indexing ONLY the classes reachable from `seedClasses`
    so V2 synthesis stays fast even when hundreds of Mathlib instances are loaded! -/
def toPostponeStateForClasses (st : ElabState) (seedClasses : List Ix.Name) :
    Ix.Frontend.Elab.V2.PostponeState :=
  toPostponeStateForClassesCap st seedClasses 12 64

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
  -- Do NOT run expensive global tabled search when EVERY argument of the goal is an unassigned MVar
  -- (e.g. `PartialOrder ?α`, `Zero ?α`, `CanonicallyOrderedAdd ?α`): leave postponed until unified!
  let (gFn, gArgs) := getAppFnArgs (stripMData goalInst)
  let allArgsUnassignedMVar : Bool :=
    match gFn with
    | .const clsName _ _ =>
      let arg0IsMVar : Bool := match gArgs[0]? with
        | some a0 => match stripMData a0 with | .mvar _ _ => true | _ => false
        | none => false
      let skipArg0MVarCls : Bool :=
        arg0IsMVar &&
        (clsName == Name.simple (str% "HPow") || clsName == Name.simple (str% "Pow") ||
         clsName == Name.simple (str% "HAdd") || clsName == Name.simple (str% "HMul") ||
         clsName == Name.simple (str% "HSub") || clsName == Name.simple (str% "HDiv") ||
         clsName == Name.simple (str% "HSMul") || clsName == Name.simple (str% "SMul") ||
         clsName == Name.simple (str% "Coe") || clsName == Name.simple (str% "CoeT") ||
         clsName == Name.simple (str% "CoeTC") || clsName == Name.simple (str% "CoeOut") ||
         clsName == Name.simple (str% "CoeFun") || clsName == Name.simple (str% "CoeSort") ||
         clsName == Name.simple (str% "DFunLike") || clsName == Name.simple (str% "FunLike"))
      skipArg0MVarCls ||
      (!gArgs.isEmpty && gArgs.all (fun a => match stripMData a with | .mvar _ _ => true | _ => false))
    | _ => true
  if allArgsUnassignedMVar then
    return none
  let ps := match gFn with
    | .const clsName _ _ => toPostponeStateForClasses st [clsName]
    | _ => if st.env.instances.length <= 64 then toPostponeStateV2 st else toPostponeStateLight st
  let (res?, ms1, _, _) :=
    Ix.Frontend.Elab.Meta.synthInstanceV2? ctx ps.cfg ps.idt ps.reg ps.filter ps.xcache ps.metaState goalInst none false 48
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
  let rem0 ← passDirect goals []
  let rem ← if rem0.isEmpty || rem0.length == goals.length then pure rem0 else passDirect rem0 []
  -- Only run cross-goal `V2.Postpone` fixpoint when >= 2 goals remain so outParam/inter-goal
  -- dependencies can actually unlock each other (avoiding redundant re-search on a single failed goal).
  if rem.length >= 2 then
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
      else if st.env.instances.length <= 64 then toPostponeStateV2 st
      else toPostponeStateForClasses st clsSeeds
    for g in rem do
      match stripMData g with
      | .mvar mvId _ =>
        if !ps.isAssigned mvId then
          ps := ps.enqueueSynthetic mvId .typeClass ctx.lctx 1000
      | _ => pure ()
    if !ps.queue.isEmpty then
      let res := Ix.Frontend.Elab.V2.synthesizeSyntheticMVarsUsingDefault ctx ps
        (Ix.Frontend.Elab.V2.mkV2SyntheticHandlers {}) 3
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

/-- Construct a proper `SyntaxKind.funTerm` binding untyped `varNames` with `SyntaxKind.explicitBinder`
    nodes (so `elabTermFun` / `decodeBinderNode` binds every variable cleanly!). -/
def mkUntypedFunStx (varNames : List Ix.Name) (bodyStx : Stx) : Stx :=
  let bNodes := Array.mk <| varNames.map fun nm =>
    Syntax.mkNode SyntaxKind.explicitBinder
      #[Syntax.mkNode SyntaxKind.binderPrefix #[], Syntax.mkNullNode #[Syntax.mkSimpleIdent nm],
        Syntax.mkNode SyntaxKind.valuePrefix #[], Syntax.mkNullNode #[]]
  Syntax.mkNode SyntaxKind.funTerm
    #[Syntax.mkSimpleAtom (str% "fun"), Syntax.mkNullNode bNodes,
      Syntax.mkSimpleAtom (str% "=>"), bodyStx]

/-- Project a functional structure (`Equiv`, `Function.Embedding`, `LinearMap`, `AffineEquiv`,
    `LieEquiv`, `RingHom`, `OpenPartialHomeomorph`, `AbsoluteValue`) through up to `depth`
    subobject hops to its `.toFun` field when `DFunLike`/`FunLike`/`CoeFun` synthesis didn't apply. -/
def tryStructToFunProj (fuel : Nat) : Nat → Ix.Expr → Ix.Expr → IxElabM (Option (Ix.Expr × Ix.Expr))
  | 0, _, _ => pure none
  | depth + 1, eCur, tCur => do
    let stNow ← get
    let tW ← whnf fuel tCur
    match getAppFn (stripMData tW) with
    | .const sNm _ _ =>
      match stNow.env.structTable.get? sNm with
      | none => pure none
      | some sInfo =>
        match sInfo.fields.find? (fun f => f.fieldName == Name.simple (str% "toFun")) with
        | some fInfo =>
          let projE := Expr.mkProj sNm fInfo.fieldIdx eCur
          match ← observing? (inferType fuel projE) with
          | some projTy =>
            let projTyW ← whnfForall fuel (← instantiateMVars 16 projTy)
            match stripMData projTyW with
            | .forallE .. => pure (some (projE, projTyW))
            | _ => pure none
          | none => pure none
        | none =>
          let subFields := sInfo.fields.toList.filter fun f =>
            f.isSubobject || (((Name.components f.fieldName).getLastD (str% "")).startsWith "to")
          let rec trySubs : List StructFieldInfo → IxElabM (Option (Ix.Expr × Ix.Expr))
            | [] => pure none
            | sf :: restSf => do
              let subE := Expr.mkProj sNm sf.fieldIdx eCur
              match ← observing? (inferType fuel subE) with
              | some subTy =>
                match ← tryStructToFunProj fuel depth subE subTy with
                | some hit => pure (some hit)
                | none => trySubs restSf
              | none => trySubs restSf
          trySubs subFields
    | _ => pure none

/-- Extract a field `targetField : targetDom` from a structure `baseExpr : baseTy` across
    up to `depth` subobject hops (`{ β with }` subclass-to-parent coercion, e.g.
    `SeminormedRing → NonUnitalSeminormedRing`, `Inhabited` spread, etc.)! -/
def tryStructFieldFromBase (fuel : Nat) (targetField : Ix.Name) (targetDom : Ix.Expr) :
    Nat → Ix.Expr → Ix.Expr → IxElabM (Option Ix.Expr)
  | 0, _, _ => pure none
  | depth + 1, curE, curTy => do
    let st ← get
    let curW ← whnf fuel (← instantiateMVars 16 curTy)
    let exactOk? ← observing? do
      let ok ← isDefEq fuel curW targetDom
      unless ok do throwElabError (str% "no")
    if exactOk?.isSome then
      let _ ← isDefEq fuel curW targetDom
      return some curE
    match getAppFn (stripMData curW) with
    | .const curS _ _ =>
      match st.env.structTable.get? curS with
      | none => pure none
      | some sInfo =>
        match sInfo.fields.find? (fun sf => sf.fieldName == targetField) with
        | some sf =>
          let pE := Expr.mkProj curS sf.fieldIdx curE
          let ok? ← observing? do
            let pT ← inferType fuel pE
            let eqOk ← isDefEq fuel pT targetDom
            unless eqOk do throwElabError (str% "no")
            return pE
          if ok?.isSome then return ok?
        | none => pure ()
        let subFields := sInfo.fields.toList.filter fun sf =>
          sf.isSubobject || (((Name.components sf.fieldName).getLastD (str% "")).startsWith "to")
        let rec trySubs : List StructFieldInfo → IxElabM (Option Ix.Expr)
          | [] => pure none
          | sf :: rest => do
            let subE := Expr.mkProj curS sf.fieldIdx curE
            match ← observing? (inferType fuel subE) with
            | some subTy =>
              match ← tryStructFieldFromBase fuel targetField targetDom depth subE subTy with
              | some hit => pure (some hit)
              | none => trySubs rest
            | none => trySubs rest
        trySubs subFields
    | _ => pure none

/-- Collect unassigned class-typed expression MVars occurring in `e` and solve them via `solveInstGoals`
    (ensuring `V2.elabDotNotationV2` results like `t.2.ndunion s.1` solve `[DecidableEq α]` cleanly!). -/
def solveUnassignedClassMVarsInExpr (fuel : Nat) (e : Ix.Expr) : IxElabM Unit := do
  let st ← get
  let eInst := instantiateMVarsPure st.mctx 64 e
  if !hasExprMVar eInst then return ()
  let isDecAbbrev (c : Ix.Name) : Bool :=
    c == Name.simple (str% "DecidableEq") || c == Name.simple (str% "DecidablePred") ||
    c == Name.simple (str% "DecidableRel") || c == Name.simple (str% "DecidableLE") ||
    c == Name.simple (str% "DecidableLT") || c == Name.simple (str% "Decidable")
  let rec collect : Nat → Ix.Expr → List Ix.Name → List Ix.Name
    | 0, _, acc => acc
    | f + 1, cur, acc =>
      match cur with
      | .mvar id _ =>
        if !st.mctx.isExprAssigned id && !acc.contains id then
          match st.mctx.findDecl? id with
          | some md =>
            let tyI := instantiateMVarsPure st.mctx 16 md.type
            match getAppFn (stripMData tyI) with
            | .const c _ _ =>
              if isDecAbbrev c || st.env.classSet.contains c || st.env.instancesByClass.contains c then
                id :: acc
              else acc
            | _ =>
              let rec isDecRet : Nat → Ix.Expr → Bool
                | 0, _ => false
                | k + 1, .forallE _ _ b _ _ => isDecRet k b
                | _ + 1, t =>
                  match getAppFn (stripMData t) with
                  | .const c _ _ => isDecAbbrev c
                  | _ => false
              if isDecRet 8 (stripMData tyI) then id :: acc else acc
          | none => acc
        else acc
      | .app fn a _ => collect f a (collect f fn acc)
      | .lam _ t b _ _ => collect f b (collect f t acc)
      | .forallE _ t b _ _ => collect f b (collect f t acc)
      | .letE _ t v b _ _ => collect f b (collect f v (collect f t acc))
      | .proj _ _ s _ => collect f s acc
      | .mdata _ x _ => collect f x acc
      | _ => acc
  let mvIds := (collect 128 eInst []).reverse
  if !mvIds.isEmpty then
    solveInstGoals fuel (mvIds.map Expr.mkMVar)

/-- Unify corresponding pairs of expressions via `isDefEq`. -/
def unifyExprPairs (fuel : Nat) : List (Ix.Expr × Ix.Expr) → IxElabM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    let _ ← isDefEq fuel a b
    unifyExprPairs fuel rest

/-- Elaborate a `.field` or `.0` projection on an already-elaborated `baseExpr`. -/
def elabProjOnExpr (fuel : Nat) (baseExpr : Ix.Expr) (fieldStx : Stx)
    (expectedType? : Option Ix.Expr := none) : IxElabM Ix.Expr := do
  -- 1. Numeric projection `base.0`, `base.1`, `base.2` (1-based `.1`/`.2` or 0-based `.0`),
  --    first inserting leading implicit/instance arguments (e.g. `mem_ndunion.2`, `mem_ker.1`!)
  if Syntax.isOfKind fieldStx SyntaxKind.numLit then
    let nStr := Syntax.getAtomVal (Syntax.getArg fieldStx 0)
    let rawIdx := (parseNatLiteral nStr).getD 0
    let baseTy0 ← inferType fuel baseExpr
    let (baseApplied, instGs, baseTy) ← insertImplicitArgs 16 baseExpr baseTy0 []
    let baseTyWhnf ← whnf fuel (← instantiateMVars 16 baseTy)
    let (headFn, _) := getAppFnArgs baseTyWhnf
    match headFn with
    | .const structName _ _ =>
      solveInstGoals fuel instGs.reverse
      let idx := if rawIdx > 0 then rawIdx - 1 else 0
      return Expr.mkProj structName idx (← instantiateMVars 16 baseApplied)
    | .mvar _ _ =>
      -- Unconstrained bigOp binder `i : ?M` with `i.1` where `expectedType?` is `Nat` (e.g. `l[i.1]`!):
      let stP ← get
      let expIsNat : Bool := match expectedType? with
        | some eT =>
          match getAppFn (stripMData (instantiateMVarsPure stP.mctx 16 eT)) with
          | .const c _ _ => c == Name.simple (str% "Nat")
          | _ => false
        | none => false
      if rawIdx == 1 && expIsNat && stP.env.contains (Name.simple (str% "Fin")) &&
         stP.env.contains (Name.simple (str% "Nat")) then
        let nMv ← mkFreshExprMVar (Expr.mkConst (Name.simple (str% "Nat")) #[])
        let finTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Fin")) #[]) nMv
        let ok ← isDefEq fuel baseTyWhnf finTy
        if ok then
          solveInstGoals fuel instGs.reverse
          return Expr.mkProj (Name.simple (str% "Fin")) 0 (← instantiateMVars 16 baseApplied)
        else throwElabError (str% "cannot project index from non-structure type") (some fieldStx)
      else
        throwElabError (str% "cannot project index from non-structure type") (some fieldStx)
    | _ =>
      throwElabError (str% "cannot project index from non-structure type") (some fieldStx)
  else
    let fieldId := Syntax.getId fieldStx
    let baseTy0 ← inferType fuel baseExpr
    let baseTy ← instantiateMVars 16 baseTy0
    let st0 ← get
    -- 1b. Check UN-UNFOLDED `baseTy` head FIRST (preserves `abbrev`/`def` type aliases such as
    --     `Set`, `Ideal`, `Filter`, `Const`, `Comp`, `Submodule`, `Subgroup`, `Scheme`!)
    let rawHit? : Option Ix.Expr ← match getAppFn (stripMData baseTy) with
      | .const rawTypeName _ _ =>
        match st0.env.structTable.get? rawTypeName with
        | some sInfo =>
          match sInfo.fields.find? (fun f => f.fieldName == fieldId) with
          | some fInfo => pure (some (Expr.mkProj rawTypeName fInfo.fieldIdx baseExpr))
          | none =>
            let rawMethod := Name.append rawTypeName fieldId
            if st0.env.contains rawMethod then
              observing? do
                let ctxNow ← read
                let ps := toPostponeStateLight st0
                match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
                | (some dotRes, ps1) =>
                  set ps1.metaState.elabState
                  solveUnassignedClassMVarsInExpr fuel dotRes.expr
                  return (← instantiateMVars 16 dotRes.expr)
                | (none, _) =>
                  let (mConst, mTy) ← mkConstWithFreshMVarLevels rawMethod
                  let (applied, instGoals, afterTy) ← insertImplicitArgs 16 mConst mTy []
                  match stripMData (← whnfForall fuel afterTy) with
                  | .forallE _ dom _ _ _ =>
                    let ok ← isDefEq fuel baseTy dom
                    unless ok do throwElabError (str% "dot method domain mismatch") (some fieldStx)
                    solveInstGoals fuel instGoals.reverse
                    return Expr.mkApp applied baseExpr
                  | _ => throwElabError (str% "dot method not a function") (some fieldStx)
            else pure none
        | none =>
          let rawMethod := Name.append rawTypeName fieldId
          if st0.env.contains rawMethod then
            observing? do
              let ctxNow ← read
              let ps := toPostponeStateLight st0
              match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
              | (some dotRes, ps1) =>
                set ps1.metaState.elabState
                solveUnassignedClassMVarsInExpr fuel dotRes.expr
                return (← instantiateMVars 16 dotRes.expr)
              | (none, _) =>
                let (mConst, mTy) ← mkConstWithFreshMVarLevels rawMethod
                let (applied, instGoals, afterTy) ← insertImplicitArgs 16 mConst mTy []
                match stripMData (← whnfForall fuel afterTy) with
                | .forallE _ dom _ _ _ =>
                  let ok ← isDefEq fuel baseTy dom
                  unless ok do throwElabError (str% "dot method domain mismatch") (some fieldStx)
                  solveInstGoals fuel instGoals.reverse
                  return Expr.mkApp applied baseExpr
                | _ => throwElabError (str% "dot method not a function") (some fieldStx)
          else pure none
      | _ => pure none
    if let some hit := rawHit? then
      return hit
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
            let (applied, instGoals, afterTy) ← insertImplicitArgs 16 mConst mTy []
            let directOk? ← observing? do
              match stripMData (← whnfForall fuel afterTy) with
              | .forallE _ dom _ _ _ =>
                let ok ← isDefEq fuel baseTyWhnf dom
                unless ok do
                  let okRaw ← isDefEq fuel baseTy dom
                  unless okRaw do throwElabError (str% "dot method dom mismatch") (some fieldStx)
                solveInstGoals fuel instGoals.reverse
                return Expr.mkApp applied baseExpr
              | _ => throwElabError (str% "dot method not fn") (some fieldStx)
            match directOk? with
            | some hit => return hit
            | none =>
              let ctxNow ← read
              let ps := toPostponeStateLight st
              match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
              | (some dotRes, ps1) =>
                set ps1.metaState.elabState
                solveUnassignedClassMVarsInExpr fuel dotRes.expr
                return (← instantiateMVars 16 dotRes.expr)
              | (none, _) =>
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
                  let (tpApp, tpInsts, tpAfter) ← insertImplicitArgs 16 tpConst tpTy []
                  match stripMData (← whnfForall fuel tpAfter) with
                  | .forallE _ tpDom _ _ _ =>
                    let _ ← isDefEq fuel baseTyWhnf tpDom
                  | _ => pure ()
                  solveInstGoals fuel tpInsts.reverse
                  pure (Expr.mkApp tpApp baseExpr)
                else
                  pure baseExpr
              let pMethodName := Name.append pName fieldId
              let (mConst, mTy) ← mkConstWithFreshMVarLevels pMethodName
              let (applied, instGoals, afterTy) ← insertImplicitArgs 16 mConst mTy []
              match stripMData (← whnfForall fuel afterTy) with
              | .forallE _ dom _ _ _ =>
                let cBaseTy ← inferType fuel coercedBase
                let _ ← isDefEq fuel cBaseTy dom
              | _ => pure ()
              solveInstGoals fuel instGoals.reverse
              return Expr.mkApp applied coercedBase
            | none =>
              -- Fallback to `Elab.V2.DotNotation` (transitive parent fields, parent methods & smart param insertion!)
              let ctxNow ← read
              let ps := toPostponeStateLight st
              match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
              | (some dotRes, ps1) =>
                set ps1.metaState.elabState
                solveUnassignedClassMVarsInExpr fuel dotRes.expr
                return (← instantiateMVars 16 dotRes.expr)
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
          let (applied, instGoals, afterTy) ← insertImplicitArgs 16 mConst mTy []
          let directOk? ← observing? do
            let afterW ← whnfForall fuel afterTy
            match stripMData afterW with
            | .forallE _ dom _ _ _ =>
              let ok ← isDefEq fuel baseTyWhnf dom
              unless ok do
                let okRaw ← isDefEq fuel baseTy dom
                unless okRaw do throwElabError (str% "dot method dom mismatch") (some fieldStx)
              solveInstGoals fuel instGoals.reverse
              return Expr.mkApp applied baseExpr
            | _ =>
              -- Functional-structure dot-notation (`a.toList` where `FreeMonoid.toList : FreeMonoid α ≃ List α`)!
              match ← tryStructToFunProj fuel 4 applied afterW with
              | some (fnProj, .forallE _ dom _ _ _) =>
                let ok ← isDefEq fuel baseTyWhnf dom
                unless ok do
                  let okRaw ← isDefEq fuel baseTy dom
                  unless okRaw do throwElabError (str% "dot method dom mismatch") (some fieldStx)
                solveInstGoals fuel instGoals.reverse
                return Expr.mkApp fnProj baseExpr
              | _ => throwElabError (str% "dot method not fn") (some fieldStx)
          match directOk? with
          | some hit => return hit
          | none =>
            let ctxNow ← read
            let ps := toPostponeStateLight st
            match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
            | (some dotRes, ps1) =>
              set ps1.metaState.elabState
              solveUnassignedClassMVarsInExpr fuel dotRes.expr
              return (← instantiateMVars 16 dotRes.expr)
            | (none, _) =>
              solveInstGoals fuel instGoals.reverse
              return Expr.mkApp applied baseExpr
        else
          -- Fallback to `Elab.V2.DotNotation` generalized method / parent projection
          let ctxNow ← read
          let ps := toPostponeStateLight st
          match Ix.Frontend.Elab.V2.elabDotNotationV2 ctxNow ps baseExpr fieldId [] none false with
          | (some dotRes, ps1) =>
            set ps1.metaState.elabState
            solveUnassignedClassMVarsInExpr fuel dotRes.expr
            return (← instantiateMVars 16 dotRes.expr)
          | (none, _) =>
            throwElabError (str% "unknown field on type") (some fieldStx)
    | .forallE .. =>
      -- Lean 4 function dot-notation: `f.Injective` → `Function.Injective f`, `f.Surjective`, etc.!
      let fnMethod := Name.append (Name.simple (str% "Function")) fieldId
      if st.env.contains fnMethod then
        let (mConst, mTy) ← mkConstWithFreshMVarLevels fnMethod
        let (applied, instGoals, afterTy) ← insertImplicitArgs 16 mConst mTy []
        match stripMData (← whnfForall fuel afterTy) with
        | .forallE _ dom _ _ _ =>
          let _ ← isDefEq fuel baseTyWhnf dom
        | _ => pure ()
        solveInstGoals fuel instGoals.reverse
        return Expr.mkApp applied baseExpr
      else
        throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
    | .mvar _ _ =>
      -- Unconstrained carrier MVar with unambiguous `Fin.succ` / `Nat.succ` / `Nat.pred` / `Nat.factorial`
      -- (checks `expectedType?` for `Fin _` first so `∏ i : Fin n, f i.succ` picks `Fin.succ`!)
      let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
      if fieldId == Name.simple (str% "succ") then
        let expIsFin : Bool := match expectedType? with
          | some expTy =>
            match getAppFn (stripMData (instantiateMVarsPure st.mctx 16 expTy)) with
            | .const c _ _ => c == Name.simple (str% "Fin")
            | _ => false
          | none => false
        if expIsFin && st.env.contains (Name.mkStr2 (str% "Fin") (str% "succ")) then
          let (fsC, fsTy) ← mkConstWithFreshMVarLevels (Name.mkStr2 (str% "Fin") (str% "succ"))
          let (fsApp, fsInsts, fsAfter) ← insertImplicitArgs 16 fsC fsTy []
          match stripMData (← whnfForall fuel fsAfter) with
          | .forallE _ fDom _ _ _ =>
            let ok ← isDefEq fuel baseTyWhnf fDom
            if ok then
              solveInstGoals fuel fsInsts.reverse
              return Expr.mkApp fsApp baseExpr
            else
              throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
          | _ =>
            throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
        else if st.env.contains (Name.mkStr2 (str% "Nat") (str% "succ")) then
          let ok ← isDefEq fuel baseTyWhnf natConst
          if ok then
            return Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) baseExpr
          else
            throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
        else
          throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
      else if fieldId == Name.simple (str% "pred") && st.env.contains (Name.mkStr2 (str% "Nat") (str% "pred")) then
        let ok ← isDefEq fuel baseTyWhnf natConst
        if ok then
          return Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "pred")) #[]) baseExpr
        else
          throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
      else if fieldId == Name.simple (str% "factorial") && st.env.contains (Name.mkStr2 (str% "Nat") (str% "factorial")) then
        let ok ← isDefEq fuel baseTyWhnf natConst
        if ok then
          return Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "factorial")) #[]) baseExpr
        else
          throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
      else if (fieldId == Name.simple (str% "castSucc") || fieldId == Name.simple (str% "rev") ||
               fieldId == Name.simple (str% "val")) &&
              st.env.contains (Name.append (Name.simple (str% "Fin")) fieldId) then
        let finMethod := Name.append (Name.simple (str% "Fin")) fieldId
        let (fmC, fmTy) ← mkConstWithFreshMVarLevels finMethod
        let (fmApp, fmInsts, fmAfter) ← insertImplicitArgs 16 fmC fmTy []
        match stripMData (← whnfForall fuel fmAfter) with
        | .forallE _ fDom _ _ _ =>
          let ok ← isDefEq fuel baseTyWhnf fDom
          if ok then
            solveInstGoals fuel fmInsts.reverse
            return Expr.mkApp fmApp baseExpr
          else
            throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
        | _ =>
          throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
      else
        throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)
    | _ =>
      throwElabError (str% "cannot project field from expression of unknown structure type") (some fieldStx)

/-- First-order helper: apply a chain of field projections `fStrs` onto `curExpr` (zero closure param). -/
def applyFieldProjChain (fuel : Nat) : List String → Ix.Expr → Option Ix.Expr → IxElabM Ix.Expr
  | [], cur, _ => pure cur
  | [fStr], cur, exp? =>
    elabProjOnExpr fuel cur (Syntax.mkSimpleIdent (Name.simple fStr)) exp?
  | fStr :: rest, cur, exp? => do
    let cur' ← elabProjOnExpr fuel cur (Syntax.mkSimpleIdent (Name.simple fStr)) none
    applyFieldProjChain fuel rest cur' exp?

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
    else if s == (str% "𝟭") then
      tryNames [Name.fromComponents [str% "CategoryTheory", str% "Functor", str% "id"]]
    else if s == (str% "𝟙") then
      tryNames [Name.fromComponents [str% "CategoryTheory", str% "CategoryStruct", str% "id"]]
    else if s == (str% "Γ") then
      tryNames [Name.fromComponents [str% "AlgebraicGeometry", str% "Scheme", str% "Γ"]]
    else if s == (str% "ω") then
      tryNames [Name.mkStr2 (str% "Ordinal") (str% "omega0")]
    else if s == (str% "ℵ₀") then
      tryNames [Name.mkStr2 (str% "Cardinal") (str% "aleph0")]
    else none
  | _ => none

/-- Resolve an identifier across pairwise nested `open` namespaces (`open CategoryTheory Limits`
    → `CategoryTheory.Limits.<id>`) and `currNamespace ++ openNs ++ id` when single-level lookup misses. -/
def resolveRelativeOpen? (scope : ScopeSnapshot) (env : IxElabEnv) (rawId : Ix.Name) : Option Ix.Name :=
  let simpleOpens : List Ix.Name := scope.openDecls.filterMap fun od =>
    match od with
    | .simple ns only =>
      if !only.isEmpty && !only.contains rawId then none
      else if Name.isAnonymous ns then none
      else some ns
    | .explicit _ _ => none
  let baseNss : List Ix.Name :=
    (namespacePrefixes scope.currNamespace).filter (fun n => !Name.isAnonymous n) ++ simpleOpens
  let rec tryPairs : List Ix.Name → Option Ix.Name
    | [] => none
    | ns1 :: rest1 =>
      let hit? := simpleOpens.findSome? fun ns2 =>
        if ns1 == ns2 then none
        else
          let cand := Name.append (Name.append ns1 ns2) rawId
          if env.contains cand then some cand else none
      match hit? with
      | some h => some h
      | none => tryPairs rest1
  tryPairs (baseNss.take 16)

/-- Instantiate a constant `nm` with explicit `.{u₁, ...}` levels, padding any omitted
    trailing universe level arguments with fresh level metavariables (matching Lean 4's
    partial universe instantiation such as `lift.{v}` or `ModuleCat.{v}`). -/
def mkConstWithExplicitLevels (fuel : Nat) (nm : Ix.Name) (lvls : Array Ix.Level) :
    IxElabM (Ix.Expr × Ix.Expr) := do
  let st ← get
  let paddedLvls ← match st.env.find? nm with
    | some ci =>
      let expected := (Expr.ConstantInfo.getCnstPure ci).levelParams.size
      if lvls.size < expected then
        let rec pad : Nat → Array Ix.Level → IxElabM (Array Ix.Level)
          | 0, acc => pure acc
          | k + 1, acc => do
            let u ← mkFreshLevelMVar
            pad k (acc.push u)
        pad (expected - lvls.size) lvls
      else pure lvls
    | none => pure lvls
  let cExpr := Expr.mkConst nm paddedLvls
  let cTy ← inferType fuel cExpr
  return (cExpr, cTy)

/-- Resolve and elaborate an identifier (with optional explicit `.{u, v}` levels),
    returning both `(expr, type)` so callers never need to re-run `inferType`. -/
def elabIdentWithLevelsAndType (fuel : Nat) (idStx : Stx)
    (explicitLvls? : Option (Array Ix.Level))
    (expectedType? : Option Ix.Expr := none) : IxElabM (Ix.Expr × Ix.Expr) := withRef idStx do
  let rawId0 := Syntax.getId idStx
  let rawId := match Name.components rawId0 with
    | "_root_" :: rest@(_ :: _) => Name.fromComponents rest
    | _ => rawId0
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
        let curExpr ← applyFieldProjChain fuel fieldStrs (Expr.mkFVar rootDecl.fvarId) expectedType?
        let curTy ← inferType fuel curExpr
        return (curExpr, curTy)
      | none =>
        -- Check Unicode root alias (e.g. `ℕ.succ` → `Nat.succ`, `ℝ.pi` → `Real.pi`)
        let rawIdCand := match mathlibUnicodeIdentAlias? st.env rootName with
          | some aliasRoot =>
            let cand := fieldStrs.foldl Name.mkStr aliasRoot
            if st.env.contains cand then cand else rawId
          | none => rawId
        -- Fall through to global constant resolution
        let resolved := resolveIdentInScope ctx.scope ctx.modIdx (fun n => st.env.contains n) rawIdCand
        let mappedResolved :=
          if st.env.contains resolved then resolved
          else match resolveRelativeOpen? ctx.scope st.env rawIdCand with
            | some hit => hit
            | none =>
              match ctx.modIdx.importMap.lookupName? resolved <|> st.env.importMap.lookupName? resolved with
              | some addr =>
                (st.env.constOrder.find? fun nm =>
                  Name.computeHash nm == addr || st.env.importMap.lookupName? nm == some addr).getD resolved
              | none => resolved
        if st.env.contains mappedResolved then
          match explicitLvls? with
          | some lvls => mkConstWithExplicitLevels fuel mappedResolved lvls
          | none => mkConstWithFreshMVarLevels mappedResolved
        else
          throwElabError (str% "unknown identifier") (some idStx)
    | none =>
      -- 3. Global constant resolution in `scope`
      let resolved := resolveIdentInScope ctx.scope ctx.modIdx (fun n => st.env.contains n) rawId
      let mappedResolved :=
        if st.env.contains resolved then resolved
        else match resolveRelativeOpen? ctx.scope st.env rawId with
          | some hit => hit
          | none =>
            match ctx.modIdx.importMap.lookupName? resolved <|> st.env.importMap.lookupName? resolved with
            | some addr =>
              (st.env.constOrder.find? fun nm =>
                Name.computeHash nm == addr || st.env.importMap.lookupName? nm == some addr).getD resolved
            | none => (mathlibUnicodeIdentAlias? st.env rawId).getD resolved
      if st.env.contains mappedResolved then
        match explicitLvls? with
        | some lvls => mkConstWithExplicitLevels fuel mappedResolved lvls
        | none => mkConstWithFreshMVarLevels mappedResolved
      else if rawId == Name.simple (str% "true") && st.env.contains (Name.mkStr2 (str% "Bool") (str% "true")) then
        return (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[],
                Expr.mkConst (Name.simple (str% "Bool")) #[])
      else if rawId == Name.simple (str% "false") && st.env.contains (Name.mkStr2 (str% "Bool") (str% "false")) then
        return (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[],
                Expr.mkConst (Name.simple (str% "Bool")) #[])
      else
        -- Lean 4 `Init.Prelude` root `export` aliases (`some`, `none`, `inl`, `inr`, `succ`, `zero`)
        let preludeExport? : Option Ix.Name :=
          -- Inside a dotted declaration `def Nat.iterate`, namespace `Nat` is implicitly in scope!
          let currNsCand? : Option Ix.Name := match ctx.currDecl? with
            | some currNm =>
              let nsComps := (Name.components currNm).dropLast
              if nsComps.isEmpty then none
              else
                let cand := Name.append (Name.fromComponents nsComps) rawId
                if st.env.contains cand then some cand else none
            | none => none
          currNsCand?.orElse fun _ =>
            if rawId == Name.simple (str% "some") then some (Name.mkStr2 (str% "Option") (str% "some"))
            else if rawId == Name.simple (str% "none") then some (Name.mkStr2 (str% "Option") (str% "none"))
            else if rawId == Name.simple (str% "inl") then some (Name.mkStr2 (str% "Sum") (str% "inl"))
            else if rawId == Name.simple (str% "inr") then some (Name.mkStr2 (str% "Sum") (str% "inr"))
            else if rawId == Name.simple (str% "succ") then some (Name.mkStr2 (str% "Nat") (str% "succ"))
            else if rawId == Name.simple (str% "zero") then some (Name.mkStr2 (str% "Nat") (str% "zero"))
            else none
        match preludeExport? with
        | some target =>
          if st.env.contains target then
            match explicitLvls? with
            | some lvls => mkConstWithExplicitLevels fuel target lvls
            | none => mkConstWithFreshMVarLevels target
          else
            throwElabError (str% "unknown identifier") (some idStx)
        | none =>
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
        -- 2. Try fast canonical coercions (`Subtype.val`, `Fin.val`, `Int.ofNat`, `Nat.cast`)
        --    and direct `Coe.coe` / `CoeOut.coe` / `CoeTC.coe` / `CoeT.coe`!
        let tryDirectCoeFn (fnNm : Ix.Name) : IxElabM (Option Ix.Expr) := do
          if !st.env.contains fnNm then return none
          observing? do
            let (cConst, cTy) ← mkConstWithFreshMVarLevels fnNm
            let (cApp, cInsts, cAfterTy) ← insertImplicitArgs 16 cConst cTy []
            match stripMData (← whnf fuel cAfterTy) with
            | .forallE _ dom b _ _ =>
              -- Unfold reducible `.abbrev` source carrier (e.g. `Ideal R` → `Submodule R R`) so
              -- `SetLike.coe` / `CoeSort.coe` synthesizes instances indexed under the underlying struct!
              let srcTy := match getAppFn (stripMData actNorm) with
                | .const actC _ _ =>
                  if (unfoldAbbrevHeadName? st.env 4 actC).isSome then actWhnf else actNorm
                | _ => actNorm
              let dOk ← isDefEq fuel srcTy dom
              unless dOk do throwElabError (str% "coe dom") (some stx)
              let coerced := Expr.mkApp cApp expr'
              let retTy := instantiate1 b expr'
              let rOk ← isDefEq fuel retTy expTy
              unless rOk do throwElabError (str% "coe ret") (some stx)
              let allSolved ← solveAllInstGoals fuel cInsts.reverse
              unless allSolved do throwElabError (str% "coe inst") (some stx)
              return coerced
            | _ => throwElabError (str% "coe not fn") (some stx)
        let fastCoe? : Option Ix.Expr ← do
          let (actH, _) := getAppFnArgs actWhnf
          let (expH, _) := getAppFnArgs expWhnf
          -- 2.0. Expected `Sort _` (`CoeSort.coe` for `Submodule`, `Ideal`, `Set`, `Finset`, `Subgroup`, ...)
          let sortHit? ← match stripMData expWhnf with
            | .sort _ _ => tryDirectCoeFn (Name.mkStr2 (str% "CoeSort") (str% "coe"))
            | _ => pure none
          match sortHit? with
          | some r => pure (some r)
          | none =>
          let optHit? ← match expH with
            | .const expC _ _ =>
              if expC == Name.simple (str% "Option") then
                tryDirectCoeFn (Name.mkStr2 (str% "Option") (str% "some"))
              else if expC == Name.simple (str% "Set") then
                tryDirectCoeFn (Name.mkStr2 (str% "SetLike") (str% "coe"))
              else if expC == Name.simple (str% "WithTop") then
                match ← tryDirectCoeFn (Name.mkStr2 (str% "WithTop") (str% "coe")) with
                | some hit => pure (some hit)
                | none => tryDirectCoeFn (Name.mkStr2 (str% "Option") (str% "some"))
              else if expC == Name.simple (str% "WithBot") then
                match ← tryDirectCoeFn (Name.mkStr2 (str% "WithBot") (str% "coe")) with
                | some hit => pure (some hit)
                | none => tryDirectCoeFn (Name.mkStr2 (str% "Option") (str% "some"))
              else if expC == Name.simple (str% "RingHom") then
                tryDirectCoeFn (Name.mkStr2 (str% "RingHomClass") (str% "toRingHom"))
              else pure none
            | _ => pure none
          match optHit? with
          | some r => pure (some r)
          | none =>
            match actH, expH with
            | .const actC _ _, _ =>
              if actC == Name.simple (str% "Subtype") then
                tryDirectCoeFn (Name.mkStr2 (str% "Subtype") (str% "val"))
              else if actC == Name.simple (str% "Fin") then
                tryDirectCoeFn (Name.mkStr2 (str% "Fin") (str% "val"))
              else if actC == Name.simple (str% "Nat") then
                match expH with
                | .const expC _ _ =>
                  if expC == Name.simple (str% "Int") then
                    tryDirectCoeFn (Name.mkStr2 (str% "Int") (str% "ofNat"))
                  else if expC != Name.simple (str% "Nat") then
                    match ← tryDirectCoeFn (Name.mkStr2 (str% "Nat") (str% "cast")) with
                    | some hit => pure (some hit)
                    | none => tryDirectCoeFn (Name.mkStr2 (str% "NatCast") (str% "natCast"))
                  else pure none
                | _ =>
                  match ← tryDirectCoeFn (Name.mkStr2 (str% "Nat") (str% "cast")) with
                  | some hit => pure (some hit)
                  | none => tryDirectCoeFn (Name.mkStr2 (str% "NatCast") (str% "natCast"))
              else if actC == Name.simple (str% "Int") then
                let notInt : Bool := match expH with
                  | .const expC _ _ => expC != Name.simple (str% "Int")
                  | _ => true
                if notInt then
                  match ← tryDirectCoeFn (Name.mkStr2 (str% "Int") (str% "cast")) with
                  | some hit => pure (some hit)
                  | none => tryDirectCoeFn (Name.mkStr2 (str% "IntCast") (str% "intCast"))
                else pure none
              else pure none
            | _, _ => pure none
        -- 2a. Coerce functional structures (`Equiv`, `Embedding`, `RingHom`, `LinearMap`, `AffineEquiv`,
        --     `LieEquiv`, `OpenPartialHomeomorph`, `OrderIso`) to function arrows when `expWhnf` is `.forallE`
        --     (unlocks `@toList α ∘ ofList`, `f '' I`, `f ⁻¹' I`, `I ∘ f`, `Function.Injective f`!)
        let funArrowCoe? : Option Ix.Expr ← match fastCoe? with
          | some r => pure (some r)
          | none =>
            let expIsArrow : Bool := match stripMData expWhnf with | .forallE .. => true | _ => false
            let actIsArrow : Bool := match stripMData actWhnf with | .forallE .. => true | _ => false
            if expIsArrow && !actIsArrow then
              let tryFnCoe (fnNm : Ix.Name) : IxElabM (Option Ix.Expr) := do
                if !st.env.contains fnNm then return none
                observing? do
                  let (flC, flTy) ← mkConstWithFreshMVarLevels fnNm
                  let (flApp, flInsts, flAfter) ← insertImplicitArgs 16 flC flTy []
                  match stripMData (← whnfForall fuel flAfter) with
                  | .forallE _ fDom fBody _ _ =>
                    let dOk ← isDefEq fuel actWhnf fDom
                    unless dOk do throwElabError (str% "fn coe dom") (some stx)
                    let cFn := Expr.mkApp flApp expr'
                    let cTy := instantiate1 fBody expr'
                    let rOk ← isDefEq fuel cTy expTy
                    unless rOk do throwElabError (str% "fn coe ret") (some stx)
                    let allOk ← solveAllInstGoals fuel flInsts.reverse
                    unless allOk do throwElabError (str% "fn coe inst") (some stx)
                    return cFn
                  | _ => throwElabError (str% "fn coe not fn") (some stx)
              match ← tryFnCoe (Name.mkStr2 (str% "DFunLike") (str% "coe")) with
              | some hit => pure (some hit)
              | none =>
                match ← tryFnCoe (Name.mkStr2 (str% "FunLike") (str% "coe")) with
                | some hit => pure (some hit)
                | none =>
                  match ← tryFnCoe (Name.mkStr2 (str% "CoeFun") (str% "coe")) with
                  | some hit => pure (some hit)
                  | none =>
                    observing? do
                      match ← tryStructToFunProj fuel 4 expr' actWhnf with
                      | some (projE, projTy) =>
                        let rOk ← isDefEq fuel projTy expTy
                        unless rOk do throwElabError (str% "toFun coe ret") (some stx)
                        return projE
                      | none => throwElabError (str% "no toFun") (some stx)
            else pure none
        -- 2b. Lean 4 `Bool → Prop` (`b ↦ Eq b Bool.true`) canonical coercion FIRST (before opaque
        --     `Coe.coe boolToProp`, so `decide (p ∧ q)` for `p q : Bool` sees `p = true ∧ q = true`
        --     and synthesizes `instDecidableAnd (Bool.decEq p true) (Bool.decEq q true)` cleanly!).
        let boolConst := Expr.mkConst (Name.simple (str% "Bool")) #[]
        if actWhnf == boolConst && expWhnf == Expr.mkProp &&
           st.env.contains (Name.simple (str% "Eq")) &&
           st.env.contains (Name.mkStr2 (str% "Bool") (str% "true")) then
          solveInstGoals fuel instGoals.reverse
          let eqTrue := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[Level.mkSucc Level.mkZero])
            #[boolConst, expr', Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[]]
          return (← instantiateMVars 16 eqTrue)
        -- Never search `Coe`/`CoeT`/`V2.coerceTermV2` between propositional proof types
        -- (`Eq`, `Ne`, `And`, `Or`, `Iff`, `Not`, `True`, `False`): Lean 4 has no proof-to-proof
        -- coercions, and searching `CoeT` on failed `rfl`/`Eq.refl` goals containing unassigned
        -- `Decidable` MVars wastes huge time or loops in `TabledSynth`!
        let isPropProofHead (e : Ix.Expr) : Bool :=
          match getAppFn (stripMData e) with
          | .const c _ _ =>
            c == Name.simple (str% "Eq") || c == Name.simple (str% "Ne") ||
            c == Name.simple (str% "And") || c == Name.simple (str% "Or") ||
            c == Name.simple (str% "Iff") || c == Name.simple (str% "Not") ||
            c == Name.simple (str% "True") || c == Name.simple (str% "False")
          | _ => false
        let skipPropCoe : Bool := isPropProofHead actWhnf || isPropProofHead expWhnf
        let headIsMVar (e : Ix.Expr) : Bool := match getAppFn (stripMData e) with | .mvar _ _ => true | _ => false
        let coeCoerced? : Option Ix.Expr ← match funArrowCoe? with
          | some r => pure (some r)
          | none =>
            if skipPropCoe || headIsMVar actWhnf || headIsMVar expWhnf then pure none
            else
              let rec tryCoeList : List (Ix.Name × Ix.Name) → IxElabM (Option Ix.Expr)
                | [] => pure none
                | (clsNm, fnNm) :: rest => do
                  if st.env.contains clsNm && st.env.contains fnNm then
                    if let some r ← tryDirectCoeFn fnNm then return some r
                  tryCoeList rest
              tryCoeList [
                (Name.simple (str% "Coe"), Name.mkStr2 (str% "Coe") (str% "coe")),
                (Name.simple (str% "CoeOut"), Name.mkStr2 (str% "CoeOut") (str% "coe")),
                (Name.simple (str% "CoeTC"), Name.mkStr2 (str% "CoeTC") (str% "coe")),
                (Name.simple (str% "CoeT"), Name.mkStr2 (str% "CoeT") (str% "coe"))
              ]
        match coeCoerced? with
        | some coerced =>
          solveInstGoals fuel instGoals.reverse
          return (← instantiateMVars 16 coerced)
        | none =>
          -- 3. Full Lean 4.37 coercion hierarchy (`CoeT`/`CoeHTCT`/`CoeTC`/`CoeOut`/`CoeHead`/`CoeTail`/`CoeFun`/`CoeSort` + BFS chains!)
          --    Skip BFS coercion search when either type is a Prop proof head, an unassigned MVar, or source is an arrow.
          let ctxNow ← read
          let stNow ← get
          let hasAnyCoeInst := coeClassSeeds.any fun c => !(stNow.env.instancesByClass.get? c |>.getD []).isEmpty
          let actIsArrow := match stripMData actWhnf with | .forallE .. => true | _ => false
          if !hasAnyCoeInst || skipPropCoe || headIsMVar actWhnf || headIsMVar expWhnf || actIsArrow then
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
        let (mv, st2) := mkFreshUntypedBinderMVarPure ctx st1 (Expr.mkSort u) item.name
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

/-- Extract constructor pattern `(ctorName?, boundVarNames)` from a pattern `Syntax` (first-order),
    optionally resolving short constructor names (`succ k` → `Nat.succ k`, `cons h t` → `List.cons h t`)
    under the known discriminant inductive type `indName?`. -/
def decodeConstructorPattern (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (pat : Stx) (indName? : Option Ix.Name := none) : Option (Ix.Name × Array Ix.Name) :=
  let (headStx, argStxs) := flattenAppSyntax 256 pat []
  if Syntax.isOfKind headStx SyntaxKind.numLit then
    let nStr := Syntax.getAtomVal (Syntax.getArg headStx 0)
    match parseNatLiteral nStr with
    | some n =>
      if Nat.beq n 0 then some (Name.mkStr2 (str% "Nat") (str% "zero"), #[]) else none
    | none => none
  else if Syntax.isOfKind pat SyntaxKind.binOpTerm &&
          Syntax.getAtomVal (Syntax.getArg pat 1) == (str% "+") then
    let lhsPat := Syntax.getArg pat 0
    let rhsPat := Syntax.getArg pat 2
    let isOne : Bool :=
      Syntax.isOfKind rhsPat SyntaxKind.numLit &&
      parseNatLiteral (Syntax.getAtomVal (Syntax.getArg rhsPat 0)) == some 1
    let natSucc := Name.mkStr2 (str% "Nat") (str% "succ")
    if isOne && (env.isCtor natSucc || modIdx.isModuleCtor natSucc) then
      let vId :=
        if Syntax.isOfKind lhsPat SyntaxKind.holeTerm || Syntax.getAtomVal lhsPat == (str% "_") then Name.mkAnon
        else Syntax.getId lhsPat
      some (natSucc, #[vId])
    else none
  else
    match headStx with
    | .ident _ _ idF =>
      let id := FName.toIxName idF
      let resolved := resolveIdentInScopeMap scope modIdx env.consts id
      if env.isCtor resolved || modIdx.isModuleCtor resolved then
        some (resolved, decodePatternVarsLoop argStxs.toList [])
      else
        match indName? with
        | some indNm =>
          let qual := Name.append indNm id
          if env.isCtor qual || modIdx.isModuleCtor qual then
            some (qual, decodePatternVarsLoop argStxs.toList [])
          else none
        | none => none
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
    let letExpr :=
      if binderContract == default && letKind == .value then
        Expr.mkLetE letName letTy letVal absBody nonDep
      else
        Expr.mkLetContract letName letTy letVal absBody nonDep binderContract letKind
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
    let letExpr :=
      if binderContract == default then
        Expr.mkLetE letName letTyInst letVal absBody nonDep
      else
        Expr.mkLetContract letName letTyInst letVal absBody nonDep binderContract .value
    ensureHasType fuel stx letExpr expectedType?

/-- True if `s` is a polymorphic numeral literal (`0`, `1`, `2`, ...) or unary negated numeral (`-1`). -/
def isNumeralLikeStx (s : Stx) : Bool :=
  if Syntax.isOfKind s SyntaxKind.numLit then true
  else if Syntax.isOfKind s SyntaxKind.unaryOpTerm &&
          Syntax.getAtomVal (Syntax.getArg s 0) == (str% "-") then
    Syntax.isOfKind (Syntax.getArg s 1) SyntaxKind.numLit
  else false

/-- Apply binary operator constant `opName` to already-elaborated `(lhs, rhs)`, solving
    implicit/instance arguments and checking `expectedType?`. -/
def applyElabBinOp (fuel : Nat) (stx : Stx) (opName : Ix.Name)
    (lhs rhs : Ix.Expr) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let (fnC, fnTy) ← mkConstWithFreshMVarLevels opName
  let (fn1, g1, ty1) ← insertImplicitArgs 16 fnC fnTy []
  let ty1W ← whnfForall fuel ty1
  match stripMData ty1W with
  | .forallE _ dom1 body1 _ _ =>
    let lhsTy ← inferType fuel lhs
    let ok1 ← isDefEq fuel lhsTy dom1
    unless ok1 do throwElabError (str% "binary op lhs mismatch") (some stx)
    let fn2 := Expr.mkApp fn1 lhs
    let ty2 := instantiate1 body1 lhs
    let (fn3, g2, ty3) ← insertImplicitArgs 16 fn2 ty2 g1
    let ty3W ← whnfForall fuel ty3
    match stripMData ty3W with
    | .forallE _ dom2 body2 _ _ =>
      let rhsTy ← inferType fuel rhs
      let ok2 ← isDefEq fuel rhsTy dom2
      unless ok2 do throwElabError (str% "binary op rhs mismatch") (some stx)
      let fn4 := Expr.mkApp fn3 rhs
      let resTy := instantiate1 body2 rhs
      -- Insert trailing implicit/instance binders when `expectedType?` is `none` (critical for
      -- Mathlib hom/order types whose typeclass params follow their carrier args: `RingHom α β [NonAssocSemiring α] [NonAssocSemiring β]`,
      -- `OrderIso α β [LE α] [LE β]`, `ContinuousMap X Y [TopologicalSpace X] [TopologicalSpace Y]`!)
      let (fnFinal, gFinal, resTyFinal) ←
        if expectedType?.isNone then
          if ← hasOnlyTrailingImplicitBinders fuel resTy then
            insertImplicitArgs 16 fn4 resTy g2
          else pure (fn4, g2, resTy)
        else pure (fn4, g2, resTy)
      solveInstGoals fuel gFinal.reverse
      ensureHasKnownType fuel stx fnFinal resTyFinal expectedType?
    | _ => throwElabError (str% "binary op expected second argument") (some stx)
  | _ => throwElabError (str% "binary op expected first argument") (some stx)

/-- Helper: elaborate binary infix operators (including `<|` / `|>` pipeline desugaring via
    `Elab.V2.DotNotation.desugarPipelineStx`, homogeneous `binop%`/`binrel%` numeral
    expectation propagation, and Mathlib Unicode operator lookup!). -/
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
  -- Mathlib `ℝ≥0` (`NNReal`) tokenized as `binOpTerm(ℝ, ≥, 0)` when `Parser` splits at `≥`!
  if sym == (str% "≥") &&
     Syntax.getId lhsStx == Name.simple (str% "ℝ") &&
     Syntax.isOfKind rhsStx SyntaxKind.numLit &&
     parseNatLiteral (Syntax.getAtomVal (Syntax.getArg rhsStx 0)) == some 0 then
    let stNN ← get
    if stNN.env.contains (Name.simple (str% "NNReal")) then
      return ← ensureHasType fuel stx (Expr.mkConst (Name.simple (str% "NNReal")) #[]) expectedType?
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
  -- Swapped / negated set & divisibility operators when emitted as `binOpTerm`
  -- (e.g. `∀ x ∈ s, P x` / `∃ x ∈ s, P x`!). Call `applyElabBinOp` directly to avoid double-swap!
  if sym == (str% "∈") then
    let memNm := Name.mkStr2 (str% "Membership") (str% "mem")
    let sE ← elabRec rhsStx none
    let xE ← elabRec lhsStx none
    return ← applyElabBinOp fuel stx memNm sE xE expectedType?
  if sym == (str% "∉") then
    let memNm := Name.mkStr2 (str% "Membership") (str% "mem")
    let sE ← elabRec rhsStx none
    let xE ← elabRec lhsStx none
    let memE ← applyElabBinOp fuel stx memNm sE xE (some Expr.mkProp)
    let notE := Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) memE
    return ← ensureHasKnownType fuel stx notE Expr.mkProp expectedType?
  if sym == (str% "∤") then
    let dvdNm := Name.mkStr2 (str% "Dvd") (str% "dvd")
    let aE ← elabRec lhsStx none
    let bE ← elabRec rhsStx none
    let dvdE ← applyElabBinOp fuel stx dvdNm aE bE (some Expr.mkProp)
    let notE := Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) dvdE
    return ← ensureHasKnownType fuel stx notE Expr.mkProp expectedType?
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
      let (lhs, rhs, eqTy) ←
        if isNumeralLikeStx lhsStx && !isNumeralLikeStx rhsStx then do
          let rhs ← elabRec rhsStx none
          let rhsTy ← instantiateMVars 16 (← inferType fuel rhs)
          let lhs ← elabRec lhsStx (some rhsTy)
          pure (lhs, rhs, rhsTy)
        else do
          let lhs ← elabRec lhsStx none
          let lhsTy ← instantiateMVars 16 (← inferType fuel lhs)
          let rhs ← elabRec rhsStx (some lhsTy)
          pure (lhs, rhs, lhsTy)
      let lhsTyFinal ← instantiateMVars 16 eqTy
      let uNorm ←
        if lhsTyFinal == natConst then
          pure (Level.mkSucc zLvl)
        else do
          let u ← ensureSort 32 lhsTyFinal
          pure (normalizeLevel u)
      let relExpr := Expr.mkAppN (Expr.mkConst relName #[uNorm]) #[lhsTyFinal, lhs, rhs]
      ensureHasKnownType fuel stx relExpr Expr.mkProp expectedType?
    else
      -- Homogeneous `binop%` elaboration (`+`, `-`, `*`, `/`, `%`, `⊔`, `⊓`, `∪`, `∩`, `∖`)
      -- Ensures `1 / y`, `a * 1`, `x + 0`, `0 + x`, `a - 1` propagate carrier type `T` to BOTH sides!
      let isHomogValOp : Bool :=
        sym == (str% "+") || sym == (str% "-") || sym == (str% "*") ||
        sym == (str% "/") || sym == (str% "%") || sym == (str% "⊔") ||
        sym == (str% "⊓") || sym == (str% "∪") || sym == (str% "∩") || sym == (str% "∖")
      let isHomogRelOp : Bool :=
        sym == (str% "≤") || sym == (str% "<=") || sym == (str% "≥") || sym == (str% ">=") ||
        sym == (str% "<") || sym == (str% ">") || sym == (str% "∣")
      let lhsNum := isNumeralLikeStx lhsStx
      let rhsNum := isNumeralLikeStx rhsStx
      if isHomogValOp && st.env.contains targetName && (lhsNum || rhsNum) then
        let homogAttempt? ← observing? do
          let expConcrete? : Option Ix.Expr ← match expectedType? with
            | some eT =>
              let eInst ← instantiateMVars 16 eT
              match getAppFn (stripMData eInst) with
              | .mvar _ _ => pure none
              | _ => pure (some eInst)
            | none => pure none
          let (lhsE, rhsE, carrierTy) ←
            if let some cTy := expConcrete? then do
              let l ← elabRec lhsStx (some cTy)
              let r ← elabRec rhsStx (some cTy)
              pure (l, r, cTy)
            else if lhsNum && !rhsNum then do
              let r ← elabRec rhsStx none
              let rTy ← instantiateMVars 16 (← inferType fuel r)
              let l ← elabRec lhsStx (some rTy)
              pure (l, r, rTy)
            else do
              let l ← elabRec lhsStx none
              let lTy ← instantiateMVars 16 (← inferType fuel l)
              let r ← elabRec rhsStx (some lTy)
              pure (l, r, lTy)
          -- For heterogeneous `HAdd`/`HSub`/`HMul`/`HDiv`/`HMod`, pass expected output `carrierTy`
          -- so `instHAdd`/`instHMul`/etc. resolve homogeneously (`α = β = γ = carrierTy`)!
          let resExp? := match expectedType? with
            | some _ => expectedType?
            | none => some carrierTy
          applyElabBinOp fuel stx targetName lhsE rhsE resExp?
        if let some res := homogAttempt? then
          return res
      if isHomogRelOp && st.env.contains targetName && lhsNum && !rhsNum then
        let relAttempt? ← observing? do
          let r ← elabRec rhsStx none
          let rTy ← instantiateMVars 16 (← inferType fuel r)
          let l ← elabRec lhsStx (some rTy)
          applyElabBinOp fuel stx targetName l r expectedType?
        if let some res := relAttempt? then
          return res
      if (sym == (str% "+") && st.env.contains (Name.mkStr2 (str% "HAdd") (str% "hAdd")) &&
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
          -- Avoid re-elaborating `lhsStx` (prevents 2^k exponential blowup on chained non-`Nat` `+`/`≤`/`<`!).
          let isSameCarrierRel : Bool :=
            sym == (str% "≤") || sym == (str% "<=") || sym == (str% "≥") || sym == (str% ">=") ||
            sym == (str% "<") || sym == (str% ">")
          let rhsNeedsExp : Bool :=
            isSameCarrierRel ||
            (isHomogValOp && (Syntax.isOfKind rhsStx SyntaxKind.anonCtor || Syntax.isOfKind rhsStx SyntaxKind.structInst))
          let rhs ← elabRec rhsStx (if rhsNeedsExp then some lhsTy else none)
          let directBin? ← observing? do
            let r ← applyElabBinOp fuel stx targetName lhs rhs expectedType?
            let rI ← instantiateMVars 16 r
            if isHomogValOp && hasExprMVar rI then throwElabError (str% "binop mvars") (some stx)
            return rI
          match directBin? with
          | some hit => return hit
          | none =>
            -- Homogeneous coercion fallback on ALREADY-elaborated `(lhs, rhs)` (O(1), zero re-elab!):
            -- handles `((r + s : ℝ) : ℂ) = r + s` (`expected = ℂ`), `z * r` (`ℂ * ℝ`), `r * z` (`ℝ * ℂ`)!
            if isHomogValOp then
              let expConcrete? : Option Ix.Expr ← match expectedType? with
                | some eT =>
                  let eI ← instantiateMVars 16 eT
                  match getAppFn (stripMData eI) with | .mvar _ _ => pure none | _ => pure (some eI)
                | none => pure none
              let rhsTy ← instantiateMVars 16 (← inferType fuel rhs)
              let tryCoerceBoth (carrierTy : Ix.Expr) : IxElabM (Option Ix.Expr) := observing? do
                let l' ← ensureHasKnownType fuel lhsStx lhs lhsTy (some carrierTy)
                let r' ← ensureHasKnownType fuel rhsStx rhs rhsTy (some carrierTy)
                applyElabBinOp fuel stx targetName l' r' (expectedType?.orElse fun _ => some carrierTy)
              let coeHit? ← match expConcrete? with
                | some cTy => tryCoerceBoth cTy
                | none => pure none
              let coeHit? ← match coeHit? with
                | some r => pure (some r)
                | none => if lhsTy != rhsTy then tryCoerceBoth lhsTy else pure none
              let coeHit? ← match coeHit? with
                | some r => pure (some r)
                | none => if lhsTy != rhsTy then tryCoerceBoth rhsTy else pure none
              if let some r := coeHit? then return r
            applyElabBinOp fuel stx targetName lhs rhs expectedType?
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
          let isArithBinOp : Bool :=
            sym == (str% "+") || sym == (str% "-") || sym == (str% "*") ||
            sym == (str% "/") || sym == (str% "%") || sym == (str% "⊔") || sym == (str% "⊓")
          if isArithBinOp && fnName == targetName then
            let lhs ← elabRec lhsStx none
            let lhsTy ← instantiateMVars 16 (← inferType fuel lhs)
            let rhsNeedsExp := Syntax.isOfKind rhsStx SyntaxKind.anonCtor || Syntax.isOfKind rhsStx SyntaxKind.structInst
            let rhs ← elabRec rhsStx (if rhsNeedsExp then some lhsTy else none)
            let directArith? ← observing? do
              let r ← applyElabBinOp fuel stx fnName lhs rhs expectedType?
              let rI ← instantiateMVars 16 r
              if hasExprMVar rI then throwElabError (str% "arith mvars") (some stx)
              return rI
            match directArith? with
            | some hit => return hit
            | none =>
              let expConcrete? : Option Ix.Expr ← match expectedType? with
                | some eT =>
                  let eI ← instantiateMVars 16 eT
                  match getAppFn (stripMData eI) with | .mvar _ _ => pure none | _ => pure (some eI)
                | none => pure none
              let rhsTy ← instantiateMVars 16 (← inferType fuel rhs)
              let tryCoerceBoth (carrierTy : Ix.Expr) : IxElabM (Option Ix.Expr) := observing? do
                let l' ← ensureHasKnownType fuel lhsStx lhs lhsTy (some carrierTy)
                let r' ← ensureHasKnownType fuel rhsStx rhs rhsTy (some carrierTy)
                applyElabBinOp fuel stx fnName l' r' (expectedType?.orElse fun _ => some carrierTy)
              let coeHit? ← match expConcrete? with
                | some cTy => tryCoerceBoth cTy
                | none => pure none
              let coeHit? ← match coeHit? with
                | some r => pure (some r)
                | none => if lhsTy != rhsTy then tryCoerceBoth lhsTy else pure none
              let coeHit? ← match coeHit? with
                | some r => pure (some r)
                | none => if lhsTy != rhsTy then tryCoerceBoth rhsTy else pure none
              if let some r := coeHit? then return r
              applyElabBinOp fuel stx fnName lhs rhs expectedType?
          else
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

/-- Helper: elaborate structure instance `{ [base₁, base₂ with] field₁ := val₁, ... }`. -/
def elabTermStructInst (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let withNode    := args.getD 1 .missing
  let assignsNode := args.getD 2 .missing
  let baseExprs : List (Ix.Expr × Ix.Expr) ←
    if Syntax.isNone withNode || Syntax.isMissing withNode then
      pure []
    else
      let rawBases : List Stx :=
        if Syntax.isOfKind withNode SyntaxKind.nullKind then
          (Syntax.getArgs withNode).toList
        else
          [withNode]
      -- Elaborate `{ b₁, b₂ with ... }` WITHOUT forcing `expectedType?` on each base, so
      -- substructural & multi-base parent coercions (`{ PUnit.normedAddCommGroup, PUnit.commRing with }`) succeed!
      let rec elabBases : List Stx → List (Ix.Expr × Ix.Expr) → IxElabM (List (Ix.Expr × Ix.Expr))
        | [], revAcc => pure revAcc.reverse
        | bStx :: restB, revAcc => do
          let b ← elabRec bStx none
          let bTy ← whnf fuel (← instantiateMVars 16 (← inferType fuel b))
          elabBases restB ((b, bTy) :: revAcc)
      elabBases rawBases []
  let baseExpr? : Option (Ix.Expr × Ix.Expr) := baseExprs.head?
  let expTy ← match expectedType?, baseExpr? with
    | some t, _ => whnf fuel (← instantiateMVars 16 t)
    | none, some (_, bTy) => pure bTy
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
      -- Optional Lean 4 parent-spread assignment (`__ := parentExpr`)
      let spreadExpr? : Option (Ix.Expr × Ix.Expr) ← match assignedMap.get? (Name.simple (str% "__")) with
        | some spStx =>
          observing? do
            let spE ← elabRec spStx none
            let spT ← inferType fuel spE
            pure (spE, ← whnf fuel (← instantiateMVars 16 spT))
        | none => pure none
      let (ctorConst, ctorTy) ← mkConstWithFreshMVarLevels sInfo.ctorName
      -- Peel EXACTLY `sInfo.numParams` parameter binders (NEVER swallowing `[instImplicit]` fields!)
      let rec applyExactParams : Nat → List Ix.Expr → Ix.Expr → Ix.Expr → List Ix.Expr →
          IxElabM (Ix.Expr × List Ix.Expr × Ix.Expr)
        | 0, _, curFn, curTy, instGs => pure (curFn, instGs, curTy)
        | rem + 1, pArgs, curFn, curTy, instGs => do
          let curW ← whnfForall fuel curTy
          match stripMData curW with
          | .forallE nm dom body bi _ =>
            match pArgs with
            | pa :: restPa =>
              let _ ← isDefEq fuel (← inferType fuel pa) dom
              applyExactParams rem restPa (Expr.mkApp curFn pa) (instantiate1 body pa) instGs
            | [] =>
              let mv ← mkFreshExprMVar (unwrapParamMarker dom) nm
              let instGs' := if bi == .instImplicit then mv :: instGs else instGs
              applyExactParams rem [] (Expr.mkApp curFn mv) (instantiate1 body mv) instGs'
          | _ => pure (curFn, instGs, curTy)
      let (ctorApplied, instGoals, afterParamsTy) ←
        applyExactParams sInfo.numParams (expArgs.toList.take sInfo.numParams) ctorConst ctorTy []
      let tryAutoOrOptParam (rawDom : Ix.Expr) : IxElabM (Option Ix.Expr) := do
        let rawInst ← instantiateMVars 16 rawDom
        let (hd, hdArgs) := getAppFnArgs (stripMData rawInst)
        match hd with
        | .const nm _ _ =>
          if nm == Name.simple (str% "optParam") && hdArgs.size >= 2 then
            pure (some (hdArgs.getD 1 rawInst))
          else if nm == Name.simple (str% "autoParam") && hdArgs.size >= 2 then
            let innerTy := hdArgs.getD 0 rawInst
            -- Try closing `autoParam` obligation (e.g. `Equiv.left_inv` / `right_inv` := `by intro; rfl`)
            let tryAutoProof (pStx : Stx) : IxElabM (Option Ix.Expr) :=
              observing? (elabRec pStx (some innerTy))
            let rflId := Syntax.mkSimpleIdent (Name.simple (str% "rfl"))
            let funRfl := mkUntypedFunStx [Name.simple (str% "_auto_x")] rflId
            let fun2Rfl := mkUntypedFunStx [Name.simple (str% "_auto_x"), Name.simple (str% "_auto_y")] rflId
            match ← tryAutoProof rflId with
            | some hit => pure (some hit)
            | none =>
              match ← tryAutoProof funRfl with
              | some hit => pure (some hit)
              | none => tryAutoProof fun2Rfl
          else pure none
        | _ => pure none
      let rec tryAllBases (targetField : Ix.Name) (targetIdx : Nat) (targetDom : Ix.Expr) :
          List (Ix.Expr × Ix.Expr) → IxElabM (Option Ix.Expr)
        | [] => pure none
        | (bExpr, bTy) :: restB => do
          let sameStruct : Bool := match getAppFn (stripMData bTy) with
            | .const bS _ _ => bS == structName
            | _ => false
          if sameStruct then
            pure (some (Expr.mkProj structName targetIdx bExpr))
          else
            match ← tryStructFieldFromBase fuel targetField targetDom 8 bExpr bTy with
            | some hit => pure (some hit)
            | none => tryAllBases targetField targetIdx targetDom restB
      let rec elabStructFieldsLoop : List StructFieldInfo → Ix.Expr → Ix.Expr → IxElabM Ix.Expr
        | [], curFn, _ => pure curFn
        | fInfo :: rest, curFn, curTy => do
          let curTyWhnf ← whnfForall fuel curTy
          let (domTy, nextBody) ← match stripMData curTyWhnf with
            | .forallE _ d b _ _ => pure (d, b)
            | _ => throwElabError (str% "unexpected constructor type for structure") (some stx)
          let domInst ← instantiateMVars 16 domTy
          let fValExpr ← match assignedMap.get? fInfo.fieldName with
            | some vStx => elabRec vStx (some (unwrapParamMarker domInst))
            | none =>
              let fromBase? ← tryAllBases fInfo.fieldName fInfo.fieldIdx (unwrapParamMarker domInst) baseExprs
              match fromBase? with
              | some hit => pure hit
              | none =>
                let fromSpread? : Option Ix.Expr ← match spreadExpr? with
                  | some (spE, spTy) =>
                    tryStructFieldFromBase fuel fInfo.fieldName (unwrapParamMarker domInst) 8 spE spTy
                  | none => pure none
                match fromSpread? with
                | some hit => pure hit
                | none =>
                  match fInfo.defaultVal with
                  | some defStx =>
                    if !Syntax.isMissing defStx && !Syntax.isNone defStx then
                      elabRec defStx (some (unwrapParamMarker domInst))
                    else
                      match ← tryAutoOrOptParam domInst with
                      | some autoVal => pure autoVal
                      | none => throwElabError (str% "missing field in structure") (some stx)
                  | none =>
                    match ← tryAutoOrOptParam domInst with
                    | some autoVal => pure autoVal
                    | none =>
                      if fInfo.isSubobject || fInfo.binderInfo == .instImplicit then
                        match ← synthInstanceWithV2 8 (unwrapParamMarker domInst) with
                        | some instVal => pure instVal
                        | none =>
                          let subLit := Syntax.mkNode SyntaxKind.structInst
                            #[Syntax.mkSimpleAtom (str% "{"), withNode, assignsNode, Syntax.mkSimpleAtom (str% "}")]
                          elabRec subLit (some (unwrapParamMarker domInst))
                      else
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
  let elabPropIte : IxElabM Ix.Expr := do
    if expectedType?.isNone && isNumeralLikeStx thenStx && !isNumeralLikeStx elseStx &&
       st.env.contains (Name.simple (str% "ite")) && st.env.contains (Name.simple (str% "Decidable")) then
      let condProp ← elabRec condStx (some Expr.mkProp)
      let elseVal ← elabRec elseStx none
      let branchTy ← instantiateMVars 16 (← inferType fuel elseVal)
      let thenVal ← elabRec thenStx (some branchTy)
      let branchSort ← ensureSort 32 branchTy
      let decTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Decidable")) #[]) condProp
      let decInst ← match ← synthInstanceWithV2 8 decTy with
        | some inst => pure inst
        | none => mkFreshExprMVar decTy
      let iteConst := Expr.mkConst (Name.simple (str% "ite")) #[branchSort]
      let res := Expr.mkAppN iteConst #[branchTy, condProp, decInst, thenVal, elseVal]
      ensureHasType fuel stx res expectedType?
    else
      let iteId := Syntax.mkSimpleIdent (Name.simple (str% "ite"))
      let appStx := #[condStx, thenStx, elseStx].foldl
        (fun acc a => Syntax.mkNode SyntaxKind.appTerm #[acc, a]) iteId
      elabRec appStx expectedType?
  if isDep then
    let hId :=
      let raw := Syntax.getId (args.getD 1 .missing)
      if Name.isAnonymous raw then Name.simple (str% "h") else raw
    let condProp ← elabRec condStx (some Expr.mkProp)
    let notCondProp := Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) condProp
    let (branchTy, thenLam, elseLam) ←
      if expectedType?.isNone && isNumeralLikeStx thenStx && !isNumeralLikeStx elseStx then do
        let (eVal, bTy) ← withLocalDecl hId notCondProp .default default fun hFv _ => do
          let e ← elabRec elseStx none
          let bt ← instantiateMVars 16 (← inferType fuel e)
          let eLam ← mkLambdaFVars #[hFv] e
          pure (eLam, bt)
        let tLam ← withLocalDecl hId condProp .default default fun hFv _ => do
          let t ← elabRec thenStx (some bTy)
          mkLambdaFVars #[hFv] t
        pure (bTy, tLam, eVal)
      else do
        let bTy ← match expectedType? with
          | some t => pure t
          | none =>
            let u ← mkFreshLevelMVar
            mkFreshExprMVar (Expr.mkSort u)
        let tLam ← withLocalDecl hId condProp .default default fun hFv _ => do
          let tVal ← elabRec thenStx (some bTy)
          mkLambdaFVars #[hFv] tVal
        let eLam ← withLocalDecl hId notCondProp .default default fun hFv _ => do
          let eVal ← elabRec elseStx (some bTy)
          mkLambdaFVars #[hFv] eVal
        pure (bTy, tLam, eLam)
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
      let (branchTy, thenExpr, elseExpr) ←
        if expectedType?.isNone && isNumeralLikeStx thenStx && !isNumeralLikeStx elseStx then do
          let e ← elabRec elseStx none
          let bt ← instantiateMVars 16 (← inferType fuel e)
          let t ← elabRec thenStx (some bt)
          pure (bt, t, e)
        else do
          let bTy ← match expectedType? with
            | some t => pure t
            | none =>
              let u ← mkFreshLevelMVar
              mkFreshExprMVar (Expr.mkSort u)
          let t ← elabRec thenStx (some bTy)
          let e ← elabRec elseStx (some bTy)
          pure (bTy, t, e)
      let branchSort ← ensureSort 32 branchTy
      let motive := Expr.mkLam (Name.simple (str% "b")) boolTy (liftLooseBVars branchTy 1) .default
      let casesOnConst := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "casesOn")) #[branchSort]
      let res := Expr.mkAppN casesOnConst #[motive, condExpr, elseExpr, thenExpr]
      ensureHasType fuel stx res expectedType?
    match boolAttempt? with
    | some res => pure res
    | none => elabPropIte
  else
    elabPropIte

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
                  match decodeConstructorPattern ctx.scope ctx.modIdx st.env pat0 (some indName) with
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

/-- Find the first unbound local identifier inside `s` in LEFT-TO-RIGHT source order
    (for recovering dropped binders in `ExistsUnique` `∃! x, P x`, `∏ i, f i`, `⨅ i, f i`, `{x | P x}`). -/
def findFirstUnboundIdent (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (lctx : LocalContext) (s : Stx) (defaultName : Ix.Name) : Ix.Name :=
  let lctxBound := lctx.revDecls.foldl (fun acc d => acc.insert d.userName) NameSet.empty
  let rec scanLtr : Nat → Stx → Option Ix.Name
    | 0, _ => none
    | _ + 1, .ident _ _ idF =>
      let fullNm := FName.toIxName idF
      let isKnown (nm : Ix.Name) : Bool :=
        let res := resolveIdentInScopeMap scope modIdx env.consts nm
        env.contains res || modIdx.declByName.contains res ||
        env.isCtor res || modIdx.isModuleCtor res ||
        (resolveRelativeOpen? scope env nm).isSome ||
        (mathlibUnicodeIdentAlias? env nm).isSome
      match fullNm with
      | nm@(.str (.anonymous _) strVal _) =>
        if !strVal.isEmpty && !lctxBound.contains nm && !isKnown nm then some nm else none
      | _ =>
        -- Extract unbound root variable from dotted identifiers like `i.succ`, `x.val`, `x.re`!
        if isKnown fullNm then none
        else match Name.components fullNm with
          | root :: _ :: _ =>
            let rNm := Name.simple root
            if !root.isEmpty && !lctxBound.contains rNm && !isKnown rNm then some rNm else none
          | _ => none
    | f + 1, .node _ _ args =>
      let rec goArgs : List Stx → Option Ix.Name
        | [] => none
        | c :: cs =>
          match scanLtr f c with
          | some hit => some hit
          | none => goArgs cs
      goArgs args.toList
    | _, _ => none
  (scanLtr 64 s).getD defaultName

/-- Helper: elaborate function application `f a₁ ... aₙ`, supporting leading-dot
    constructors (`.cons h t`), generalized dot-notation method insertion (`x.f a₁ ...`),
    and `CoeFun` coercion on functional structures (`FunLike`, `MonoidHom`, `Equiv`)! -/
def elabTermApp (fuel : Nat) (elabRec : Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (stx : Stx) (expectedType? : Option Ix.Expr) : IxElabM Ix.Expr := do
  let (fnStx, argStxs) := flattenAppSyntax 256 stx []
  -- 0. Parser-lowered Mathlib infix operators (`∈` / `∉` / `∤` / `→*` / `→+` / `→+*` / `→o` / `→ₜ`...)
  match fnStx with
  | .ident _ _ fnIdF =>
    let fnId := FName.toIxName fnIdF
    -- 0a. `fast_instance% e` transparency wrapper → elaborate `e` directly!
    if argStxs.size == 1 && fnId == Name.simple (str% "fast_instance%") then
      return ← elabRec (argStxs.getD 0 .missing) expectedType?
    -- 0a2. `ofNat(n)` → `OfNat.ofNat n` (e.g. `DivInvMonoid.zpow_ofNat`)
    if argStxs.size == 1 && fnId == Name.simple (str% "ofNat") then
      let stOn ← get
      if stOn.env.contains (Name.mkStr2 (str% "OfNat") (str% "ofNat")) then
        let arg0 := argStxs.getD 0 .missing
        let ofNatApp := Syntax.mkNode SyntaxKind.appTerm
          #[Syntax.mkSimpleIdent (Name.mkStr2 (str% "OfNat") (str% "ofNat")), arg0]
        if let some res ← observing? (elabRec ofNatApp expectedType?) then return res
        return ← elabRec arg0 expectedType?
    -- 0a3. `PostfixOp x` (`rᶜ`, `sᶜ`, `Xᵒᵖ`, `aᵐᵒᵖ`) emitted by Parser/NotationTable!
    if argStxs.size == 1 && fnId == Name.simple (str% "PostfixOp") then
      let stP ← get
      let arg0 := argStxs.getD 0 .missing
      let postCands : List Ix.Name := [
        Name.mkStr2 (str% "HasCompl") (str% "compl"),
        Name.mkStr2 (str% "Compl") (str% "compl"),
        Name.mkStr2 (str% "Opposite") (str% "op"),
        Name.mkStr2 (str% "MulOpposite") (str% "op")
      ]
      let rec tryPost : List Ix.Name → IxElabM (Option Ix.Expr)
        | [] => pure none
        | pNm :: rest => do
          if stP.env.contains pNm then
            let appS := Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent pNm, arg0]
            if let some res ← observing? (elabRec appS expectedType?) then return some res
          tryPost rest
      if let some res ← tryPost postCands then return res
    -- 0a4. `@[elab_as_elim]` major-premise-first elaboration for `Eq.ndrec v h` / `Eq.subst h v`
    --      when `expectedType?` is known (unlocks `Function.update`: `Eq.ndrec v h.symm`!)
    if argStxs.size == 2 && (fnId == Name.mkStr2 (str% "Eq") (str% "ndrec") ||
                             fnId == Name.mkStr2 (str% "Eq") (str% "subst")) then
      if let some expTy := expectedType? then
        let isNdrec := fnId == Name.mkStr2 (str% "Eq") (str% "ndrec")
        let proofStx := if isNdrec then argStxs.getD 1 .missing else argStxs.getD 0 .missing
        let valStx   := if isNdrec then argStxs.getD 0 .missing else argStxs.getD 1 .missing
        let elimTry? ← observing? do
          let hExpr ← elabRec proofStx none
          let hTyW ← whnf fuel (← instantiateMVars 16 (← inferType fuel hExpr))
          let (hFn, hArgs) := getAppFnArgs hTyW
          match hFn with
          | .const eqNm eqUs _ =>
            if eqNm != Name.simple (str% "Eq") || hArgs.size != 3 then
              throwElabError (str% "not eq") (some stx)
            let alpha := hArgs.getD 0 hTyW
            let aVal  := hArgs.getD 1 hTyW
            let bVal  := hArgs.getD 2 hTyW
            let expInst ← instantiateMVars 16 expTy
            -- Abstract occurrences of `bVal` (when `bVal` is an FVar) out of `expInst` to form `motive`
            let motiveLam ← match stripMData bVal with
              | .fvar bFvId _ =>
                let absExp := abstractFVar bFvId expInst
                pure (Expr.mkLam (Name.simple (str% "x")) alpha absExp .default)
              | _ =>
                pure (Expr.mkLam (Name.simple (str% "x")) alpha (liftLooseBVars expInst 1) .default)
            let motiveATy := betaReduceExpr (Expr.mkApp motiveLam aVal)
            let vExpr ← elabRec valStx (some motiveATy)
            let uMotive ← ensureSort 32 expInst
            let uEq := eqUs.getD 0 Level.mkZero
            let res :=
              if isNdrec then
                Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "ndrec")) #[uMotive, uEq])
                  #[alpha, aVal, motiveLam, vExpr, bVal, hExpr]
              else
                Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "subst")) #[uEq])
                  #[alpha, motiveLam, aVal, bVal, hExpr, vExpr]
            ensureHasKnownType fuel stx res expInst expectedType?
          | _ => throwElabError (str% "not eq") (some stx)
        if let some res := elimTry? then return res
    -- 0b. Mathlib big operators (`∃!`, `⋃`, `⋂`, `⨆`, `⨅`, `∑`, `∏`, parsed as `_bigOp.<sym> bodyStx`)!
    --     Reassociates trailing relation `(_bigOp.<sym> (lhs op rhs))` when `rhs` does not use the bound var
    --     (e.g. `⋃ n, K n = s` → `(⋃ n, K n) = s`!).
    if argStxs.size == 1 then
      match fnId with
      | .str (.str (.anonymous _) pfx _) symStr _ =>
        if pfx == (str% "_bigOp") then
          let stOp ← get
          let bodyStx := argStxs.getD 0 .missing
          let ctxNow ← read
          let varNm := findFirstUnboundIdent ctxNow.scope ctxNow.modIdx stOp.env ctxNow.lctx bodyStx (Name.simple (str% "_x"))
          -- If `bodyStx` is `lhs rel rhs` where `rhs` doesn't mention `varNm` and `lhs` does (for non-∃! ops):
          let reassoc? : Option Stx :=
            if symStr == (str% "∃!") || !Syntax.isOfKind bodyStx SyntaxKind.binOpTerm then none
            else
              let opA := Syntax.getArg bodyStx 1
              let opS := Syntax.getAtomVal opA
              let isRel : Bool :=
                opS == (str% "=") || opS == (str% "≠") || opS == (str% "≤") || opS == (str% "<=") ||
                opS == (str% "≥") || opS == (str% ">=") || opS == (str% "<") || opS == (str% ">") ||
                opS == (str% "↔") || opS == (str% "⊆")
              if !isRel then none
              else
                let lhsS := Syntax.getArg bodyStx 0
                let rhsS := Syntax.getArg bodyStx 2
                let lhsHas := (collectStxIdentNames 64 lhsS NameSet.empty).contains varNm
                let rhsHas := (collectStxIdentNames 64 rhsS NameSet.empty).contains varNm
                let rhsHasBigOp : Bool :=
                  (collectStxIdentNames 64 rhsS NameSet.empty).toList.any fun nm =>
                    match nm with
                    | .str (.str (.anonymous _) p _) _ _ => p == (str% "_bigOp")
                    | _ => false
                let alwaysSplitRel : Bool := symStr == (str% "∑") || symStr == (str% "∏")
                if lhsHas && (alwaysSplitRel || !rhsHas || rhsHasBigOp) then
                  let innerBig := Syntax.mkNode SyntaxKind.appTerm #[fnStx, lhsS]
                  some (Syntax.mkNode SyntaxKind.binOpTerm #[innerBig, opA, rhsS])
                else none
          match reassoc? with
          | some reassocStx =>
            if symStr == (str% "∑") || symStr == (str% "∏") then
              -- `∑`/`∏` NEVER return a `Prop` relation; return directly to avoid `3^k` exponential
              -- re-elaboration on equations between sums/products (`∏ i, f i = ∏ i, g i`)!
              return ← elabRec reassocStx expectedType?
            else if let some res ← observing? (elabRec reassocStx expectedType?) then return res
          | none => pure ()
          let funStx := mkUntypedFunStx [varNm] bodyStx
          -- For `∑`/`∏`, elaborate `fun i => body` ONCE FIRST so concrete index type `ι` (e.g. `Fin n`)
          -- is known BEFORE synthesizing `[Fintype ι]` for `Finset.univ` (zero duplicate re-elaboration!)
          if (symStr == (str% "∑") || symStr == (str% "∏")) &&
             stOp.env.contains (Name.mkStr2 (str% "Finset") (str% "univ")) then
            let finOpNm :=
              if symStr == (str% "∑") then Name.mkStr2 (str% "Finset") (str% "sum")
              else Name.mkStr2 (str% "Finset") (str% "prod")
            if stOp.env.contains finOpNm then
              let funE ← elabRec funStx none
              let funTyW ← whnfForall fuel (← instantiateMVars 16 (← inferType fuel funE))
              match stripMData funTyW with
              | .forallE _ idxTy _ _ _ =>
                let idxTyI ← instantiateMVars 16 idxTy
                let (uC, uTy) ← mkConstWithFreshMVarLevels (Name.mkStr2 (str% "Finset") (str% "univ"))
                let (uApp, uInsts, uRetTy) ← insertImplicitArgs 16 uC uTy []
                let (_, uArgs) := getAppFnArgs (← whnf fuel uRetTy)
                if let some idxArg := uArgs[0]? then
                  let _ ← isDefEq fuel idxArg idxTyI
                solveInstGoals fuel uInsts.reverse
                let univE ← instantiateMVars 16 uApp
                return ← applyElabBinOp fuel stx finOpNm univE funE expectedType?
              | _ => throwElabError (str% "bigOp body not fn") (some stx)
          let bigOpStx? : Option Stx :=
            if symStr == (str% "∃!") && stOp.env.contains (Name.simple (str% "ExistsUnique")) then
              some (Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent (Name.simple (str% "ExistsUnique")), funStx])
            else if symStr == (str% "⋃") && stOp.env.contains (Name.mkStr2 (str% "Set") (str% "iUnion")) then
              some (Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent (Name.mkStr2 (str% "Set") (str% "iUnion")), funStx])
            else if symStr == (str% "⋂") && stOp.env.contains (Name.mkStr2 (str% "Set") (str% "iInter")) then
              some (Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent (Name.mkStr2 (str% "Set") (str% "iInter")), funStx])
            else if symStr == (str% "⨆") && stOp.env.contains (Name.simple (str% "iSup")) then
              some (Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent (Name.simple (str% "iSup")), funStx])
            else if symStr == (str% "⨅") && stOp.env.contains (Name.simple (str% "iInf")) then
              some (Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent (Name.simple (str% "iInf")), funStx])
            else none
          if let some bigS := bigOpStx? then
            return ← elabRec bigS expectedType?
      | _ => pure ()
    -- 0c. Mathlib set builder `{x | P x}` / `{_a | True}` (parsed as `setOf predStx`)!
    if argStxs.size == 1 && fnId == Name.simple (str% "setOf") then
      let predStx := argStxs.getD 0 .missing
      let stSet ← get
      let ctxNow ← read
      let setOfNm? : Option Ix.Name :=
        if stSet.env.contains (Name.simple (str% "setOf")) then some (Name.simple (str% "setOf"))
        else if stSet.env.contains (Name.mkStr2 (str% "Set") (str% "setOf")) then some (Name.mkStr2 (str% "Set") (str% "setOf"))
        else none
      let applySetOfExpr (pE : Ix.Expr) : IxElabM Ix.Expr := do
        match setOfNm? with
        | some sNm =>
          let pTyW ← whnf fuel (← inferType fuel pE)
          match stripMData pTyW with
          | .forallE .. =>
            let (sC, sTy) ← mkConstWithFreshMVarLevels sNm
            let (sApp, sInsts, sAfter) ← insertImplicitArgs 16 sC sTy []
            match stripMData (← whnfForall fuel sAfter) with
            | .forallE _ sDom sBody _ _ =>
              let ok ← isDefEq fuel pTyW sDom
              unless ok do throwElabError (str% "setOf dom") (some stx)
              solveInstGoals fuel sInsts.reverse
              ensureHasKnownType fuel stx (Expr.mkApp sApp pE) (instantiate1 sBody pE) expectedType?
            | _ => throwElabError (str% "setOf not fn") (some stx)
          | _ => throwElabError (str% "setOf pred not fn") (some stx)
        | none => ensureHasType fuel stx pE expectedType?
      -- If `predStx` is already a `fun` lambda (`{x : T | P x}`), elaborate it ONCE directly!
      if Syntax.isOfKind predStx SyntaxKind.funTerm then
        let pE ← elabRec predStx none
        return ← applySetOfExpr pE
      -- Skip `directSet?` when `predStx` is obviously a non-function Prop formula (`binOpTerm`,
      -- `forallTerm`, `unaryOpTerm`, or `_bigOp.*`) so we don't elaborate it twice!
      let predIsPropFormula : Bool :=
        Syntax.isOfKind predStx SyntaxKind.binOpTerm ||
        Syntax.isOfKind predStx SyntaxKind.forallTerm ||
        Syntax.isOfKind predStx SyntaxKind.unaryOpTerm ||
        (Syntax.isOfKind predStx SyntaxKind.appTerm &&
         match Syntax.getArg predStx 0 with
         | .ident _ _ hdF =>
           match FName.toIxName hdF with
           | .str (.str (.anonymous _) pfx _) _ _ => pfx == (str% "_bigOp")
           | _ => false
         | _ => false)
      let directSet? ←
        if predIsPropFormula then pure none
        else observing? do
          let pE ← elabRec predStx none
          applySetOfExpr pE
      match directSet? with
      | some res => return res
      | none =>
        let varNm := findFirstUnboundIdent ctxNow.scope ctxNow.modIdx stSet.env ctxNow.lctx predStx (Name.simple (str% "_a"))
        let funStx := mkUntypedFunStx [varNm] predStx
        let pE ← elabRec funStx none
        if let some res ← observing? (applySetOfExpr pE) then
          return res
        return ← ensureHasType fuel stx pE expectedType?
    -- 0d. Multi-element set/finset/list literals `{a, b, c}` (parsed as `Singleton.singleton a b c`)!
    if argStxs.size >= 2 && fnId == Name.mkStr2 (str% "Singleton") (str% "singleton") then
      let insId := Syntax.mkSimpleIdent (Name.mkStr2 (str% "Insert") (str% "insert"))
      let singId := Syntax.mkSimpleIdent fnId
      let rec foldSetLit : List Stx → Stx
        | [] => Syntax.mkSimpleIdent (Name.mkStr2 (str% "EmptyCollection") (str% "emptyCollection"))
        | [last] => Syntax.mkNode SyntaxKind.appTerm #[singId, last]
        | x :: xs =>
          let rest := foldSetLit xs
          Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkNode SyntaxKind.appTerm #[insId, x], rest]
      return ← elabRec (foldSetLit argStxs.toList) expectedType?
    if argStxs.size >= 3 && fnId == Name.mkStr2 (str% "GetElem") (str% "getElem") &&
       Syntax.getId (argStxs.getD 0 .missing) == Name.simple (str% "𝓝") then
      -- Mathlib topology notation `𝓝[s] x` (including multi-token `𝓝[range I] f.extend I x`!)
      -- is parsed as `GetElem.getElem 𝓝 s x₀ x₁ ...`, which means `nhdsWithin (x₀ x₁ ...) s`!
      let stNhds ← get
      if stNhds.env.contains (Name.simple (str% "nhdsWithin")) then
        let nhdsWithinId := Syntax.mkSimpleIdent (Name.simple (str% "nhdsWithin"))
        let sArg := argStxs.getD 1 .missing
        let xApp := match argStxs.toList.drop 2 with
          | [] => .missing
          | x0 :: xs => xs.foldl (fun acc a => Syntax.mkNode SyntaxKind.appTerm #[acc, a]) x0
        let rewritten := Syntax.mkNode SyntaxKind.appTerm
          #[Syntax.mkNode SyntaxKind.appTerm #[nhdsWithinId, xApp], sArg]
        return ← elabRec rewritten expectedType?
    if argStxs.size == 2 && fnId == Name.mkStr2 (str% "GetElem") (str% "getElem") then
      -- When indexing a `List`/`Array`/`Vector` with `l[i.1]`, propagate `Nat` to the index so
      -- unconstrained bigOp binders `i : ?M` resolve `i.1` as `Fin.val i : Nat`!
      let stGe ← get
      if stGe.env.contains fnId && stGe.env.contains (Name.simple (str% "Nat")) then
        let geHit? ← observing? do
          let collE ← elabRec (argStxs.getD 0 .missing) none
          let collTyW ← whnf fuel (← instantiateMVars 16 (← inferType fuel collE))
          let isNatIndexed : Bool := match getAppFn (stripMData collTyW) with
            | .const c _ _ =>
              c == Name.simple (str% "List") || c == Name.simple (str% "Array") ||
              c == Name.simple (str% "Vector")
            | _ => false
          if !isNatIndexed then throwElabError (str% "not nat indexed") (some stx)
          let idxE ← elabRec (argStxs.getD 1 .missing) (some (Expr.mkConst (Name.simple (str% "Nat")) #[]))
          applyElabBinOp fuel stx fnId collE idxE expectedType?
        if let some res := geHit? then return res
    if argStxs.size == 1 then
      -- Unconstrained bigOp binder `i.cast h` (parsed as dotted `.ident i.cast` applied to `h`,
      -- where `Fin.cast : {n m} → n = m → Fin n → Fin m` takes `h` before `i`!):
      match Name.components fnId with
      | [rootStr, fieldStr] =>
        if fieldStr == (str% "cast") then
          let ctxC ← read
          let stC ← get
          if stC.env.contains (Name.mkStr2 (str% "Fin") (str% "cast")) then
            if let some d := ctxC.lctx.findUserName? (Name.simple rootStr) then
              let dTyW := instantiateMVarsPure stC.mctx 16 d.type
              let isFinOrMVar : Bool := match getAppFn (stripMData dTyW) with
                | .mvar _ _ => true
                | .const c _ _ => c == Name.simple (str% "Fin")
                | _ => false
              if isFinOrMVar then
                let finCastId := Syntax.mkSimpleIdent (Name.mkStr2 (str% "Fin") (str% "cast"))
                let hArg := argStxs.getD 0 .missing
                let iArg := Syntax.mkSimpleIdent (Name.simple rootStr)
                let rewritten := Syntax.mkNode SyntaxKind.appTerm
                  #[Syntax.mkNode SyntaxKind.appTerm #[finCastId, hArg], iArg]
                if let some okRes ← observing? (elabRec rewritten expectedType?) then
                  return okRes
      | _ => pure ()
    if argStxs.size == 3 && fnId == Name.simple (str% "ite") then
      -- Explicit `ite P 1 (a * b)` with numeral then-branch: elaborate else-branch first to get carrier type!
      let condS := argStxs.getD 0 .missing
      let thenS := argStxs.getD 1 .missing
      let elseS := argStxs.getD 2 .missing
      let stIte ← get
      if expectedType?.isNone && isNumeralLikeStx thenS && !isNumeralLikeStx elseS &&
         stIte.env.contains (Name.simple (str% "ite")) && stIte.env.contains (Name.simple (str% "Decidable")) then
        let iteTry? ← observing? do
          let condProp ← elabRec condS (some Expr.mkProp)
          let elseVal ← elabRec elseS none
          let branchTy ← instantiateMVars 16 (← inferType fuel elseVal)
          let thenVal ← elabRec thenS (some branchTy)
          let branchSort ← ensureSort 32 branchTy
          let decTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Decidable")) #[]) condProp
          let decInst ← match ← synthInstanceWithV2 8 decTy with
            | some inst => pure inst
            | none => mkFreshExprMVar decTy
          let iteConst := Expr.mkConst (Name.simple (str% "ite")) #[branchSort]
          let res := Expr.mkAppN iteConst #[branchTy, condProp, decInst, thenVal, elseVal]
          ensureHasType fuel stx res expectedType?
        if let some res := iteTry? then return res
    if argStxs.size == 2 then
      let a0 := argStxs.getD 0 .missing
      let a1 := argStxs.getD 1 .missing
      if fnId == Name.simple (str% "NotMem") then
        let memId := Syntax.mkSimpleIdent (Name.mkStr2 (str% "Membership") (str% "mem"))
        let notId := Syntax.mkSimpleIdent (Name.simple (str% "Not"))
        let swapped := Syntax.mkNode SyntaxKind.appTerm #[notId, Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkNode SyntaxKind.appTerm #[memId, a1], a0]]
        if let some res ← observing? (elabRec swapped expectedType?) then return res
        let direct := Syntax.mkNode SyntaxKind.appTerm #[notId, Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkNode SyntaxKind.appTerm #[memId, a0], a1]]
        return ← elabRec direct expectedType?
      else if fnId == Name.simple (str% "NotDvd") then
        let dvdId := Syntax.mkSimpleIdent (Name.mkStr2 (str% "Dvd") (str% "dvd"))
        let notId := Syntax.mkSimpleIdent (Name.simple (str% "Not"))
        let dvdApp := Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkNode SyntaxKind.appTerm #[dvdId, a0], a1]
        return ← elabRec (Syntax.mkNode SyntaxKind.appTerm #[notId, dvdApp]) expectedType?
      else if fnId == Name.mkStr2 (str% "Membership") (str% "mem") then
        -- `x ∈ s` parses as `Membership.mem x s`, whereas Lean 4's `Membership.mem` takes container `s` FIRST!
        -- Try container-first `(a1, a0)` first; fall back to `(a0, a1)` for explicit `Membership.mem s x` / `s ∋ x`!
        let stMem ← get
        if stMem.env.contains fnId then
          let swapTry? ← observing? do
            let sE ← elabRec a1 none
            let xE ← elabRec a0 none
            applyElabBinOp fuel stx fnId sE xE expectedType?
          if let some res := swapTry? then return res
      else if fnId == Name.mkStr2 (str% "Union") (str% "union") ||
              fnId == Name.mkStr2 (str% "Inter") (str% "inter") ||
              fnId == Name.mkStr2 (str% "HasSubset") (str% "Subset") ||
              fnId == Name.mkStr2 (str% "HasSSubset") (str% "SSubset") then
        -- Mathlib 4.37 (`UsesSetNotationForOrder`): `s ∪ t`, `s ∩ t`, `s ⊆ t`, `s ⊂ t` on `Set`/`Finset`
        -- use `Max.max`, `Min.min`, `LE.le`, `LT.lt`! Elaborate `a0` and `a1` ONCE, try legacy
        -- `Union`/`Inter`/`HasSubset`/`HasSSubset` if it solves with zero MVars, else use the order op!
        let stSetOp ← get
        let orderFallback :=
          if fnId == Name.mkStr2 (str% "Union") (str% "union") then Name.mkStr2 (str% "Max") (str% "max")
          else if fnId == Name.mkStr2 (str% "Inter") (str% "inter") then Name.mkStr2 (str% "Min") (str% "min")
          else if fnId == Name.mkStr2 (str% "HasSubset") (str% "Subset") then Name.mkStr2 (str% "LE") (str% "le")
          else Name.mkStr2 (str% "LT") (str% "lt")
        if stSetOp.env.contains orderFallback then
          let setOpAttempt? ← observing? do
            let a0E ← elabRec a0 none
            let a1E ← elabRec a1 none
            let primaryOk? ←
              if stSetOp.env.contains fnId then
                observing? do
                  let r ← applyElabBinOp fuel stx fnId a0E a1E expectedType?
                  let rI ← instantiateMVars 16 r
                  if hasExprMVar rI then throwElabError (str% "set op mvars") (some stx)
                  return rI
              else pure none
            match primaryOk? with
            | some r => return r
            | none => applyElabBinOp fuel stx orderFallback a0E a1E expectedType?
          if let some hit := setOpAttempt? then
            return hit
      else if fnId == Name.fromComponents [str% "CategoryTheory", str% "CategoryStruct", str% "comp"] then
        -- `a ≫ b` is overloaded between `CategoryTheory.CategoryStruct.comp`, `PartialEquiv.trans`,
        -- and `OpenPartialHomeomorph.trans` (`open scoped Manifold`)!
        let stComp ← get
        let compCands : List Ix.Name := [
          fnId,
          Name.mkStr2 (str% "PartialEquiv") (str% "trans"),
          Name.mkStr2 (str% "OpenPartialHomeomorph") (str% "trans")
        ]
        if compCands.any (fun c => stComp.env.contains c) then
          let compAttempt? ← observing? do
            let a0E ← elabRec a0 none
            let a1E ← elabRec a1 none
            let rec tryComp : List Ix.Name → IxElabM (Option Ix.Expr)
              | [] => pure none
              | cNm :: rest => do
                if stComp.env.contains cNm then
                  if let some res ← observing? (applyElabBinOp fuel stx cNm a0E a1E expectedType?) then
                    return some res
                tryComp rest
            match ← tryComp compCands with
            | some r => return r
            | none => throwElabError (str% "no matching comp") (some stx)
          if let some compRes := compAttempt? then
            return compRes
      else if fnId == Name.simple (str% "FunLike") then
        -- Parser maps Mathlib hom arrows (`→*`, `→+`, `→+*`, `→o`, `→ₜ`, `→ₙ*`, `→ₙ+`, `→ₗ[R]`, `→ₛₗ[σ]`)
        -- to 2-arg `FunLike A B`! Elaborate `a0` and `a1` ONCE and accept ONLY a candidate whose
        -- typeclass constraints fully synthesize (zero leftover MVars!), preventing `RingHom` from
        -- stealing `LinearMap`/`MonoidHom`/`OrderHom`/`ContinuousMap`!
        let stHom ← get
        let homCandidates : List Ix.Name := [
          Name.simple (str% "RingHom"),
          Name.simple (str% "MonoidHom"),
          Name.simple (str% "AddMonoidHom"),
          Name.simple (str% "MulHom"),
          Name.simple (str% "AddHom"),
          Name.simple (str% "OrderHom"),
          Name.simple (str% "ContinuousMap"),
          Name.simple (str% "RelHom")
        ]
        let hasLinMap := stHom.env.contains (Name.simple (str% "LinearMap"))
        if hasLinMap || homCandidates.any (fun h => stHom.env.contains h) then
          let homAttempt? ← observing? do
            let a0E ← elabRec a0 none
            let a1E ← elabRec a1 none
            let rec tryHomCands : List Ix.Name → IxElabM (Option Ix.Expr)
              | [] => pure none
              | hNm :: rest => do
                if stHom.env.contains hNm then
                  if let some res ← observing? (do
                    let r ← applyElabBinOp fuel stx hNm a0E a1E expectedType?
                    let rI ← instantiateMVars 16 r
                    if hasExprMVar rI then throwElabError (str% "hom unsolved mvars") (some stx)
                    return rI) then
                    return some res
                tryHomCands rest
            -- Also try `LinearMap σ a0E a1E` using local `σ : RingHom R S` or `RingHom.id R`!
            let tryLinearMap : IxElabM (Option Ix.Expr) := do
              if !hasLinMap then return none
              let ctxL ← read
              -- Collect candidate `σ` expressions: local `RingHom` FVars first, then `RingHom.id R`
              let mut sigmas : List Ix.Expr := []
              for d in ctxL.lctx.revDecls do
                let dTyW ← whnf fuel (← instantiateMVars 8 d.type)
                match getAppFn (stripMData dTyW) with
                | .const c _ _ =>
                  if c == Name.simple (str% "RingHom") then
                    sigmas := sigmas ++ [Expr.mkFVar d.fvarId]
                | _ => pure ()
              if stHom.env.contains (Name.mkStr2 (str% "RingHom") (str% "id")) then
                for d in ctxL.lctx.revDecls do
                  let dTyW ← whnf fuel (← instantiateMVars 8 d.type)
                  let (cFn, cArgs) := getAppFnArgs (stripMData dTyW)
                  match cFn with
                  | .const c _ _ =>
                    if c == Name.simple (str% "Semiring") || c == Name.simple (str% "Ring") ||
                       c == Name.simple (str% "CommSemiring") || c == Name.simple (str% "CommRing") ||
                       c == Name.simple (str% "Field") || c == Name.simple (str% "DivisionRing") then
                      if let some rTy := cArgs[0]? then
                        if let some idE ← observing? (do
                          let (idC, idT) ← mkConstWithFreshMVarLevels (Name.mkStr2 (str% "RingHom") (str% "id"))
                          let (id1, idGs, idAfter) ← insertImplicitArgs 16 idC idT []
                          match stripMData (← whnfForall fuel idAfter) with
                          | .forallE _ rDom _ _ _ =>
                            let _ ← isDefEq fuel (← inferType fuel rTy) rDom
                            let appR := Expr.mkApp id1 rTy
                            let (_, idGs2, _) ← insertImplicitArgs 16 appR (← inferType fuel appR) idGs
                            let allOk ← solveAllInstGoals fuel idGs2.reverse
                            unless allOk do throwElabError (str% "no id") (some stx)
                            return (← instantiateMVars 16 appR)
                          | _ => throwElabError (str% "no id") (some stx)) then
                          sigmas := sigmas ++ [idE]
                  | _ => pure ()
              let rec trySigmas : List Ix.Expr → IxElabM (Option Ix.Expr)
                | [] => pure none
                | sigE :: restS => do
                  let hit? ← observing? do
                    let (lmC, lmTy) ← mkConstWithFreshMVarLevels (Name.simple (str% "LinearMap"))
                    let (lm1, g1, ty1) ← insertImplicitArgs 16 lmC lmTy []
                    let applyOne (fnCur tyCur argE : Ix.Expr) (gs : List Ix.Expr) :
                        IxElabM (Ix.Expr × Ix.Expr × List Ix.Expr) := do
                      let (fA, gs', tA) ← insertImplicitArgs 16 fnCur tyCur gs
                      match stripMData (← whnfForall fuel tA) with
                      | .forallE _ dom b _ _ =>
                        let argE' ← ensureHasKnownType fuel stx argE (← inferType fuel argE) (some dom)
                        return (Expr.mkApp fA argE', instantiate1 b argE', gs')
                      | _ => throwElabError (str% "lm arg") (some stx)
                    let (lm2, ty2, g2) ← applyOne lm1 ty1 sigE g1
                    let (lm3, ty3, g3) ← applyOne lm2 ty2 a0E g2
                    let (lm4, ty4, g4) ← applyOne lm3 ty3 a1E g3
                    let (lm5, g5, ty5) ←
                      if ← hasOnlyTrailingImplicitBinders fuel ty4 then
                        insertImplicitArgs 16 lm4 ty4 g4
                      else pure (lm4, g4, ty4)
                    solveInstGoals fuel g5.reverse
                    solveUnassignedClassMVarsInExpr fuel lm5
                    let res ← ensureHasKnownType fuel stx (← instantiateMVars 16 lm5) (← instantiateMVars 16 ty5) expectedType?
                    let resI ← instantiateMVars 16 res
                    if hasExprMVar resI then throwElabError (str% "lm mvars") (some stx)
                    return resI
                  match hit? with
                  | some r => pure (some r)
                  | none => trySigmas restS
              trySigmas sigmas
            match ← tryHomCands [Name.simple (str% "RingHom")] with
            | some r => return r
            | none =>
              match ← tryLinearMap with
              | some r => return r
              | none =>
                match ← tryHomCands homCandidates.tail with
                | some r => return r
                | none => throwElabError (str% "no matching hom") (some stx)
          if let some homRes := homAttempt? then
            return homRes
  | _ => pure ()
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
  -- 2. Generalized dot-notation application `base.method a₁ ... aₙ` (BOTH `projTerm` like
  --    `(s.cons a ha).filter p` AND dotted local-variable `Stx.ident` like `s.filter p`,
  --    `l.flatMap f`, `s.cons a ha`, `l.filterMap (fun _ => ...)`) where `base` may go into
  --    a non-first explicit parameter AND preceding args need expected-type propagation!
  let mut dotDirectRes? : Option (Ix.Expr × Ix.Expr × List Ix.Expr × List Stx) := none
  if !isExplicitAt && !argStxs.isEmpty then
    let ctxDot ← read
    let dotTarget? : Option (IxElabM Ix.Expr × Ix.Name × Bool) :=
      if Syntax.isOfKind fnStx SyntaxKind.projTerm then
        let baseStx := Syntax.getArg fnStx 0
        let fieldStx := Syntax.getArg fnStx 2
        if !Syntax.isOfKind baseStx SyntaxKind.holeTerm && !Syntax.isOfKind fieldStx SyntaxKind.numLit then
          some (elabRec baseStx none, Syntax.getId fieldStx, true)
        else none
      else
        match fnStx with
        | .ident _ _ _ =>
          let rawId := Syntax.getId fnStx
          match splitRootAndFields rawId with
          | some (rootNm, fields) =>
            match ctxDot.lctx.findUserName? rootNm with
            | some rootDecl =>
              let initFields := fields.dropLast
              let lastField := fields.getLastD (str% "")
              if !lastField.isEmpty && !lastField.all Char.isDigit then
                some (applyFieldProjChain fuel initFields (Expr.mkFVar rootDecl.fvarId) none,
                      Name.simple lastField, false)
              else none
            | none => none
          | none => none
        | _ => none
    if let some (mkBaseExpr, fieldId, isProjTermKind) := dotTarget? then
      -- 2a. Fast, expected-type-propagating direct method placement (`Finset.filter`, `List.flatMap`,
      --     `List.filter`, `List.filterMap`, `List.map`, `Finset.cons`, `Finset.image`, ...),
      --     with pre-unify lookahead so `s.filter fun i => i ∈ t` types `i : α` BEFORE elaborating `fun`!
      let directPlacement? ← observing? do
        let baseExpr ← mkBaseExpr
        let baseTy0 ← inferType fuel baseExpr
        let baseTyInst ← instantiateMVars 16 baseTy0
        let baseTyW ← whnf fuel baseTyInst
        let stD ← get
        let isDirectField (tyNm : Ix.Name) : Bool :=
          match stD.env.structTable.get? tyNm with
          | some sInfo => sInfo.fields.any (fun f => f.fieldName == fieldId)
          | none => false
        let rawHeadNm? : Option Ix.Name := match getAppFn (stripMData baseTyInst) with
          | .const nm _ _ => some nm
          | _ => none
        let whnfHeadNm? : Option Ix.Name := match getAppFn (stripMData baseTyW) with
          | .const nm _ _ => some nm
          | _ => none
        let methodNm? : Option Ix.Name :=
          match rawHeadNm? with
          | some rNm =>
            if !isDirectField rNm && stD.env.contains (Name.append rNm fieldId) then
              some (Name.append rNm fieldId)
            else
              match whnfHeadNm? with
              | some wNm =>
                if !isDirectField wNm && stD.env.contains (Name.append wNm fieldId) then
                  some (Name.append wNm fieldId)
                else none
              | none => none
          | none =>
            match whnfHeadNm? with
            | some wNm =>
              if !isDirectField wNm && stD.env.contains (Name.append wNm fieldId) then
                some (Name.append wNm fieldId)
              else none
            | none => none
        match methodNm? with
        | none => throwElabError (str% "no direct dot method") (some stx)
        | some methodNm =>
          let (mC, mTy) ← mkConstWithFreshMVarLevels methodNm
          let (m1, pnd1, ty1) ← insertImplicitArgs 16 mC mTy []
          -- Pre-unify lookahead: if the first explicit param does NOT already match `baseTyInst`,
          -- scan ahead (up to 6 binders) for a non-dependent `.default` param whose head matches
          -- `rawHeadNm?`/`whnfHeadNm?` and unify transactionally to bind `?α := α` early!
          let matchesHead (d : Ix.Expr) : Bool :=
            match getAppFn (stripMData d) with
            | .const c _ _ => rawHeadNm? == some c || whnfHeadNm? == some c
            | _ => false
          let rec preUnifySlot : Nat → Ix.Expr → IxElabM Unit
            | 0, _ => pure ()
            | k + 1, t => do
              match stripMData t with
              | .forallE _ d b bi _ =>
                if bi == .default && !hasLooseBVars d && matchesHead d then
                  let _ ← observing? do
                    let ok ← isDefEq fuel baseTyInst d
                    unless ok do throwElabError (str% "preunify miss") (some stx)
                else
                  preUnifySlot k b
              | _ => pure ()
          let firstMatchesNow? ← observing? do
            let ty1W ← whnfForall fuel ty1
            match stripMData ty1W with
            | .forallE _ d _ _ _ =>
              let ok ← isDefEq fuel baseTyInst d
              unless ok do throwElabError (str% "first miss") (some stx)
              pure ()
            | _ => throwElabError (str% "not forall") (some stx)
          if firstMatchesNow?.isNone then
            preUnifySlot 6 (← whnfForall fuel ty1)
          -- Walk explicit binders until `baseExpr` fits (elaborating preceding args with `some dom`!).
          let rec walkUntilBase : Nat → Ix.Expr → Ix.Expr → List Ix.Expr → List Stx →
              IxElabM (Ix.Expr × Ix.Expr × List Ix.Expr × List Stx)
            | 0, _, _, _, _ => throwElabError (str% "dot method fuel") (some stx)
            | k + 1, cFn0, cTy0, pnd0, remArgs => do
              let (cFn, pnd, cTy) ← insertImplicitArgs 16 cFn0 cTy0 pnd0
              let cTyW ← whnfForall fuel cTy
              match stripMData cTyW with
              | .forallE _ dom body _ _ =>
                let baseFits? ← observing? do
                  let ok ← isDefEq fuel baseTyInst dom
                  unless ok do throwElabError (str% "base slot miss") (some stx)
                  pure ()
                if baseFits?.isSome then
                  return (Expr.mkApp cFn baseExpr, instantiate1 body baseExpr, pnd, remArgs)
                else
                  match remArgs with
                  | aStx :: restArgs =>
                    let domI ← instantiateMVars 16 dom
                    let aE ← elabRec aStx (some domI)
                    walkUntilBase k (Expr.mkApp cFn aE) (instantiate1 body aE) pnd restArgs
                  | [] =>
                    throwElabError (str% "base slot not found") (some stx)
              | _ => throwElabError (str% "dot method arity") (some stx)
          walkUntilBase 12 m1 ty1 pnd1 argStxs.toList
      match directPlacement? with
      | some hit => dotDirectRes? := some hit
      | none =>
        -- 2b. Fallback: `V2.elabDotNotationV2` (handles parent-structure methods & coercions on `base`!)
        if isProjTermKind then
          let dotAttempt? ← observing? do
            let baseExpr ← mkBaseExpr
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
              solveUnassignedClassMVarsInExpr fuel dotRes.expr
              ensureHasKnownType fuel stx (← instantiateMVars 16 dotRes.expr) (← instantiateMVars 16 dotRes.resultType) expectedType?
            | (none, _) =>
              throwElabError (str% "generalized dot notation fallback") (some stx)
          if let some res := dotAttempt? then
            return res
  let (fnExpr, fnTy, initPendingGoals, remArgStxsList) ← match dotDirectRes? with
    | some (dFn, dTy, dPnd, dRem) => pure (dFn, dTy, dPnd, dRem)
    | none =>
      let (fE, fT) ← match fnStx with
        | .ident .. => elabIdentWithLevelsAndType fuel fnStx none
        | _ => do
          let e ← elabRec fnStx none
          let t ← inferType fuel e
          pure (e, t)
      pure (fE, fT, [], argStxs.toList)
  let rec applyAppArgs : List Stx → Ix.Expr → Ix.Expr → List Ix.Expr → IxElabM (Ix.Expr × Ix.Expr × List Ix.Expr)
    | [], curFn, curTy, pending => pure (curFn, curTy, pending)
    | argStx :: rest, curFn0, curTy0, pending0 => do
      -- Non-exponential named-argument fallback (`(α := ...)` / `(l := l)`): matches ONLY the
      -- current `argStx` against at most 2 leading `.implicit`/`.strictImplicit` binders of
      -- `curTy0` (NEVER wrapping `applyAppArgs rest` inside `observing?`!).
      let tryImplicitArgOnly : IxElabM (Option (Ix.Expr × Ix.Expr × List Ix.Expr)) := do
        if isExplicitAt then return none
        let rec scanImp : Nat → Ix.Expr → Ix.Expr → List Ix.Expr → IxElabM (Option (Ix.Expr × Ix.Expr × List Ix.Expr))
          | 0, _, _, _ => pure none
          | k + 1, cFn, cTy, pnd => do
            let cW ← whnfForall fuel cTy
            match stripMData cW with
            | .forallE nm dom body bi _ =>
              if bi == .implicit || bi == .strictImplicit then
                match ← observing? (elabRec argStx (some dom)) with
                | some argE => pure (some (Expr.mkApp cFn argE, instantiate1 body argE, pnd))
                | none =>
                  let mv ← mkFreshExprMVar (unwrapParamMarker dom) nm
                  scanImp k (Expr.mkApp cFn mv) (instantiate1 body mv) pnd
              else if bi == .instImplicit then
                let mv ← mkFreshExprMVar (unwrapParamMarker dom) nm
                scanImp k (Expr.mkApp cFn mv) (instantiate1 body mv) (mv :: pnd)
              else pure none
            | _ => pure none
        scanImp 2 curFn0 curTy0 pending0
      let (curFn, pending, curTy) ←
        if !isExplicitAt then insertImplicitArgs 16 curFn0 curTy0 pending0
        else pure (curFn0, pending0, curTy0)
      let curTyWhnf ← whnfForall fuel curTy
      match stripMData curTyWhnf with
      | .forallE _ dom body _ _ =>
        -- Try normal explicit argument first; ONLY if THIS single argument fails, try `tryImplicitArgOnly`!
        -- NEVER run `tryImplicitArgOnly` on standard binary/logic/set ops or compound `binOpTerm` args,
        -- and capture `firstErr` directly instead of re-elaborating `argStx` (eliminates 4^k hang!).
        let isSkipImpFallbackFn : Bool := match getAppFn (stripMData curFn0) with
          | .const nm _ _ =>
            nm == Name.mkStr2 (str% "HAdd") (str% "hAdd") ||
            nm == Name.mkStr2 (str% "HMul") (str% "hMul") ||
            nm == Name.mkStr2 (str% "HSub") (str% "hSub") ||
            nm == Name.mkStr2 (str% "HDiv") (str% "hDiv") ||
            nm == Name.mkStr2 (str% "HPow") (str% "hPow") ||
            nm == Name.mkStr2 (str% "HMod") (str% "hMod") ||
            nm == Name.mkStr2 (str% "HAppend") (str% "hAppend") ||
            nm == Name.mkStr2 (str% "HSMul") (str% "hSMul") ||
            nm == Name.simple (str% "Eq") || nm == Name.simple (str% "Ne") ||
            nm == Name.mkStr2 (str% "LE") (str% "le") || nm == Name.mkStr2 (str% "LT") (str% "lt") ||
            nm == Name.mkStr2 (str% "GE") (str% "ge") || nm == Name.mkStr2 (str% "GT") (str% "gt") ||
            nm == Name.mkStr2 (str% "Max") (str% "max") || nm == Name.mkStr2 (str% "Min") (str% "min") ||
            nm == Name.simple (str% "And") || nm == Name.simple (str% "Or") ||
            nm == Name.simple (str% "Iff") || nm == Name.simple (str% "Not") ||
            nm == Name.mkStr2 (str% "Membership") (str% "mem") ||
            nm == Name.mkStr2 (str% "HasSubset") (str% "Subset") ||
            nm == Name.mkStr2 (str% "HasSSubset") (str% "SSubset") ||
            nm == Name.mkStr2 (str% "Union") (str% "union") ||
            nm == Name.mkStr2 (str% "Inter") (str% "inter") ||
            nm == Name.mkStr2 (str% "SDiff") (str% "sdiff") ||
            nm == Name.mkStr2 (str% "Finset") (str% "sum") ||
            nm == Name.mkStr2 (str% "Finset") (str% "prod")
          | _ => false
        let allowImpFallback : Bool :=
          !isExplicitAt && !(curFn == curFn0) && !isSkipImpFallbackFn &&
          !Syntax.isOfKind argStx SyntaxKind.binOpTerm
        if allowImpFallback then
          let firstRes : Except ElabError Ix.Expr ← fun ctx st =>
            match elabRec argStx (some dom) ctx st with
            | .ok v st1 => .ok (Except.ok v) st1
            | .error e => .ok (Except.error e) st
          match firstRes with
          | .ok argExpr =>
            applyAppArgs rest (Expr.mkApp curFn argExpr) (instantiate1 body argExpr) pending
          | .error firstErr =>
            match ← tryImplicitArgOnly with
            | some (impFn, impTy, impPnd) => applyAppArgs rest impFn impTy impPnd
            | none => fun _ _ => .error firstErr
        else
          let argExpr ← elabRec argStx (some dom)
          applyAppArgs rest (Expr.mkApp curFn argExpr) (instantiate1 body argExpr) pending
      | _ =>
        -- If no explicit binder remained after `insertImplicitArgs`, check named-arg implicit supply first!
        if !isExplicitAt && !(curFn == curFn0) then
          if let some (impFn, impTy, impPnd) ← tryImplicitArgOnly then
            return ← applyAppArgs rest impFn impTy impPnd
        -- Try direct `DFunLike.coe` / `FunLike.coe` first, then `V2.Coe.coerceToFunctionV2`!
        let ctxNow ← read
        let stNow ← get
        let skipCoeFun : Bool := match getAppFn (stripMData curTyWhnf) with
          | .const nm _ _ =>
            nm == Name.simple (str% "Eq") || nm == Name.simple (str% "Ne") ||
            nm == Name.simple (str% "And") || nm == Name.simple (str% "Or") ||
            nm == Name.simple (str% "Iff") || nm == Name.simple (str% "Not") ||
            nm == Name.simple (str% "List") || nm == Name.simple (str% "Nat") ||
            nm == Name.simple (str% "Int") || nm == Name.simple (str% "Bool") ||
            nm == Name.simple (str% "String") || nm == Name.simple (str% "Char") ||
            nm == Name.simple (str% "Array") || nm == Name.simple (str% "Option") ||
            nm == Name.simple (str% "Unit") || nm == Name.simple (str% "PUnit") ||
            nm == Name.simple (str% "True") || nm == Name.simple (str% "False") ||
            nm == Name.simple (str% "Prod") || nm == Name.simple (str% "Sum") ||
            nm == Name.mkStr2 (str% "Membership") (str% "mem") ||
            nm == Name.mkStr2 (str% "LE") (str% "le") || nm == Name.mkStr2 (str% "LT") (str% "lt")
          | .mvar _ _ => true
          | .sort _ _ => true
          | _ => false
        let directFunLike? : Option (Ix.Expr × Ix.Expr) ←
          if skipCoeFun then pure none
          else
            let tryFL (fnNm : Ix.Name) : IxElabM (Option (Ix.Expr × Ix.Expr)) := do
              if !stNow.env.contains fnNm then return none
              observing? do
                let (flC, flTy) ← mkConstWithFreshMVarLevels fnNm
                let (flApp, flInsts, flAfter) ← insertImplicitArgs 16 flC flTy []
                match stripMData (← whnfForall fuel flAfter) with
                | .forallE _ fDom fBody _ _ =>
                  let ok ← isDefEq fuel curTyWhnf fDom
                  unless ok do throwElabError (str% "funlike dom") (some argStx)
                  let coercedFn := Expr.mkApp flApp curFn
                  let coercedTy := instantiate1 fBody curFn
                  let allOk ← solveAllInstGoals fuel flInsts.reverse
                  unless allOk do throwElabError (str% "funlike inst") (some argStx)
                  return (coercedFn, ← instantiateMVars 16 coercedTy)
                | _ => throwElabError (str% "funlike not fn") (some argStx)
            match ← tryFL (Name.mkStr2 (str% "DFunLike") (str% "coe")) with
            | some hit => pure (some hit)
            | none =>
              match ← tryFL (Name.mkStr2 (str% "FunLike") (str% "coe")) with
              | some hit => pure (some hit)
              | none =>
                match ← tryFL (Name.mkStr2 (str% "CoeFun") (str% "coe")) with
                | some hit => pure (some hit)
                | none => tryStructToFunProj fuel 4 curFn curTyWhnf
        match directFunLike? with
        | some (coercedFn, coercedTy) =>
          let coercedTyW ← whnfForall fuel coercedTy
          match stripMData coercedTyW with
          | .forallE _ dom body _ _ =>
            let argExpr ← elabRec argStx (some dom)
            applyAppArgs rest (Expr.mkApp coercedFn argExpr) (instantiate1 body argExpr) pending
          | _ =>
            throwElabError (str% "application function expected") (some argStx)
        | none =>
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
  let (curFn, curTy, pendingInstGoals) ← applyAppArgs remArgStxsList fnExpr fnTy initPendingGoals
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
  -- Pre-unify `curTy` with `expectedType?` BEFORE solving pending typeclass instance goals when
  -- both heads are concrete (non-MVar): this binds carrier MVars (e.g. `pos_of_ne_zero ?_` against
  -- expected `0 < b` assigns `?α := α, ?a := b`) so `solveInstGoals` resolves local instances in O(1)
  -- instead of searching global Mathlib instances on unconstrained `?α`!
  -- Uses `observing?` so coercion mismatches roll back cleanly for `ensureHasKnownType` below.
  if !pendingInstGoals.isEmpty then
    if let some expTy := expectedType? then
      let curTyInst ← instantiateMVars 16 curTy
      let expTyInst ← instantiateMVars 16 expTy
      let isMVarHd (e : Ix.Expr) : Bool :=
        match getAppFn (stripMData e) with | .mvar _ _ => true | _ => false
      if !isMVarHd curTyInst && !isMVarHd expTyInst then
        let _ ← observing? do
          let ok ← isDefEq fuel curTyInst expTyInst
          unless ok do throwElabError (str% "pre-unify mismatch") (some stx)
  solveInstGoals fuel pendingInstGoals.reverse
  ensureHasKnownType fuel stx curFn curTy expectedType?

/-- Replace bare section-placeholder atoms `.atom "·"` inside `stx` with fresh identifiers
    `_cdot_0, _cdot_1, ...`, returning `(newStx, freshParamNames)` so `(· < · : α → α → Prop)`
    elaborates cleanly as `fun _cdot_0 _cdot_1 => _cdot_0 < _cdot_1`! -/
def desugarCdotStx : Nat → Stx → Nat → Stx × Nat × List Ix.Name
  | 0, s, idx => (s, idx, [])
  | f + 1, s, idx =>
    match s with
    | .atom _ sym =>
      if Sym.beq sym (s% "·") then
        let nm := Name.mkNat (Name.simple (str% "_cdot")) idx
        (Syntax.mkSimpleIdent nm, idx + 1, [nm])
      else (s, idx, [])
    | .node info kF as =>
      let rec goArgs : List Stx → Nat → List Stx → List Ix.Name → List Stx × Nat × List Ix.Name
        | [], i, revA, revN => (revA.reverse, i, revN.reverse)
        | c :: cs, i, revA, revN =>
          let (c', i', ns) := desugarCdotStx f c i
          goArgs cs i' (c' :: revA) (ns.reverse ++ revN)
      let (newAs, idx', nms) := goArgs as.toList idx [] []
      (.node info kF (Stx.ofList newAs), idx', nms)
    | other => (other, idx, [])

/-- Main bidirectional term elaborator, parameterized by a tactic handler
    and structurally recursive on `fuel : Nat`. -/
def elabTermWith
    (evalTacticFn : (Stx → Option Ix.Expr → IxElabM Ix.Expr) → Nat → Stx → Ix.Name → IxElabM Unit) :
    Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr
  | 0, stx, _ => throwElabError (str% "elaborator fuel exhausted in term") (some stx)
  | fuel + 1, stx0, expectedType? => withRef stx0 do
    -- Skip broken user `macro_rules` on internal `_bigOp.*` nodes (`∃!`, `⋃`, `∑`, ...)
    -- using `flattenAppSyntax` so nested `appTerm`s like `((_bigOp.∃! ...))` are also protected!
    let isInternalBigOp : Bool :=
      if Syntax.isOfKind stx0 SyntaxKind.appTerm then
        match (flattenAppSyntax 32 stx0 []).1 with
        | .ident _ _ idF =>
          match FName.toIxName idF with
          | .str (.str (.anonymous _) pfx _) _ _ => pfx == (str% "_bigOp")
          | _ => false
        | _ => false
      else false
    let stx ← if isInternalBigOp then pure stx0 else expandMacroM 16 stx0
    let elabRec (s : Stx) (exp? : Option Ix.Expr) : IxElabM Ix.Expr :=
      elabTermWith evalTacticFn fuel s exp?
    match stx with
    | .missing | .snil | .scons .. =>
      throwElabError "missing syntax node in term"
    -- 1. Bare identifier (including section coercion operator `_op.↑` for `((↑) : A → B)`!)
    | .ident _ _ idF =>
      let rawNm := FName.toIxName idF
      if rawNm == Name.mkStr2 (str% "_op") (str% "↑") ||
         rawNm == Name.mkStr2 (str% "_op") (str% "⇑") ||
         rawNm == Name.mkStr2 (str% "_op") (str% "↥") then
        match expectedType? with
        | some expTy =>
          let expW ← whnfForall fuel (← instantiateMVars 16 expTy)
          match stripMData expW with
          | .forallE nm dom body bi _ =>
            let lamExpr ← withLocalDecl (if Name.isAnonymous nm then Name.simple (str% "_x") else nm) dom bi default fun fvId fvExpr => do
              let codTy := instantiate1 body fvExpr
              let coerced ← ensureHasKnownType fuel stx fvExpr dom (some codTy)
              mkLambdaFVars #[fvId] coerced
            return (← instantiateMVars 16 lamExpr)
          | _ =>
            let (e, eTy) ← elabIdentWithLevelsAndType fuel (Syntax.mkSimpleIdent (Name.mkStr2 (str% "Coe") (str% "coe"))) none
            ensureHasKnownType fuel stx e eTy expectedType?
        | none =>
          let (e, eTy) ← elabIdentWithLevelsAndType fuel (Syntax.mkSimpleIdent (Name.mkStr2 (str% "Coe") (str% "coe"))) none
          ensureHasKnownType fuel stx e eTy expectedType?
      else
        let (e, eTy) ← elabIdentWithLevelsAndType fuel stx none expectedType?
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
        -- If expected type is known and NOT `Nat`, try direct `OfNat α n` (via `synthInstanceWithV2`
        -- which includes O(1) local-instance parent expansion!), `Int.ofNat`, `V2.elabNatLitCoeV2`,
        -- and algebraic `Zero.zero` (`0`) / `One.one` (`1`) fallback for Mathlib monoids/rings!
        let v2Lit? : Option Ix.Expr ← match expectedType? with
          | some expTy =>
            let expW ← whnf fuel (← instantiateMVars 16 expTy)
            let expHeadIsMVar : Bool := match getAppFn (stripMData expW) with | .mvar _ _ => true | _ => false
            if expW != natConst && !expHeadIsMVar then
              -- 1. Fast direct `OfNat.ofNat` via `synthInstanceWithV2` (hits `One.toOfNat1`/`Zero.toOfNat0` + local superclasses in O(1)!)
              let directOfNat? : Option Ix.Expr ←
                if st.env.contains (Name.simple (str% "OfNat")) && st.env.contains ofNatName then
                  observing? do
                    let (_, uExp) ← ensureSortWithCoe 32 expW
                    let uParam := match normalizeLevel uExp with | .succ p _ => p | other => other
                    let clsGoal := Expr.mkAppN (Expr.mkConst (Name.simple (str% "OfNat")) #[uParam]) #[expW, rawLit]
                    match ← synthInstanceWithV2 8 clsGoal with
                    | some instVal =>
                      return Expr.mkAppN (Expr.mkConst ofNatName #[uParam]) #[expW, rawLit, instVal]
                    | none => throwElabError (str% "no OfNat") (some stx)
                else pure none
              match directOfNat? with
              | some hit => pure (some hit)
              | none =>
                -- 2. Direct `Int.ofNat n` when target is `Int`
                if expW == Expr.mkConst (Name.simple (str% "Int")) #[] &&
                   st.env.contains (Name.mkStr2 (str% "Int") (str% "ofNat")) then
                  pure (some (Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Int") (str% "ofNat")) #[]) rawLit))
                else if !hasExprMVar expW && st.env.contains (Name.simple (str% "OfNat")) then
                  let ctxNow ← read
                  let ps := toPostponeStateForClasses st [Name.simple (str% "OfNat"), Name.simple (str% "Zero"), Name.simple (str% "One")]
                  match Ix.Frontend.Elab.V2.elabNatLitCoeV2 ctxNow ps n (some expW) with
                  | (some cRes, ps1) =>
                    set ps1.metaState.elabState
                    pure (some cRes.expr)
                  | (none, _) =>
                    let tryAlgLit (clsNm fnNm : Ix.Name) : IxElabM (Option Ix.Expr) := do
                      if !st.env.contains clsNm || !st.env.contains fnNm then return none
                      observing? do
                        let (_, uExp) ← ensureSortWithCoe 32 expW
                        let uParam := match normalizeLevel uExp with | .succ p _ => p | other => other
                        let clsGoal := Expr.mkApp (Expr.mkConst clsNm #[uParam]) expW
                        match ← synthInstanceWithV2 8 clsGoal with
                        | some instVal =>
                          return Expr.mkAppN (Expr.mkConst fnNm #[uParam]) #[expW, instVal]
                        | none => throwElabError (str% "no alg lit") (some stx)
                    if n == 0 then tryAlgLit (Name.simple (str% "Zero")) (Name.mkStr2 (str% "Zero") (str% "zero"))
                    else if n == 1 then tryAlgLit (Name.simple (str% "One")) (Name.mkStr2 (str% "One") (str% "one"))
                    else if st.env.contains (Name.simple (str% "NatCast")) &&
                            st.env.contains (Name.mkStr2 (str% "NatCast") (str% "natCast")) then
                      observing? do
                        let (_, uExp) ← ensureSortWithCoe 32 expW
                        let uParam := match normalizeLevel uExp with | .succ p _ => p | other => other
                        let clsGoal := Expr.mkApp (Expr.mkConst (Name.simple (str% "NatCast")) #[uParam]) expW
                        match ← synthInstanceWithV2 8 clsGoal with
                        | some instVal =>
                          return Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "NatCast") (str% "natCast")) #[uParam])
                            #[expW, instVal, rawLit]
                        | none => throwElabError (str% "no NatCast") (some stx)
                    else pure none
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
      -- 3.10. Type ascription `(e : vPref T)` (also desugars bare `·` section placeholders!)
      else if kind == SyntaxKind.typeAscription then
        let termStx0 := args.getD 1 .missing
        let tyStx    := args.getD 4 .missing
        let (termNoCdot, _, cdotNames) := desugarCdotStx 64 termStx0 0
        let termStx :=
          if cdotNames.isEmpty then termStx0
          else mkUntypedFunStx cdotNames termNoCdot
        let ascTy0 ← elabRec tyStx none
        let ascTy ← match ← observing? (ensureSort 32 ascTy0) with
          | some _ => pure ascTy0
          | none =>
            let (coercedAsc, _) ← ensureSortWithCoe 32 ascTy0
            pure coercedAsc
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
        let domTy0 ← elabRec domStx none
        let domTy ← match ← observing? (ensureSortIfNotForall 32 domTy0) with
          | some _ => pure domTy0
          | none =>
            let (coercedDom, _) ← ensureSortWithCoe 32 domTy0
            pure coercedDom
        let retContract := (decodeContractPrefix vPrefNode).toValueContract
        let codTy ← withLocalDecl Name.mkAnon domTy .default default fun fvId _ => do
          let cTy0 ← elabRec codStx (if isExpProp then some Expr.mkProp else none)
          let cTy ← if !isExpProp then
            match ← observing? (ensureSortIfNotForall 32 cTy0) with
            | some _ => pure cTy0
            | none =>
              let (coercedCod, _) ← ensureSortWithCoe 32 cTy0
              pure coercedCod
          else pure cTy0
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
        -- Recover false-positive bounded binder `(_bound op rhs)` emitted by Parser when a
        -- parenthesized proposition `(a ≠ b) → body` or `(a ≠ b ↔ c = d) → body` precedes `→`!
        let boundRecovery? : Option Stx :=
          match groups with
          | [g] =>
            if !isKw && g.names.size == 1 then
              match g.typeStx? with
              | some tyS =>
                if Syntax.isOfKind tyS SyntaxKind.binOpTerm &&
                   Syntax.getAtomVal (Syntax.getArg tyS 0) == (str% "_bound") then
                  let lhsId := Syntax.mkSimpleIdent (g.names.getD 0 Name.mkAnon)
                  let opA := Syntax.getArg tyS 1
                  let rhsS := Syntax.getArg tyS 2
                  let domProp := Syntax.mkNode SyntaxKind.binOpTerm #[lhsId, opA, rhsS]
                  some (Syntax.mkNode SyntaxKind.arrowTerm #[domProp, Syntax.mkSimpleAtom (str% "→"), vPrefNode, bodyStx])
                else none
              | none => none
            else none
          | _ => none
        match boundRecovery? with
        | some arrowStx => elabRec arrowStx expectedType?
        | none =>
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
          let projExpr ← elabProjOnExpr fuel baseExpr fieldStx expectedType?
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
      -- 3.27. Parenthesized term `(e)` (unwrap & desugar any bare `·` section placeholders)
      else if kind == SyntaxKind.parenTerm then
        let inner0 := if args.size >= 2 then args.getD 1 .missing else args.getD 0 .missing
        let (innerNoCdot, _, cdotNames) := desugarCdotStx 64 inner0 0
        let inner :=
          if cdotNames.isEmpty then inner0
          else mkUntypedFunStx cdotNames innerNoCdot
        elabRec inner expectedType?
      -- 3.28. Unexpanded `macroCall` fallback (e.g. notation whose rule name resolves to a constant)
      else if kind == SyntaxKind.macroCall then
        let hd := args.getD 0 .missing
        let restArgs := args.toList.drop 1
        let appStx := restArgs.foldl (fun acc a => Syntax.mkNode SyntaxKind.appTerm #[acc, a]) hd
        if let some res ← observing? (elabRec appStx expectedType?) then
          return res
        throwElabError (str% "unsupported syntax node in term") (some stx)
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
