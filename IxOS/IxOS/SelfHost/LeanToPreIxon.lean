import IxOS.PreIxon
import Ix.Frontend.Scope

/-!
# Lean Surface Syntax → `PreIxon` Lowering (`IxOS.SelfHost.LeanToPreIxon`)

Lowers a parsed Lean module (`Ix.Frontend.Parser.Stx`) into a syntax-agnostic,
scope-resolved, macro-expanded `IxOS.PreIxon.PreModule`:

- Resolves `namespace` / `section` / `end` / `open` / `variable` / `universe` via
  `Ix.Frontend.buildModuleIndex` so every emitted `PreDecl` is self-contained.
- Expands Lean syntax `macro` / `macro_rules` / `notation` rules on `Stx` BEFORE lowering
  so Lean surface macros never leak into `PreIxon`.
- Resolves all local binders (`fun`, `forall`, arrows, `let`, `let rec`, `have`, `match`
  patterns, `if h : ...`, declaration parameters) to exact de Bruijn `PreExpr.var` indices.
- Lowers elaborators and tactics uniformly into extensible `PreExpr.form` nodes
  (`Core.match`, `Core.if`, `Core.dite`, `Core.binOp`, `Core.unaryOp`, `Core.struct`,
  `Core.anonCtor`, `Core.tuple`, `Core.list`, `Core.have`, `Core.letRec`, `Core.by`,
  `Tactic.rfl`, `Tactic.trivial`, `Tactic.exact`, `Tactic.assumption`, `Tactic.done`).

100% pure, total, first-order; zero `Ix.Frontend.Elab.*`, zero `Lean.*`, zero `partial`/`unsafe`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.LeanToPreIxon

open IxOS.PreIxon
open Ix.Frontend
open Ix.Frontend.Parser

/-! ## 1. Pure Helpers -/

private def lookupLocal : List String → String → Nat → Option Nat
  | [], _, _ => none
  | nm :: rest, target, idx =>
    if nm == target then some idx else lookupLocal rest target (idx + 1)

private def isCorePreludeCtor (nm : Ix.Name) : Bool :=
  let s := Name.toStringTotal nm
  s == "Nat.zero" || s == "Nat.succ" ||
  s == "Bool.true" || s == "Bool.false" || s == "true" || s == "false" ||
  s == "List.nil" || s == "List.cons" ||
  s == "Option.none" || s == "Option.some" ||
  s == "Prod.mk" || s == "Unit.unit" || s == "PUnit.unit" ||
  s == "True.intro" || s == "And.intro" ||
  s == "Or.inl" || s == "Or.inr" ||
  s == "Eq.refl" || s == "Iff.intro" ||
  s == "Sigma.mk" || s == "Subtype.mk" ||
  s == "Sum.inl" || s == "Sum.inr" ||
  s == "Except.ok" || s == "Except.error"

private def isCorePreludeSymbol (nm : Ix.Name) : Bool :=
  isCorePreludeCtor nm ||
  let s := Name.toStringTotal nm
  s == "Nat" || s == "Bool" || s == "List" || s == "Option" || s == "Prod" ||
  s == "Unit" || s == "PUnit" || s == "Empty" || s == "False" || s == "True" ||
  s == "And" || s == "Or" || s == "Not" || s == "Eq" || s == "Ne" || s == "Iff" ||
  s == "Nat.pred" || s == "Nat.add" || s == "Nat.sub" || s == "Nat.mul" ||
  s == "Nat.div" || s == "Nat.mod" || s == "Nat.pow" || s == "Nat.beq" || s == "Nat.ble" ||
  s == "Bool.not" || s == "Bool.and" || s == "Bool.or" ||
  s == "Char" || s == "Char.ofNat" || s == "String" ||
  s == "Decidable" || s == "ite" || s == "dite"

private def resolveOpenCorePrelude : List OpenDecl → Ix.Name → Option Ix.Name
  | [], _ => none
  | .simple ns only :: rest, rawId =>
    if !only.isEmpty && !only.contains rawId then
      resolveOpenCorePrelude rest rawId
    else
      let cand := Name.append ns rawId
      if isCorePreludeSymbol cand then some cand
      else resolveOpenCorePrelude rest rawId
  | .explicit aliasNm declNm :: rest, rawId =>
    if rawId == aliasNm then some declNm else resolveOpenCorePrelude rest rawId

private def resolveGlobalName (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (rawId : Ix.Name) : Ix.Name :=
  let r0 := resolveIdentInScopeMap scope modIdx NameMap.empty rawId
  if r0 != rawId || modIdx.containsSymbol r0 then r0
  else
    match resolveOpenCorePrelude scope.openDecls rawId with
    | some cand => cand
    | none => r0

private def isDottedName : Ix.Name → Bool
  | .str (.str ..) _ _ => true
  | .str (.num ..) _ _ => true
  | _ => false

private def normalizeCtorName (nm : Ix.Name) : String :=
  let s := Name.toStringTotal nm
  if s == "true" then "Bool.true"
  else if s == "false" then "Bool.false"
  else s

private def flattenAppStx : Nat → Stx → List Stx → Stx × List Stx
  | 0, s, acc => (s, acc)
  | fuel + 1, s, acc =>
    if Syntax.isOfKind s SyntaxKind.appTerm then
      flattenAppStx fuel (Syntax.getArg s 0) (Syntax.getArg s 1 :: acc)
    else
      (s, acc)

private def decodeFirstUtf8Codepoint (s : String) : Nat :=
  let bs := s.toUTF8
  if bs.size == 0 then 0
  else
    let b0 := (bs.get! 0).toNat
    if b0 < 0x80 then b0
    else if b0 < 0xE0 && bs.size >= 2 then
      ((b0 &&& 0x1F) <<< 6) ||| ((bs.get! 1).toNat &&& 0x3F)
    else if b0 < 0xF0 && bs.size >= 3 then
      ((b0 &&& 0x0F) <<< 12) ||| (((bs.get! 1).toNat &&& 0x3F) <<< 6) ||| ((bs.get! 2).toNat &&& 0x3F)
    else if bs.size >= 4 then
      ((b0 &&& 0x07) <<< 18) ||| (((bs.get! 1).toNat &&& 0x3F) <<< 12) |||
      (((bs.get! 2).toNat &&& 0x3F) <<< 6) ||| ((bs.get! 3).toNat &&& 0x3F)
    else b0

private def dedupStrings : List String → List String → List String
  | _, [] => []
  | seen, s :: rest =>
    if seen.contains s then dedupStrings seen rest
    else s :: dedupStrings (s :: seen) rest

private def mapNamesToStrings : List Ix.Name → List String
  | [] => []
  | nm :: rest => Name.toStringTotal nm :: mapNamesToStrings rest

private def extractModifiersAndAttrs (modStx : Stx) : List String :=
  let rec go : Stx → List String
    | .scons (.atom _ val) rest => Sym.toString val :: go rest
    | .scons (.ident _ _ idF) rest => Name.toStringTotal (FName.toIxName idF) :: go rest
    | .scons _ rest => go rest
    | _ => []
  match modStx with
  | .node _ _ args => go args
  | _ => []

private def extractDerivingAttrs (derivNode : Stx) : List String :=
  let rec go : List Stx → List String
    | [] => []
    | a :: rest =>
      let id := Syntax.getId a
      if Name.isAnonymous id then go rest
      else ("deriving:" ++ Name.toStringTotal id) :: go rest
  go (Syntax.getArgs derivNode).toList

private def extractExtendsAttrs (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (extNode : Stx) : List String :=
  let rec go : List Stx → List String
    | [] => []
    | p :: rest =>
      let id := Syntax.getId p
      if Name.isAnonymous id then go rest
      else
        let resolved := resolveGlobalName scope modIdx id
        ("extends:" ++ Name.toStringTotal resolved) :: go rest
  go (Syntax.getArgs extNode).toList

private def stxMentionsName (nm : String) : Stx → Bool
  | .ident _ _ idF => Name.toStringTotal (FName.toIxName idF) == nm
  | .node _ _ as   => stxMentionsName nm as
  | .scons h t     => if stxMentionsName nm h then true else stxMentionsName nm t
  | _              => false

/-! ## 2. Universe Levels -/

private def addPreLevelSucc : Nat → PreLevel → PreLevel
  | 0, acc => acc
  | k + 1, acc => addPreLevelSucc k (.succ acc)

private def foldPreLevelMax : List PreLevel → PreLevel → PreLevel
  | [], acc => acc
  | l :: rest, acc => foldPreLevelMax rest (.max acc l)

private def foldPreLevelIMaxRev : List PreLevel → PreLevel → PreLevel
  | [], acc => acc
  | l :: rest, acc => foldPreLevelIMaxRev rest (.imax l acc)

private def lowerLevelListAux (lowerOne : Stx → Except String PreLevel) :
    List Stx → List PreLevel → Except String (List PreLevel)
  | [], rev => .ok rev.reverse
  | s :: rest, rev =>
    match lowerOne s with
    | .error e => .error e
    | .ok l => lowerLevelListAux lowerOne rest (l :: rev)

def lowerLevel : Nat → Stx → Except String PreLevel
  | 0, _ => .error "lean-to-preixon: universe level fuel exhausted"
  | fuel + 1, stx =>
    match stx with
    | .ident _ _ idF =>
      let id := FName.toIxName idF
      let s := Name.toStringTotal id
      if Name.isAnonymous id || s == "_" then .ok .hole
      else .ok (.param s)
    | .node _ kindF args =>
      let kind := FName.toIxName kindF
      if kind == SyntaxKind.levelLit then
        let numStr := Syntax.getAtomVal (args.getD 0 .missing)
        let n := (parseNatLiteral numStr).getD 0
        .ok (addPreLevelSucc n .zero)
      else if kind == SyntaxKind.levelAdd then
        match lowerLevel fuel (args.getD 0 .missing) with
        | .error e => .error e
        | .ok base =>
          let numStr := Syntax.getAtomVal (Syntax.getArg (args.getD 2 .missing) 0)
          let offset := (parseNatLiteral numStr).getD 0
          .ok (addPreLevelSucc offset base)
      else if kind == SyntaxKind.levelMax then
        let children := (Syntax.getArgs (args.getD 1 .missing)).toList
        match lowerLevelListAux (lowerLevel fuel) children [] with
        | .error e => .error e
        | .ok [] => .ok .zero
        | .ok (u :: us) => .ok (foldPreLevelMax us u)
      else if kind == SyntaxKind.levelIMax then
        let children := (Syntax.getArgs (args.getD 1 .missing)).toList
        match lowerLevelListAux (lowerLevel fuel) children [] with
        | .error e => .error e
        | .ok [] => .ok .zero
        | .ok [u] => .ok u
        | .ok (u :: us) =>
          match (u :: us).reverse with
          | last :: initRev => .ok (foldPreLevelIMaxRev initRev last)
          | [] => .ok .zero
      else
        .error "lean-to-preixon: unsupported universe level node"
    | _ => .error "lean-to-preixon: expected universe level"

private def lowerLevelList (fuel : Nat) (stxs : List Stx) : Except String (List PreLevel) :=
  lowerLevelListAux (lowerLevel fuel) stxs []

/-! ## 3. Raw Binder Decoding (No `Elab` Dependency) -/

private structure RawBinderItem where
  name   : String
  info   : BinderInfo
  tyStx? : Option Stx
  deriving Inhabited

private def decodeRawBinderIds (bi : BinderInfo) (tyStx? : Option Stx) :
    List Stx → List RawBinderItem → List RawBinderItem
  | [], rev => rev
  | idStx :: rest, rev =>
    let nm :=
      if Syntax.getAtomVal idStx == "_" then ""
      else
        let id := Syntax.getId idStx
        if Name.isAnonymous id then "" else Name.toStringTotal id
    decodeRawBinderIds bi tyStx? rest ({ name := nm, info := bi, tyStx? } :: rev)

private def decodeRawBinderNode (bStx : Stx) (revAcc : List RawBinderItem) : List RawBinderItem :=
  let k := Syntax.getKind bStx
  let bi : BinderInfo :=
    if k == SyntaxKind.implicitBinder then .implicit
    else if k == SyntaxKind.strictImplicitBinder then .strictImplicit
    else if k == SyntaxKind.instBinder then .instImplicit
    else .default
  if k == SyntaxKind.explicitBinder || k == SyntaxKind.implicitBinder ||
     k == SyntaxKind.strictImplicitBinder || k == SyntaxKind.instBinder then
    let idsNode := Syntax.getArg bStx 1
    let tyNode  := Syntax.getArg bStx 3
    let tyStx? := if Syntax.isNone tyNode || Syntax.isMissing tyNode then none else some tyNode
    let ids := (Syntax.getArgs idsNode).toList
    if ids.isEmpty then { name := "", info := bi, tyStx? } :: revAcc
    else decodeRawBinderIds bi tyStx? ids revAcc
  else
    let nm :=
      if Syntax.getAtomVal bStx == "_" then ""
      else
        let id := Syntax.getId bStx
        if Name.isAnonymous id then "" else Name.toStringTotal id
    { name := nm, info := .default, tyStx? := none } :: revAcc

private def decodeRawBinderNodes : List Stx → List RawBinderItem → List RawBinderItem
  | [], rev => rev.reverse
  | b :: rest, rev => decodeRawBinderNodes rest (decodeRawBinderNode b rev)

private def decodeStructFieldNodes : List Stx → List RawBinderItem → List RawBinderItem
  | [], rev => rev.reverse
  | item :: rest, rev =>
    if Syntax.isOfKind item SyntaxKind.fieldDecl then
      let firstAtom := Syntax.getAtomVal (Syntax.getArg item 0)
      let (isBrack, bi) : Bool × BinderInfo :=
        if firstAtom == "(" then (true, .default)
        else if firstAtom == "{" then (true, .implicit)
        else (false, .default)
      let idsNode := if isBrack then Syntax.getArg item 2 else Syntax.getArg item 1
      let tyNode  := if isBrack then Syntax.getArg item 5 else Syntax.getArg item 4
      let tyStx?  := if Syntax.isNone tyNode || Syntax.isMissing tyNode then none else some tyNode
      decodeStructFieldNodes rest (decodeRawBinderIds bi tyStx? (Syntax.getArgs idsNode).toList rev)
    else
      decodeStructFieldNodes rest rev

/-! ## 4. First-Order Term Lowering (`Stx → PreExpr`) -/

private structure LowerCtx where
  scope      : ScopeSnapshot
  modIdx     : ModuleIndex
  macroRules : List MacroRule
  deriving Inhabited

private abbrev LowerTermFn := List String → Stx → Except String PreExpr

private def lowerRawBindersGo (lowerTerm : LowerTermFn) :
    List String → List RawBinderItem → List PreBinder → Except String (List PreBinder × List String)
  | locals, [], rev => .ok (rev.reverse, locals)
  | locals, item :: rest, rev =>
    let tyRes : Except String (Option PreExpr) :=
      match item.tyStx? with
      | none => .ok none
      | some tyStx =>
        match lowerTerm locals tyStx with
        | .error e => .error e
        | .ok tyPre => .ok (some tyPre)
    match tyRes with
    | .error e => .error e
    | .ok tyPre? =>
      let b := PreBinder.mk item.name item.info tyPre?
      let locals' := (if item.name.isEmpty then "_" else item.name) :: locals
      lowerRawBindersGo lowerTerm locals' rest (b :: rev)

private def lowerExprListGo (lowerTerm : LowerTermFn) (locals : List String) :
    List Stx → List PreExpr → Except String (List PreExpr)
  | [], rev => .ok rev.reverse
  | s :: rest, rev =>
    match lowerTerm locals s with
    | .error e => .error e
    | .ok e => lowerExprListGo lowerTerm locals rest (e :: rev)

private def exprsToFormArgs : List PreExpr → List FormArg
  | [] => []
  | e :: rest => .expr e :: exprsToFormArgs rest

private def exprsToPreArgs : List PreExpr → List PreArg
  | [] => []
  | e :: rest => .mk .explicit e :: exprsToPreArgs rest

private def applyProjChain (base : PreExpr) : List String → PreExpr
  | [] => base
  | f :: rest => applyProjChain (.proj base (.named f)) rest

private def lowerIdentExpr (ctx : LowerCtx) (locals : List String)
    (idStx : Stx) (univs : List PreLevel) : PreExpr :=
  let rawId := Syntax.getId idStx
  let rawStr := Name.toStringTotal rawId
  if univs.isEmpty then
    match lookupLocal locals rawStr 0 with
    | some idx => .var idx
    | none =>
      match Name.components rawId with
      | root :: rest@(_ :: _) =>
        match lookupLocal locals root 0 with
        | some idx => applyProjChain (.var idx) rest
        | none =>
          let resolved := resolveGlobalName ctx.scope ctx.modIdx rawId
          .ref (.name (Name.toStringTotal resolved)) []
      | _ =>
        let resolved := resolveGlobalName ctx.scope ctx.modIdx rawId
        .ref (.name (Name.toStringTotal resolved)) []
  else
    let resolved := resolveGlobalName ctx.scope ctx.modIdx rawId
    .ref (.name (Name.toStringTotal resolved)) univs

private def extractPatVarBinders : List Stx → List String → List PreBinder → List PreBinder × List String
  | [], locals, rev => (rev.reverse, locals)
  | a :: rest, locals, rev =>
    let nm :=
      if Syntax.isOfKind a SyntaxKind.holeTerm || Syntax.getAtomVal a == "_" then ""
      else
        let id := Syntax.getId a
        if Name.isAnonymous id then "" else Name.toStringTotal id
    let locals' := (if nm.isEmpty then "_" else nm) :: locals
    extractPatVarBinders rest locals' (PreBinder.mk nm .default none :: rev)

private def lowerMatchAltGo (ctx : LowerCtx) (lowerTerm : LowerTermFn)
    (locals : List String) (altStx : Stx) : Except String FormArg :=
  let pats := (Syntax.getArgs (Syntax.getArg altStx 1)).toList
  let rhsStx := Syntax.getArg altStx 3
  let pat0 := pats.headD .missing
  if Syntax.isOfKind pat0 SyntaxKind.anonCtor then
    let pElems := (Syntax.getArgs (Syntax.getArg pat0 1)).toList
    let (binders, locals') := extractPatVarBinders pElems locals []
    match lowerTerm locals' rhsStx with
    | .error e => .error e
    | .ok rhsPre => .ok (.kv "anon" (.bind binders (.expr rhsPre)))
  else if Syntax.isOfKind pat0 SyntaxKind.holeTerm || Syntax.getAtomVal pat0 == "_" then
    match lowerTerm locals rhsStx with
    | .error e => .error e
    | .ok rhsPre => .ok (.kv "wild" (.expr rhsPre))
  else if Syntax.isOfKind pat0 SyntaxKind.numLit then
    let numStr := Syntax.getAtomVal (Syntax.getArg pat0 0)
    match parseNatLiteral numStr with
    | some 0 =>
      match lowerTerm locals rhsStx with
      | .error e => .error e
      | .ok rhsPre => .ok (.kv "ctor" (.seq [.tag "Nat.zero", .bind [] (.expr rhsPre)]))
    | _ => .error s!"lean-to-preixon: unsupported numeric literal pattern '{numStr}'"
  else
    let (headStx, argStxs) := flattenAppStx 128 pat0 []
    match headStx with
    | .atom _ valSym =>
      let s := Sym.toString valSym
      if s == "true" || s == "false" then
        let ctorNm := if s == "true" then "Bool.true" else "Bool.false"
        match lowerTerm locals rhsStx with
        | .error e => .error e
        | .ok rhsPre => .ok (.kv "ctor" (.seq [.tag ctorNm, .bind [] (.expr rhsPre)]))
      else
        .error s!"lean-to-preixon: unsupported atom pattern '{s}'"
    | .ident _ _ idF =>
      let rawId := FName.toIxName idF
      let resolved := resolveGlobalName ctx.scope ctx.modIdx rawId
      let isCtor :=
        !argStxs.isEmpty ||
        ctx.modIdx.isModuleCtor resolved ||
        isCorePreludeCtor resolved ||
        isDottedName resolved
      if isCtor then
        let (binders, locals') := extractPatVarBinders argStxs locals []
        match lowerTerm locals' rhsStx with
        | .error e => .error e
        | .ok rhsPre =>
          .ok (.kv "ctor" (.seq [.tag (normalizeCtorName resolved), .bind binders (.expr rhsPre)]))
      else
        let vNm := Name.toStringTotal rawId
        let locals' := (if vNm.isEmpty then "_" else vNm) :: locals
        match lowerTerm locals' rhsStx with
        | .error e => .error e
        | .ok rhsPre =>
          .ok (.kv "var" (.bind [PreBinder.mk vNm .default none] (.expr rhsPre)))
    | _ => .error "lean-to-preixon: unsupported match pattern syntax"

private def lowerMatchAltsGo (ctx : LowerCtx) (lowerTerm : LowerTermFn)
    (locals : List String) : List Stx → List FormArg → Except String (List FormArg)
  | [], rev => .ok rev.reverse
  | alt :: rest, rev =>
    match lowerMatchAltGo ctx lowerTerm locals alt with
    | .error e => .error e
    | .ok fa => lowerMatchAltsGo ctx lowerTerm locals rest (fa :: rev)

private def lowerStructAssignsGo (lowerTerm : LowerTermFn) (locals : List String) :
    List Stx → List FormArg → Except String (List FormArg)
  | [], rev => .ok rev.reverse
  | assignStx :: rest, rev =>
    let fName := Name.toStringTotal (Syntax.getId (Syntax.getArg assignStx 0))
    let vStx := Syntax.getArg assignStx 2
    match lowerTerm locals vStx with
    | .error e => .error e
    | .ok vPre => lowerStructAssignsGo lowerTerm locals rest (.kv fName (.expr vPre) :: rev)

private def lowerTacticStepGo (lowerTerm : LowerTermFn) (locals : List String)
    (tacStx : Stx) : Except String FormArg :=
  let k := Syntax.getKind tacStx
  if k == SyntaxKind.tacticRfl then
    .ok (.expr (.form (.name "Tactic.rfl") []))
  else if k == SyntaxKind.tacticTrivial then
    .ok (.expr (.form (.name "Tactic.trivial") []))
  else if k == SyntaxKind.tacticAssumption then
    .ok (.expr (.form (.name "Tactic.assumption") []))
  else if k == SyntaxKind.tacticDone then
    .ok (.expr (.form (.name "Tactic.done") []))
  else if k == SyntaxKind.tacticExact then
    match lowerTerm locals (Syntax.getArg tacStx 1) with
    | .error e => .error e
    | .ok ePre => .ok (.expr (.form (.name "Tactic.exact") [.expr ePre]))
  else
    .error s!"lean-to-preixon: unsupported tactic '{Name.toStringTotal k}'"

private def lowerTacticListGo (lowerTerm : LowerTermFn) (locals : List String) :
    List Stx → List FormArg → Except String (List FormArg)
  | [], rev => .ok rev.reverse
  | t :: rest, rev =>
    match lowerTacticStepGo lowerTerm locals t with
    | .error e => .error e
    | .ok fa => lowerTacticListGo lowerTerm locals rest (fa :: rev)

private def findPatternTargetIdx (binders : List PreBinder) (altsStx : Stx) : Option Nat :=
  -- `binders` are ordered outermost..innermost; in `locals` the last binder has index 0.
  let total := binders.length
  let rec go (pos : Nat) : List PreBinder → Option Nat
    | [] => if total > 0 then some 0 else none
    | b :: rest =>
      if b.info == .default && !b.name.isEmpty && !stxMentionsName b.name altsStx then
        some (total - 1 - pos)
      else
        go (pos + 1) rest
  go 0 binders

private def lowerExplicitInner (ctx : LowerCtx) (fuel : Nat) (locals : List String)
    (args : Stx) : Except String (Bool × PreExpr) :=
  let isAt := Syntax.getAtomVal (args.getD 0 .missing) == "@"
  let idStx := if isAt then args.getD 1 .missing else args.getD 0 .missing
  let univsNode := if isAt then args.getD 2 .missing else args.getD 1 .missing
  let lvlsRes : Except String (List PreLevel) :=
    if Syntax.isNone univsNode || Syntax.isMissing univsNode then .ok []
    else lowerLevelList fuel (Syntax.getArgs univsNode).toList
  match lvlsRes with
  | .error e => .error e
  | .ok lvls => .ok (isAt, lowerIdentExpr ctx locals idStx lvls)

def lowerTermGo (ctx : LowerCtx) : Nat → List String → Stx → Except String PreExpr
  | 0, _, _ => .error "lean-to-preixon: term lowering fuel exhausted"
  | fuel + 1, locals, stx0 =>
    let lowerRec : LowerTermFn := lowerTermGo ctx fuel
    let stx := if ctx.macroRules.isEmpty then stx0 else expandTopMacroPure 16 ctx.macroRules stx0
    match stx with
    | .missing | .snil | .scons .. =>
      .error "lean-to-preixon: missing syntax node in term"
    | .ident .. =>
      .ok (lowerIdentExpr ctx locals stx [])
    | .atom _ valSym =>
      let val := Sym.toString valSym
      if val == "true" then .ok (.ref (.name "Bool.true") [])
      else if val == "false" then .ok (.ref (.name "Bool.false") [])
      else .error s!"lean-to-preixon: unexpected atom '{val}' in term"
    | .node _ kindF args =>
      let kind := FName.toIxName kindF
      if kind == SyntaxKind.holeTerm then
        .ok (.hole none)
      else if kind == SyntaxKind.propTerm then
        .ok (.sort .zero)
      else if kind == SyntaxKind.typeTerm then
        let argNode := args.getD 1 .missing
        let lvlRes : Except String PreLevel :=
          if Syntax.isNone argNode || Syntax.isMissing argNode then .ok .zero
          else if Syntax.isOfKind argNode SyntaxKind.nullKind then
            match Syntax.getOptional? argNode with
            | some lStx => lowerLevel fuel lStx
            | none => .ok .zero
          else lowerLevel fuel argNode
        match lvlRes with
        | .error e => .error e
        | .ok lvl => .ok (.sort (.succ lvl))
      else if kind == SyntaxKind.sortTerm then
        let optNode := args.getD 1 .missing
        let lvlRes : Except String PreLevel :=
          match Syntax.getOptional? optNode with
          | some lStx => lowerLevel fuel lStx
          | none => .ok .zero
        match lvlRes with
        | .error e => .error e
        | .ok lvl => .ok (.sort lvl)
      else if kind == SyntaxKind.numLit then
        let numStr := Syntax.getAtomVal (args.getD 0 .missing)
        .ok (.lit (.nat ((parseNatLiteral numStr).getD 0)))
      else if kind == SyntaxKind.strLit then
        .ok (.lit (.str (Syntax.getAtomVal (args.getD 0 .missing))))
      else if kind == SyntaxKind.charLit then
        let chStr := Syntax.getAtomVal (args.getD 0 .missing)
        .ok (.lit (.char (UInt32.ofNat (decodeFirstUtf8Codepoint chStr))))
      else if kind == SyntaxKind.hashRef then
        let hexStr := Syntax.getAtomVal (args.getD 0 .missing)
        .ok (.ref (.name ("#" ++ hexStr)) [])
      else if kind == SyntaxKind.explicitTerm then
        match lowerExplicitInner ctx fuel locals args with
        | .error e => .error e
        | .ok (true, base) => .ok (.app true base [])
        | .ok (false, base) => .ok base
      else if kind == SyntaxKind.typeAscription then
        match lowerRec locals (args.getD 1 .missing) with
        | .error e => .error e
        | .ok ePre =>
          match lowerRec locals (args.getD 4 .missing) with
          | .error e => .error e
          | .ok tyPre => .ok (.ann ePre tyPre)
      else if kind == SyntaxKind.arrowTerm then
        match lowerRec locals (args.getD 0 .missing) with
        | .error e => .error e
        | .ok domPre =>
          -- Push anonymous binder for the domain so de Bruijn indices in codomain stay exact.
          match lowerRec ("_" :: locals) (args.getD 3 .missing) with
          | .error e => .error e
          | .ok codPre => .ok (.pi [.mk "" .default (some domPre)] codPre)
      else if kind == SyntaxKind.forallTerm then
        let isKw := match args[0]? with
          | some (.atom _ kw) => Sym.beq kw (s% "forall") || Sym.beq kw (s% "∀")
          | _ => false
        let bindersNode := if isKw then args.getD 1 .missing else args.getD 0 .missing
        let bodyStx     := if isKw then args.getD 4 .missing else args.getD 3 .missing
        let rawItems := decodeRawBinderNodes (Syntax.getArgs bindersNode).toList []
        match lowerRawBindersGo lowerRec locals rawItems [] with
        | .error e => .error e
        | .ok (bs, locals') =>
          match lowerRec locals' bodyStx with
          | .error e => .error e
          | .ok bodyPre => .ok (.pi bs bodyPre)
      else if kind == SyntaxKind.funTerm then
        let bindersNode := args.getD 1 .missing
        let bodyStx     := args.getD 3 .missing
        let rawItems := decodeRawBinderNodes (Syntax.getArgs bindersNode).toList []
        match lowerRawBindersGo lowerRec locals rawItems [] with
        | .error e => .error e
        | .ok (bs, locals') =>
          match lowerRec locals' bodyStx with
          | .error e => .error e
          | .ok bodyPre => .ok (.lam bs bodyPre)
      else if kind == SyntaxKind.letTerm || kind == SyntaxKind.letBorrowTerm then
        let isBorrow    := kind == SyntaxKind.letBorrowTerm
        let idStx       := if isBorrow then args.getD 3 .missing else args.getD 2 .missing
        let bindersNode := if isBorrow then args.getD 4 .missing else args.getD 3 .missing
        let optTyNode   := if isBorrow then args.getD 5 .missing else args.getD 4 .missing
        let valStx      := if isBorrow then args.getD 7 .missing else args.getD 6 .missing
        let bodyStx     := if isBorrow then args.getD 9 .missing else args.getD 8 .missing
        let letNm :=
          let id := Syntax.getId idStx
          if Name.isAnonymous id then "x" else Name.toStringTotal id
        let optTyStx? :=
          if Syntax.getNumArgs optTyNode >= 3 then some (Syntax.getArg optTyNode 2) else none
        let rawParams := decodeRawBinderNodes (Syntax.getArgs bindersNode).toList []
        match lowerRawBindersGo lowerRec locals rawParams [] with
        | .error e => .error e
        | .ok (paramBs, localsP) =>
          let tyRes : Except String (Option PreExpr) :=
            match optTyStx? with
            | none => .ok none
            | some ts =>
              match lowerRec localsP ts with
              | .error e => .error e
              | .ok tp => .ok (some (if paramBs.isEmpty then tp else .pi paramBs tp))
          match tyRes with
          | .error e => .error e
          | .ok letTy? =>
            match lowerRec localsP valStx with
            | .error e => .error e
            | .ok vPre =>
              let letVal := if paramBs.isEmpty then vPre else .lam paramBs vPre
              match lowerRec (letNm :: locals) bodyStx with
              | .error e => .error e
              | .ok bodyPre => .ok (.letE (.mk letNm .default letTy?) letVal bodyPre)
      else if kind == SyntaxKind.letRecTerm then
        let idStx       := args.getD 3 .missing
        let bindersNode := args.getD 4 .missing
        let optTyNode   := args.getD 5 .missing
        let valStx      := args.getD 7 .missing
        let bodyStx     := args.getD 9 .missing
        let letNm :=
          let id := Syntax.getId idStx
          if Name.isAnonymous id then "recFn" else Name.toStringTotal id
        let optTyStx? :=
          if Syntax.getNumArgs optTyNode >= 3 then some (Syntax.getArg optTyNode 2) else none
        let rawParams := decodeRawBinderNodes (Syntax.getArgs bindersNode).toList []
        let localsWithRec := letNm :: locals
        match lowerRawBindersGo lowerRec localsWithRec rawParams [] with
        | .error e => .error e
        | .ok (paramBs, localsP) =>
          let tyArgRes : Except String FormArg :=
            match optTyStx? with
            | none => .ok (.seq [])
            | some ts =>
              match lowerRec localsP ts with
              | .error e => .error e
              | .ok tp => .ok (.seq [.expr tp])
          match tyArgRes with
          | .error e => .error e
          | .ok tyArg =>
            let valRes : Except String PreExpr :=
              if Syntax.isOfKind valStx SyntaxKind.nullKind then
                match findPatternTargetIdx paramBs valStx with
                | none => .error "lean-to-preixon: pattern-matching 'let rec' needs a parameter"
                | some tIdx =>
                  match lowerMatchAltsGo ctx lowerRec localsP (Syntax.getArgs valStx).toList [] with
                  | .error e => .error e
                  | .ok altsPre =>
                    .ok (.form (.name "Core.match") [.seq [.expr (.var tIdx)], .seq altsPre])
              else lowerRec localsP valStx
            match valRes with
            | .error e => .error e
            | .ok vPre =>
              match lowerRec localsWithRec bodyStx with
              | .error e => .error e
              | .ok bodyPre =>
                .ok (.form (.name "Core.letRec")
                  [.bind [.mk letNm .default none]
                    (.seq [.bind paramBs (.seq [tyArg, .expr vPre]), .expr bodyPre])])
      else if kind == SyntaxKind.haveTerm then
        let idStx     := args.getD 1 .missing
        let optTyNode := args.getD 2 .missing
        let valStx    := args.getD 4 .missing
        let bodyStx   := args.getD 6 .missing
        let hNm :=
          let id := Syntax.getId idStx
          if Name.isAnonymous id then "h" else Name.toStringTotal id
        let tyArgRes : Except String FormArg :=
          if Syntax.getNumArgs optTyNode >= 2 then
            match lowerRec locals (Syntax.getArg optTyNode 1) with
            | .error e => .error e
            | .ok tp => .ok (.seq [.expr tp])
          else .ok (.seq [])
        match tyArgRes with
        | .error e => .error e
        | .ok tyArg =>
          match lowerRec locals valStx with
          | .error e => .error e
          | .ok vPre =>
            match lowerRec (hNm :: locals) bodyStx with
            | .error e => .error e
            | .ok bodyPre =>
              .ok (.form (.name "Core.have") [tyArg, .expr vPre, .bind [.mk hNm .default none] (.expr bodyPre)])
      else if kind == SyntaxKind.binOpTerm then
        let lhsStx := args.getD 0 .missing
        let opSym  := Syntax.getAtomVal (args.getD 1 .missing)
        let rhsStx := args.getD 2 .missing
        match lowerRec locals lhsStx with
        | .error e => .error e
        | .ok lhsPre =>
          match lowerRec locals rhsStx with
          | .error e => .error e
          | .ok rhsPre =>
            if opSym == "|>" then
              .ok (.app false rhsPre [.mk .explicit lhsPre])
            else if opSym == "<|" then
              .ok (.app false lhsPre [.mk .explicit rhsPre])
            else
              .ok (.form (.name "Core.binOp") [.tag opSym, .expr lhsPre, .expr rhsPre])
      else if kind == SyntaxKind.unaryOpTerm then
        let opSym := Syntax.getAtomVal (args.getD 0 .missing)
        match lowerRec locals (args.getD 1 .missing) with
        | .error e => .error e
        | .ok argPre => .ok (.form (.name "Core.unaryOp") [.tag opSym, .expr argPre])
      else if kind == SyntaxKind.projTerm then
        match lowerRec locals (args.getD 0 .missing) with
        | .error e => .error e
        | .ok basePre =>
          let fieldStx := args.getD 2 .missing
          if Syntax.isOfKind fieldStx SyntaxKind.numLit then
            let rawIdx := (parseNatLiteral (Syntax.getAtomVal (Syntax.getArg fieldStx 0))).getD 0
            let idx := if rawIdx > 0 then rawIdx - 1 else 0
            .ok (.proj basePre (.idx idx))
          else
            .ok (.proj basePre (.named (Name.toStringTotal (Syntax.getId fieldStx))))
      else if kind == SyntaxKind.ifTerm then
        let isDep := args.size == 8
        if isDep then
          let hNm :=
            let id := Syntax.getId (args.getD 1 .missing)
            if Name.isAnonymous id then "h" else Name.toStringTotal id
          match lowerRec locals (args.getD 3 .missing) with
          | .error e => .error e
          | .ok cPre =>
            match lowerRec (hNm :: locals) (args.getD 5 .missing) with
            | .error e => .error e
            | .ok tPre =>
              match lowerRec (hNm :: locals) (args.getD 7 .missing) with
              | .error e => .error e
              | .ok ePre =>
                .ok (.form (.name "Core.dite")
                  [.expr cPre, .bind [.mk hNm .default none] (.expr tPre),
                   .bind [.mk hNm .default none] (.expr ePre)])
        else
          match lowerRec locals (args.getD 2 .missing) with
          | .error e => .error e
          | .ok cPre =>
            match lowerRec locals (args.getD 4 .missing) with
            | .error e => .error e
            | .ok tPre =>
              match lowerRec locals (args.getD 6 .missing) with
              | .error e => .error e
              | .ok ePre => .ok (.form (.name "Core.if") [.expr cPre, .expr tPre, .expr ePre])
      else if kind == SyntaxKind.matchTerm then
        let discrs := (Syntax.getArgs (args.getD 1 .missing)).toList
        let alts   := (Syntax.getArgs (args.getD 3 .missing)).toList
        match lowerExprListGo lowerRec locals discrs [] with
        | .error e => .error e
        | .ok discrsPre =>
          match lowerMatchAltsGo ctx lowerRec locals alts [] with
          | .error e => .error e
          | .ok altsPre =>
            .ok (.form (.name "Core.match") [.seq (exprsToFormArgs discrsPre), .seq altsPre])
      else if kind == SyntaxKind.structInst then
        let withNode    := args.getD 1 .missing
        let assignsNode := args.getD 2 .missing
        let baseArgRes : Except String FormArg :=
          if Syntax.isNone withNode || Syntax.isMissing withNode then .ok (.seq [])
          else
            let bStx := if Syntax.isOfKind withNode SyntaxKind.nullKind then Syntax.getArg withNode 0 else withNode
            match lowerRec locals bStx with
            | .error e => .error e
            | .ok bPre => .ok (.seq [.expr bPre])
        match baseArgRes with
        | .error e => .error e
        | .ok baseArg =>
          match lowerStructAssignsGo lowerRec locals (Syntax.getArgs assignsNode).toList [] with
          | .error e => .error e
          | .ok assignsPre => .ok (.form (.name "Core.struct") [baseArg, .seq assignsPre])
      else if kind == SyntaxKind.anonCtor then
        let elems := (Syntax.getArgs (args.getD 1 .missing)).toList
        match lowerExprListGo lowerRec locals elems [] with
        | .error e => .error e
        | .ok elemsPre => .ok (.form (.name "Core.anonCtor") [.seq (exprsToFormArgs elemsPre)])
      else if kind == SyntaxKind.tupleTerm then
        if args.size == 2 then
          .ok (.form (.name "Core.tuple") [.seq []])
        else
          let first := args.getD 1 .missing
          let rest  := (Syntax.getArgs (args.getD 3 .missing)).toList
          match lowerExprListGo lowerRec locals (first :: rest) [] with
          | .error e => .error e
          | .ok elemsPre => .ok (.form (.name "Core.tuple") [.seq (exprsToFormArgs elemsPre)])
      else if kind == SyntaxKind.listLit then
        let elems := (Syntax.getArgs (args.getD 1 .missing)).toList
        match lowerExprListGo lowerRec locals elems [] with
        | .error e => .error e
        | .ok elemsPre => .ok (.form (.name "Core.list") [.seq (exprsToFormArgs elemsPre)])
      else if kind == SyntaxKind.appTerm then
        let (fnStx, argStxs) := flattenAppStx 256 stx []
        let fnRes : Except String (Bool × PreExpr) :=
          if Syntax.isOfKind fnStx SyntaxKind.explicitTerm then
            match fnStx with
            | .node _ _ fArgs => lowerExplicitInner ctx fuel locals fArgs
            | _ => .error "lean-to-preixon: malformed explicitTerm"
          else
            match lowerRec locals fnStx with
            | .error e => .error e
            | .ok fnPre => .ok (false, fnPre)
        match fnRes with
        | .error e => .error e
        | .ok (isAt, fnPre) =>
          match lowerExprListGo lowerRec locals argStxs [] with
          | .error e => .error e
          | .ok argsPre => .ok (.app isAt fnPre (exprsToPreArgs argsPre))
      else if kind == SyntaxKind.byTactic then
        let tacSeq := args.getD 1 .missing
        let tk := Syntax.getKind tacSeq
        let tacList :=
          if tk == SyntaxKind.tacticSeq || tk == SyntaxKind.nullKind then
            (Syntax.getArgs tacSeq).toList
          else [tacSeq]
        match lowerTacticListGo lowerRec locals tacList [] with
        | .error e => .error e
        | .ok tacsPre => .ok (.form (.name "Core.by") [.seq tacsPre])
      else
        .error s!"lean-to-preixon: unsupported syntax node '{Name.toStringTotal kind}'"

/-! ## 5. Top-Level Declaration & Module Lowering -/

private def lowerInstanceWhereFields (lowerTerm : LowerTermFn) (locals : List String) :
    List Stx → List FormArg → Except String (List FormArg)
  | [], rev => .ok rev.reverse
  | fa :: rest, rev =>
    let fName := Name.toStringTotal (Syntax.getId (Syntax.getArg fa 0))
    let fBinders := decodeRawBinderNodes (Syntax.getArgs (Syntax.getArg fa 1)).toList []
    let fRhs := Syntax.getArg fa 3
    match lowerRawBindersGo lowerTerm locals fBinders [] with
    | .error e => .error e
    | .ok (bs, locals') =>
      match lowerTerm locals' fRhs with
      | .error e => .error e
      | .ok rhsPre =>
        let valPre := if bs.isEmpty then rhsPre else .lam bs rhsPre
        lowerInstanceWhereFields lowerTerm locals rest (.kv fName (.expr valPre) :: rev)

private def lowerCtorDecls (lowerTerm : LowerTermFn) (paramLocals : List String) :
    List Stx → List PreCtor → Except String (List PreCtor)
  | [], rev => .ok rev.reverse
  | ctorStx :: rest, rev =>
    let cName := Name.toStringTotal (Syntax.getId (Syntax.getArg ctorStx 1))
    let rawCBinders := decodeRawBinderNodes (Syntax.getArgs (Syntax.getArg ctorStx 2)).toList []
    let cOptType := Syntax.getArg ctorStx 4
    match lowerRawBindersGo lowerTerm paramLocals rawCBinders [] with
    | .error e => .error e
    | .ok (cBinders, locals') =>
      let retRes : Except String (Option PreExpr) :=
        if Syntax.isNone cOptType || Syntax.isMissing cOptType then .ok none
        else
          match lowerTerm locals' cOptType with
          | .error e => .error e
          | .ok rtPre => .ok (some rtPre)
      match retRes with
      | .error e => .error e
      | .ok retTy? =>
        lowerCtorDecls lowerTerm paramLocals rest ({ name := cName, binders := cBinders, retTy? } :: rev)

private def declKindToPreDefKind : DeclKind → PreDefKind
  | .defn => .defn
  | .abbrev => .abbrev
  | .thm => .theorem
  | .opaqueDecl => .opaque
  | .inst => .instance
  | _ => .defn

private def lowerModuleDecl (modIdx : ModuleIndex) (macroRules : List MacroRule)
    (decl : ModuleDecl) : Except String PreDecl :=
  let ctx : LowerCtx := { scope := decl.scope, modIdx, macroRules }
  let lowerTerm : LowerTermFn := lowerTermGo ctx 512
  let cmd := decl.stx
  let k := Syntax.getKind cmd
  let fullNameStr := Name.toStringTotal decl.fullName
  let univs := dedupStrings [] (mapNamesToStrings (decl.univParams ++ decl.scope.levelNames))
  let baseAttrs := extractModifiersAndAttrs (Syntax.getArg cmd 0)
  let rawVars := decodeRawBinderNodes decl.scope.varBinders.toList []
  let rawParams := decodeRawBinderNodes (Syntax.getArgs (Syntax.getArg cmd 4)).toList []
  let allRawParams := rawVars ++ rawParams
  if k == SyntaxKind.inductiveDecl || k == SyntaxKind.structureDecl || k == SyntaxKind.classDecl then
    let indKind : PreIndKind :=
      if k == SyntaxKind.inductiveDecl then .inductive
      else if k == SyntaxKind.structureDecl then .structure
      else .class
    let optTypeNode :=
      if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 6
      else Syntax.getArg cmd 7
    let derivNode :=
      if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 8
      else Syntax.getArg cmd 10
    let extAttrs :=
      if k == SyntaxKind.inductiveDecl then []
      else extractExtendsAttrs decl.scope modIdx (Syntax.getArg cmd 5)
    let attrs := baseAttrs ++ extAttrs ++ extractDerivingAttrs derivNode
    match lowerRawBindersGo lowerTerm [] allRawParams [] with
    | .error e => .error e
    | .ok (params, localsP) =>
      let retRes : Except String (Option PreExpr) :=
        if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then .ok none
        else
          match lowerTerm localsP optTypeNode with
          | .error e => .error e
          | .ok rtPre => .ok (some rtPre)
      match retRes with
      | .error e => .error e
      | .ok retTy? =>
        if k == SyntaxKind.inductiveDecl then
          let ctorStxs := (Syntax.getArgs (Syntax.getArg cmd 7)).toList
          match lowerCtorDecls lowerTerm localsP ctorStxs [] with
          | .error e => .error e
          | .ok ctors => .ok (.induct indKind fullNameStr univs params retTy? ctors attrs)
        else
          let customCtorNode := Syntax.getArg cmd 8
          let fieldsOrCtorsNode := Syntax.getArg cmd 9
          let children := (Syntax.getArgs fieldsOrCtorsNode).toList
          let isCtorStyle : Bool := match children with
            | c0 :: _ => Syntax.isOfKind c0 SyntaxKind.ctorDecl
            | [] => false
          if isCtorStyle then
            match lowerCtorDecls lowerTerm localsP children [] with
            | .error e => .error e
            | .ok ctors => .ok (.induct indKind fullNameStr univs params retTy? ctors attrs)
          else
            let ctorShort :=
              let cid := Syntax.getId customCtorNode
              if Name.isAnonymous cid then "mk" else Name.toStringTotal cid
            let rawFields := decodeStructFieldNodes children []
            match lowerRawBindersGo lowerTerm localsP rawFields [] with
            | .error e => .error e
            | .ok (fieldBs, _) =>
              let ctor : PreCtor := { name := ctorShort, binders := fieldBs, retTy? := none }
              .ok (.induct indKind fullNameStr univs params retTy? [ctor] attrs)
  else if k == SyntaxKind.axiomDecl then
    let reqTypeNode := Syntax.getArg cmd 6
    match lowerRawBindersGo lowerTerm [] allRawParams [] with
    | .error e => .error e
    | .ok (params, localsP) =>
      match lowerTerm localsP reqTypeNode with
      | .error e => .error e
      | .ok rtPre => .ok (.axio fullNameStr univs params rtPre baseAttrs)
  else
    let optTypeNode := Syntax.getArg cmd 6
    match lowerRawBindersGo lowerTerm [] allRawParams [] with
    | .error e => .error e
    | .ok (params, localsP) =>
      let retRes : Except String (Option PreExpr) :=
        if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then .ok none
        else
          match lowerTerm localsP optTypeNode with
          | .error e => .error e
          | .ok rtPre => .ok (some rtPre)
      match retRes with
      | .error e => .error e
      | .ok retTy? =>
        let bodyRes : Except String PreExpr :=
          if k == SyntaxKind.instanceDecl && Syntax.getAtomVal (Syntax.getArg cmd 7) == "where" then
            let fieldAssigns := (Syntax.getArgs (Syntax.getArg cmd 8)).toList
            match lowerInstanceWhereFields lowerTerm localsP fieldAssigns [] with
            | .error e => .error e
            | .ok assignsPre => .ok (.form (.name "Core.struct") [.seq [], .seq assignsPre])
          else if Syntax.getNumArgs cmd == 8 then
            let altsNode := Syntax.getArg cmd 7
            match findPatternTargetIdx params altsNode with
            | some tIdx =>
              match lowerMatchAltsGo ctx lowerTerm localsP (Syntax.getArgs altsNode).toList [] with
              | .error e => .error e
              | .ok altsPre =>
                .ok (.form (.name "Core.match") [.seq [.expr (.var tIdx)], .seq altsPre])
            | none =>
              -- Equation-style def with function return type and 0 explicit parameter binders:
              -- `def f : T → R | pat => rhs` lowers to `fun _x => match _x with | pat => rhs`.
              let localsLam := "_x" :: localsP
              match lowerMatchAltsGo ctx lowerTerm localsLam (Syntax.getArgs altsNode).toList [] with
              | .error e => .error e
              | .ok altsPre =>
                .ok (.lam [.mk "_x" .default none]
                  (.form (.name "Core.match") [.seq [.expr (.var 0)], .seq altsPre]))
          else
            lowerTerm localsP (Syntax.getArg cmd 8)
        match bodyRes with
        | .error e => .error e
        | .ok bodyPre =>
          .ok (.defn (declKindToPreDefKind decl.kind) fullNameStr univs params retTy? bodyPre baseAttrs)

private def collectModuleImports : List Stx → List PreRef → List PreRef
  | [], rev => rev.reverse
  | cmd :: rest, rev =>
    let k := Syntax.getKind cmd
    if k == SyntaxKind.importDecl then
      let modName := Name.toStringTotal (Syntax.getId (Syntax.getArg cmd 1))
      collectModuleImports rest (.name modName :: rev)
    else if k == SyntaxKind.hashImport then
      let hashNode := Syntax.getArg cmd 1
      let hexStr := Syntax.getAtomVal (Syntax.getArg hashNode 0)
      collectModuleImports rest (.name ("#" ++ hexStr) :: rev)
    else
      collectModuleImports rest rev

private def lowerModuleDeclsLoop (modIdx : ModuleIndex) (macroRules : List MacroRule) :
    List ModuleDecl → List PreDecl → Except String (List PreDecl)
  | [], rev => .ok rev.reverse
  | d :: rest, rev =>
    match lowerModuleDecl modIdx macroRules d with
    | .error e => .error e
    | .ok pd => lowerModuleDeclsLoop modIdx macroRules rest (pd :: rev)

/-- Lower a parsed Lean module syntax tree into a self-contained `PreIxon.PreModule`. -/
def leanStxToPreModule (moduleStx : Stx) : Except String PreModule :=
  match buildModuleIndex moduleStx with
  | .error e => .error e
  | .ok modIdx =>
    let imports := collectModuleImports (Syntax.getArgs moduleStx).toList []
    match lowerModuleDeclsLoop modIdx modIdx.macroRules.toList modIdx.decls.toList [] with
    | .error e => .error e
    | .ok decls => .ok { imports, decls }

end IxOS.SelfHost.LeanToPreIxon
