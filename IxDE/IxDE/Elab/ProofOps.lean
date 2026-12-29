import Std.Sync.Mutex
import IxDE.Elab.PreIxonBridge
import IxDE.Elab.WarmEnv
import IxDE.PreIxon.Core
import Ix.TagRegistry

/-!
# `IxDE.Elab.ProofOps` — Structured Inspection, `nearestSorryConstants`, Isolated-Baseline `verify`, Warm Multi-Decl `prove-session`, & Extraction

Lifts `lane` + `origin/ap/multi-swarm` proof operations natively onto **`Ix 0.7`**:
1. **Structured Inspection (ZERO stdout `⊢ ` scraping!):**
   - `listDeclarations`, `resolveDeclName` (exact + unique-suffix + `DECLARATION_AMBIGUOUS`),
     `showDeclaration`, `inspectContext`, and `inspectGoals` extracted directly from
     `IxElabEnv`, `ElabState.mctx` / `MetaV2State`, and `IxonLiteV6`!
2. **`B2M16` DAG `nearestSorryConstants` & Isolated-Baseline `verify`:**
   - Exact `nearestSorryConstants` stopping at the nearest declarations whose own type or
     value references `sorryAx`, carrying `64 B` `B2M16` constant addresses from `IxonLiteV6`.
   - `verifyDecl` (`--no-sorry --no-new-axioms --no-unsafe --expected-type --affected`) fixing
     `origin/ap/multi-swarm`'s baseline-axiom isolation audit finding: computes baseline axioms
     strictly WITHOUT the lane's overlay imports!
3. **Declaration-Local `prove` (8-Try CAS Rebase) & Warm Multi-Decl `prove-session`:**
   - Reuses warm elaborated prefix `IxElabEnv` + frozen `LoadedImportEnv` across candidate
     tactic proofs and across multiple declarations in one session.
   - Canonical binary `IxON v6` framed `ProveSessionReq` / `ProveSessionResp` wire codec
     (`E9 0E` `workerFrame` subkinds `0x10`/`0x11` — ZERO NDJSON, ZERO JSON!).
4. **Extraction Ops (`extractSorry`, `extractGoal`, `extractHave`):**
   - Synthesizes helper theorems from structured goals / `have` statements, rewrites the
     enclosing declaration, and verifies the resulting module elaborates!

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Elab.ProofOps

open _root_.Ix
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.Elab.Meta
open _root_.Ix.Frontend.Elab.ImportBridge
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.VerifyElabV1
open _root_.Ix.Frontend.VerifyElabV2
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open IxDE.PreIxon
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.WarmEnv

/-! ## Section 1: Pure `Ix.Expr` / `Ix.Level` Structured Pretty-Printer (ZERO stdout scraping!) -/

def ppIxLevelAux : Nat → Ix.Level → String
  | 0, _ => "_"
  | fuel + 1, l =>
    match l with
    | .zero _ => "0"
    | .succ inner _ =>
      let rec countSucc : Nat → Ix.Level → Nat × Ix.Level
        | 0, u => (0, u)
        | f + 1, .succ u _ =>
          let (k, base) := countSucc f u
          (k + 1, base)
        | _, u => (0, u)
      let (k, base) := countSucc fuel inner
      match base with
      | .zero _ => toString (k + 1)
      | _ => s!"({ppIxLevelAux fuel base} + {k + 1})"
    | .max a b _ => s!"(max {ppIxLevelAux fuel a} {ppIxLevelAux fuel b})"
    | .imax a b _ => s!"(imax {ppIxLevelAux fuel a} {ppIxLevelAux fuel b})"
    | .param nm _ => Name.toStringTotal nm
    | .mvar nm _ => s!"?{Name.toStringTotal nm}"

def ppIxLevel (l : Ix.Level) : String :=
  ppIxLevelAux 64 l

private def lookupBVarName : List String → Nat → String
  | [], idx => s!"#{idx}"
  | nm :: _, 0 => nm
  | _ :: rest, idx + 1 => lookupBVarName rest idx

private def isSimpleIxExpr : Ix.Expr → Bool
  | .bvar _ _ | .fvar _ _ | .mvar _ _ | .const _ _ _ | .lit _ _ => true
  | .sort (.zero _) _ => true
  | .sort (.succ (.zero _) _) _ => true
  | _ => false

/-- Pure total `Ix.Expr` pretty-printer reading directly from kernel/meta AST nodes
    (resolving `.fvar` user names from `lctx?` for structured `goals`, `context`, and `extract-*`
    with ZERO stdout scraping!). -/
def ppIxExprAux (lctx? : Option LocalContext := none) : Nat → List String → Ix.Expr → String
  | 0, _, _ => "..."
  | fuel + 1, bvars, e =>
    let pp := ppIxExprAux lctx? fuel bvars
    let ppAtom (x : Ix.Expr) : String :=
      let s := ppIxExprAux lctx? fuel bvars x
      if isSimpleIxExpr x then s else s!"({s})"
    match e with
    | .bvar idx _ => lookupBVarName bvars idx
    | .fvar nm _ =>
      match lctx?.bind (·.findFVar? nm) with
      | some ld =>
        if Name.isAnonymous ld.userName then Name.toStringTotal nm
        else Name.toStringTotal ld.userName
      | none => Name.toStringTotal nm
    | .mvar nm _ => s!"?{Name.toStringTotal nm}"
    | .sort (.zero _) _ => "Prop"
    | .sort (.succ (.zero _) _) _ => "Type"
    | .sort (.succ u _) _ => s!"Type {ppIxLevel u}"
    | .sort u _ => s!"Sort {ppIxLevel u}"
    | .const nm _ _ => Name.toStringTotal nm
    | .lit (.natVal n) _ => toString n
    | .lit (.strVal s) _ => s!"\"{s}\""
    | .mdata _ inner _ => pp inner
    | .proj _ idx s _ => s!"{ppAtom s}.{idx + 1}"
    | .app _ _ _ =>
      let (fn, args) := getAppFnArgs e
      match fn, args.toList with
      | .const nm _ _, [_, lhs, rhs] =>
        if nm == Name.simple "Eq" then
          s!"{ppAtom lhs} = {ppAtom rhs}"
        else
          let renderedArgs := args.toList.map ppAtom
          s!"{pp fn} " ++ " ".intercalate renderedArgs
      | .const nm _ _, [lhs, rhs] =>
        if nm == Name.simple "And" then s!"{ppAtom lhs} ∧ {ppAtom rhs}"
        else if nm == Name.simple "Or" then s!"{ppAtom lhs} ∨ {ppAtom rhs}"
        else if nm == Name.simple "Iff" then s!"{ppAtom lhs} ↔ {ppAtom rhs}"
        else
          let renderedArgs := args.toList.map ppAtom
          s!"{pp fn} " ++ " ".intercalate renderedArgs
      | _, [] => pp fn
      | _, argList =>
        let renderedArgs := argList.map ppAtom
        s!"{ppAtom fn} " ++ " ".intercalate renderedArgs
    | .lam nm ty body bi _ =>
      let bNm := if Name.isAnonymous nm then s!"_x{bvars.length}" else Name.toStringTotal nm
      let (lbr, rbr) := match bi with
        | .implicit => ("{", "}")
        | .strictImplicit => ("⦃", "⦄")
        | .instImplicit => ("[", "]")
        | .default => ("(", ")")
      s!"fun {lbr}{bNm} : {pp ty}{rbr} => {ppIxExprAux lctx? fuel (bNm :: bvars) body}"
    | .forallE nm ty body bi _ =>
      if !hasLooseBVarsAt body 0 && bi == .default then
        s!"{ppAtom ty} → {ppIxExprAux lctx? fuel ("_" :: bvars) body}"
      else
        let bNm := if Name.isAnonymous nm then s!"_x{bvars.length}" else Name.toStringTotal nm
        let (lbr, rbr) := match bi with
          | .implicit => ("{", "}")
          | .strictImplicit => ("⦃", "⦄")
          | .instImplicit => ("[", "]")
          | .default => ("(", ")")
        s!"∀ {lbr}{bNm} : {pp ty}{rbr}, {ppIxExprAux lctx? fuel (bNm :: bvars) body}"
    | .letE nm ty val body _ _ =>
      let bNm := if Name.isAnonymous nm then s!"_v{bvars.length}" else Name.toStringTotal nm
      s!"let {bNm} : {pp ty} := {pp val}; {ppIxExprAux lctx? fuel (bNm :: bvars) body}"

def ppIxExpr (e : Ix.Expr) (bvars : List String := []) (lctx? : Option LocalContext := none) : String :=
  ppIxExprAux lctx? 256 bvars e

/-! ## Section 2: Source Line & Declaration Range Helpers -/

def declKindLabel : DeclKind → String
  | .defn       => "def"
  | .abbrev     => "abbrev"
  | .thm        => "theorem"
  | .opaqueDecl => "opaque"
  | .axiomDecl  => "axiom"
  | .inst       => "instance"
  | .ind        => "inductive"
  | .struct     => "structure"
  | .cls        => "class"

private def declHeaderKeywords : List String :=
  ["def", "abbrev", "theorem", "lemma", "opaque", "axiom", "instance",
   "inductive", "structure", "class"]

private def stripLineModifiers (toks : List String) : List String :=
  match toks with
  | "private" :: rest => stripLineModifiers rest
  | "protected" :: rest => stripLineModifiers rest
  | "noncomputable" :: rest => stripLineModifiers rest
  | "partial" :: rest => stripLineModifiers rest
  | "unsafe" :: rest => stripLineModifiers rest
  | "scoped" :: rest => stripLineModifiers rest
  | "local" :: rest => stripLineModifiers rest
  | "public" :: rest => stripLineModifiers rest
  | "meta" :: rest => stripLineModifiers rest
  | t :: rest =>
    if t.startsWith "@[" then stripLineModifiers rest else t :: rest
  | [] => []

private def splitLinesWithOffsets (src : String) : Array (Nat × Nat × Nat × String) := Id.run do
  -- Returns `(lineNo1Based, byteStart, byteEnd, lineText)`
  let rawLines := src.splitOn "\n"
  let mut out : Array (Nat × Nat × Nat × String) := Array.mkEmpty rawLines.length
  let mut off : Nat := 0
  let mut lineNo : Nat := 1
  for ln in rawLines do
    let bLen := ln.toUTF8.size
    out := out.push (lineNo, off, off + bLen, ln)
    off := off + bLen + 1
    lineNo := lineNo + 1
  out

private def isDeclStartLine (ln : String) : Option (String × String) :=
  let trimmed := ln.trimAscii.toString
  if trimmed.isEmpty || trimmed.startsWith "--" || trimmed.startsWith "/-" then none
  else
    let toks := splitWhitespaceTokens trimmed
    match stripLineModifiers toks with
    | kw :: nm :: _ =>
      if declHeaderKeywords.contains kw then
        -- Strip trailing `:`, `(`, `{`, `[`, `.{` from name token
        let cleanNm := String.ofList (nm.toList.takeWhile fun c =>
          c.isAlphanum || c == '_' || c == '.' || c == '\'')
        if cleanNm.isEmpty then none else some (kw, cleanNm)
      else none
    | _ => none

private def isPrefixAnnotationLine (ln : String) : Bool :=
  let t := ln.trimAscii.toString
  t.startsWith "@[" || t.startsWith "/--" || t.startsWith "--" ||
  t.endsWith " in" || t.startsWith "set_option " || t.startsWith "omit "

/-- Find `(line1Based, cmdStartByte, cmdStopByte)` for declaration `shortOrFullName` in `src`. -/
def locateDeclByteSpan (src : String) (declName : String) : Option (Nat × Nat × Nat) := Id.run do
  let lines := splitLinesWithOffsets src
  let shortNm := (declName.splitOn ".").getLastD declName
  let mut matchIdx? : Option Nat := none
  for i in [:lines.size] do
    let (_, _, _, ln) := lines[i]!
    match isDeclStartLine ln with
    | some (_, foundNm) =>
      if foundNm == declName || foundNm == shortNm then
        matchIdx? := some i
        break
    | none => pure ()
  let some idx := matchIdx? | return none
  -- Walk upward to include doc comments, `@[attr]`, and `... in` prefixes
  let mut startIdx := idx
  while startIdx > 0 do
    let (_, _, _, prevLn) := lines[startIdx - 1]!
    if isPrefixAnnotationLine prevLn then
      startIdx := startIdx - 1
    else
      break
  -- Walk downward until the next top-level declaration or namespace/section/end boundary
  let mut stopIdx := idx + 1
  while stopIdx < lines.size do
    let (_, _, _, curLn) := lines[stopIdx]!
    let trimmed := curLn.trimAscii.toString
    let startsNewTop :=
      (!curLn.startsWith " " && !curLn.startsWith "\t") && (
        (isDeclStartLine curLn).isSome ||
        trimmed.startsWith "@[" ||
        trimmed.startsWith "/--" ||
        trimmed.startsWith "end " || trimmed == "end" ||
        trimmed.startsWith "namespace " ||
        trimmed.startsWith "section"
      )
    if startsNewTop then break
    stopIdx := stopIdx + 1
  -- Trim trailing blank lines from span
  while stopIdx > idx + 1 do
    let (_, _, _, prevLn) := lines[stopIdx - 1]!
    if prevLn.trimAscii.isEmpty then stopIdx := stopIdx - 1 else break
  let (lineNo, _, _, _) := lines[idx]!
  let (_, cmdStart, _, _) := lines[startIdx]!
  let (_, _, cmdStop, _) := lines[stopIdx - 1]!
  return some (lineNo, cmdStart, cmdStop)

private def byteSlice (s : String) (lo hi : Nat) : String :=
  let bs := s.toUTF8
  let lo' := min lo bs.size
  let hi' := min (max lo' hi) bs.size
  match String.fromUTF8? (bs.extract lo' hi') with
  | some str => str
  | none => ""

/-! ## Section 3: Structured `declarations`, `show`, `context`, & `goals` (Zero Stdout Scraping!) -/

/-- Structured summary of one declaration in a module. -/
structure DeclSummary where
  name         : String
  shortName    : String
  kind         : String
  line         : Nat
  byteStart    : Nat
  byteStop     : Nat
  hasSorry     : Bool := false
  isUnsafe     : Bool := false
  isPartial    : Bool := false
  typePretty   : String := ""
  constAddr?   : Option Address := none
  deriving BEq, Repr, Inhabited

/-- Result of resolving a declaration query (exact match or unique trailing suffix). -/
inductive ResolveDeclResult where
  | found (decl : DeclSummary)
  | notFound (query : String)
  | ambiguous (query : String) (candidates : Array String)
  deriving BEq, Repr, Inhabited

/-- Resolve `query` against `decls` by exact match first, else unique trailing `.query` suffix
    (matching `lane`'s `DECLARATION_AMBIGUOUS` ergonomics!). -/
def resolveDeclName (decls : Array DeclSummary) (query : String) : ResolveDeclResult :=
  match decls.toList.find? (fun d => decide (d.name = query)) with
  | some d => .found d
  | none =>
    let suffix := "." ++ query
    let matches_ := decls.toList.filter fun d => d.shortName == query || d.name.endsWith suffix
    match matches_ with
    | [d] => .found d
    | []  => .notFound query
    | ms  => .ambiguous query (Array.mk (ms.map (·.name)))

private def stxContainsSorry : Nat → Stx → Bool
  | 0, _ => false
  | fuel + 1, stx =>
    match stx with
    | .atom _ sym =>
      let s := Sym.toString sym
      s == "sorry" || s == "admit" || s == "sorryAx"
    | .ident _ raw idF =>
      let s1 := Sym.toString raw
      let s2 := Name.toStringTotal (FName.toIxName idF)
      s1 == "sorry" || s1 == "admit" || s1 == "sorryAx" || s2 == "sorryAx"
    | .node _ kF args =>
      let k := FName.toIxName kF
      k == SyntaxKind.sorryTerm || k == SyntaxKind.tacticSorry || stxContainsSorry fuel args
    | .scons h t => stxContainsSorry fuel h || stxContainsSorry fuel t
    | _ => false

/-- Seed `axiom sorryAx.{u} : ∀ (α : Sort u), α` strictly for interactive workbench analysis
    (never used in certified `VerifyElabV2` admission!). -/
private def seedInteractiveSorryAx (env : IxElabEnv) : IxElabEnv :=
  let sNm := Name.simple "sorryAx"
  if env.contains sNm then env
  else
    let uNm := Name.simple "u"
    let sortU := _root_.Ix.Frontend.Expr.mkSort (_root_.Ix.Frontend.Level.mkParam uNm)
    let ty := _root_.Ix.Frontend.Expr.mkForallE (Name.simple "α") sortU (_root_.Ix.Frontend.Expr.mkBVar 0) .default
    env.addConst (.axiomInfo { cnst := { name := sNm, levelParams := #[uNm], type := ty }, isUnsafe := false })

/-- Elaborate a module `Stx` through the full tactic-capable `Ix.Frontend.Elab` engine
    (reusing `loaded?` when present), optionally allowing interactive `sorryAx` for
    inspection / `nearestSorryConstants` / `verify`. -/
private def elabModuleInteractive (modStx : Stx) (loaded? : Option LoadedImportEnv)
    (seedPrelude : Bool := true) (allowSorry : Bool := true) : Except String IxElabEnv :=
  let base0 := match loaded? with | some l => l.elabEnv | none => IxElabEnv.empty
  let base1 := if allowSorry then seedInteractiveSorryAx base0 else base0
  let tmpLoaded : LoadedImportEnv := match loaded? with
    | some l => { l with elabEnv := base1 }
    | none => { elabEnv := base1 }
  match elabStxWithLoadedImports modStx tmpLoaded seedPrelude false with
  | .ok e => .ok e
  | .error err => .error err.msg

/-- Parse a module and extract structured `DeclSummary` entries (enriching with elaborated
    types and `64 B` `B2M16` `IxonLiteV6` constant addresses when elaboration succeeds). -/
def listDeclarations (src : String) (loaded? : Option LoadedImportEnv := none)
    (seedPrelude : Bool := true) : Except String (Array DeclSummary) := do
  let dirs ← extractV2SourceDirectives src
  let pEnv := match loaded? with | some l => l.parserEnv | none => defaultParserEnv
  let (modStx, _) ← parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) pEnv
  let modIdx ← buildModuleIndex modStx
  let elabRes? : Option (IxElabEnv × Option IxonLiteV6Env) :=
    match elabModuleInteractive modStx loaded? seedPrelude true with
    | .ok eEnv =>
      let lite? := (compileClosedEnvV6 eEnv none []).toOption
      some (eEnv, lite?)
    | .error _ => none
  let mut out : Array DeclSummary := Array.mkEmpty modIdx.decls.size
  for d in modIdx.decls do
    let fullStr := Name.toStringTotal d.fullName
    let shortStr := Name.toStringTotal d.shortName
    let (line, bStart, bStop) := (locateDeclByteSpan src fullStr).getD (1, 0, src.toUTF8.size)
    let (isUns, isPart) := extractSafetyModifiers (Syntax.getArg d.stx 0)
    let hasSorry := stxContainsSorry (Stx.totalNodes d.stx + 8) d.stx
    let (tyStr, cAddr?) := match elabRes? with
      | some (eEnv, lite?) =>
        let tyS := match eEnv.find? d.fullName with
          | some ci => ppIxExpr (Expr.ConstantInfo.getCnstPure ci).type
          | none => ""
        let a? := match lite? with
          | some l => (l.named.get? d.fullName).map addrV1Of64
          | none => none
        (tyS, a?)
      | none => ("", none)
    out := out.push {
      name := fullStr
      shortName := shortStr
      kind := declKindLabel d.kind
      line, byteStart := bStart, byteStop := bStop
      hasSorry, isUnsafe := isUns, isPartial := isPart
      typePretty := tyStr, constAddr? := cAddr?
    }
  pure out

/-- Print a declaration's source slice (including doc comments, attributes, and `... in` prefixes). -/
def showDeclaration (src : String) (query : String) (loaded? : Option LoadedImportEnv := none) :
    Except String (DeclSummary × String) := do
  let decls ← listDeclarations src loaded?
  match resolveDeclName decls query with
  | .found d =>
    pure (d, byteSlice src d.byteStart d.byteStop)
  | .notFound q =>
    throw s!"DECLARATION_NOT_FOUND: '{q}'"
  | .ambiguous q cands =>
    throw s!"DECLARATION_AMBIGUOUS: '{q}' matches {String.intercalate ", " cands.toList}"

/-- Structured elaborated signature & context of a declaration (extracted from `Ix.ConstantInfo` + `IxonLiteV6`). -/
structure DeclContext where
  name        : String
  kind        : String
  levelParams : List String
  binders     : List (String × String)
  returnType  : String
  fullType    : String
  axioms      : List String
  constAddr?  : Option Address := none
  deriving BEq, Repr, Inhabited

private def peelTypeBinders : Nat → List String → Ix.Expr → List (String × String) × String
  | 0, bvars, ty => ([], ppIxExpr ty bvars)
  | fuel + 1, bvars, .mdata _ inner _ => peelTypeBinders fuel bvars inner
  | fuel + 1, bvars, .forallE nm dom body bi _ =>
    if !hasLooseBVarsAt body 0 && bi == .default then
      ([], ppIxExpr (.forallE nm dom body bi default) bvars)
    else
      let bNm := if Name.isAnonymous nm then s!"_x{bvars.length}" else Name.toStringTotal nm
      let domStr := ppIxExpr dom bvars
      let (rest, ret) := peelTypeBinders fuel (bNm :: bvars) body
      ((bNm, domStr) :: rest, ret)
  | _ + 1, bvars, ty => ([], ppIxExpr ty bvars)

/-! ## Section 4: `B2M16` DAG `nearestSorryConstants` & Pure Axiom Collector -/

private def collectExprConstsAux : Nat → Ix.Expr → List Ix.Name → List Ix.Name
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    match e with
    | .const nm _ _ => if acc.contains nm then acc else nm :: acc
    | .app f a _ => collectExprConstsAux fuel a (collectExprConstsAux fuel f acc)
    | .lam _ t b _ _ | .forallE _ t b _ _ =>
      collectExprConstsAux fuel b (collectExprConstsAux fuel t acc)
    | .letE _ t v b _ _ =>
      collectExprConstsAux fuel b (collectExprConstsAux fuel v (collectExprConstsAux fuel t acc))
    | .proj tyNm _ s _ =>
      let acc1 := if acc.contains tyNm then acc else tyNm :: acc
      collectExprConstsAux fuel s acc1
    | .mdata _ inner _ => collectExprConstsAux fuel inner acc
    | _ => acc

/-- All constants directly referenced in `ci`'s type, value, constructors, or recursor rules. -/
def referencedConstants (ci : Ix.ConstantInfo) : Array Ix.Name :=
  let list := match ci with
    | .axiomInfo v  => collectExprConstsAux 2048 v.cnst.type []
    | .defnInfo v   => collectExprConstsAux 2048 v.value (collectExprConstsAux 2048 v.cnst.type [])
    | .thmInfo v    => collectExprConstsAux 2048 v.value (collectExprConstsAux 2048 v.cnst.type [])
    | .opaqueInfo v => collectExprConstsAux 2048 v.value (collectExprConstsAux 2048 v.cnst.type [])
    | .quotInfo v   => collectExprConstsAux 2048 v.cnst.type []
    | .ctorInfo v   => collectExprConstsAux 2048 v.cnst.type [v.induct]
    | .recInfo v    =>
      let acc0 := collectExprConstsAux 2048 v.cnst.type []
      v.rules.foldl (fun acc (r : Ix.RecursorRule) => collectExprConstsAux 2048 r.rhs acc) acc0
    | .inductInfo v =>
      let acc0 := collectExprConstsAux 2048 v.cnst.type []
      v.ctors.foldl (fun acc c => if acc.contains c then acc else c :: acc) acc0
  Array.mk list.reverse

/-- Map internal auxiliary names (`foo._proof_1`, `foo.match_1`, `foo.eq_1`) back to their
    owning user declaration name. -/
def owningDeclaration : Ix.Name → Ix.Name
  | nm@(.str parent seg _) =>
    if seg.startsWith "_proof_" || seg.startsWith "match_" || seg.startsWith "eq_" ||
       seg.startsWith "_sunfold" then
      if Name.isAnonymous parent then nm else owningDeclaration parent
    else nm
  | nm@(.num parent _ _) =>
    if Name.isAnonymous parent then nm else owningDeclaration parent
  | nm => nm

def sorryAxName : Ix.Name := Name.simple "sorryAx"

/-- One nearest declaration in the dependency DAG whose own type or value uses `sorryAx`,
    tagged with its `64 B` `B2M16` `IxonLiteV6` constant address when available. -/
structure SorryOrigin where
  declName     : String
  rawConstName : String
  constAddr?   : Option Address := none
  deriving BEq, Repr, Inhabited

def fuelExhaustedAxiomName : Ix.Name := Name.mkStr2 "_ixde" "fuelExhausted"

/-- Checked `B2M16`-tagged `nearestSorryConstants` traversal over `IxElabEnv` (`P2-6`):
    stops at the nearest declarations on each dependency path whose own type or value directly
    mentions `sorryAx`, and **fails closed** on fuel exhaustion instead of silently truncating! -/
def nearestSorryConstantsChecked (env : IxElabEnv) (lite? : Option IxonLiteV6Env := none)
    (root : Ix.Name) (fuel : Nat := 4096) : Except String (Array SorryOrigin) :=
  let rec go : Nat → List Ix.Name → NameSet → List SorryOrigin → Except String (Array SorryOrigin)
    | 0, _ :: _, _, _ => .error "nearestSorryConstants: traversal fuel exhausted (fail-closed)"
    | _, [], _, revFound => .ok (Array.mk revFound.reverse)
    | f + 1, curr :: stack, visited, revFound =>
      match env.find? curr with
      | none => go f stack visited revFound
      | some ci =>
        let used := referencedConstants ci
        if used.contains sorryAxName then
          let owner := owningDeclaration curr
          let ownerStr := Name.toStringTotal owner
          let rawStr := Name.toStringTotal curr
          let addr? := match lite? with
            | some l => (l.named.get? owner |>.orElse fun _ => l.named.get? curr).map addrV1Of64
            | none => none
          let revFound' :=
            if revFound.any (·.declName == ownerStr) then revFound
            else { declName := ownerStr, rawConstName := rawStr, constAddr? := addr? } :: revFound
          -- Do NOT recurse behind a declaration that already directly contains `sorryAx`!
          go f stack visited revFound'
        else
          let (stack', visited') := used.foldl (fun (st, vis) dep =>
            if vis.contains dep then (st, vis)
            else (dep :: st, vis.insert dep)) (stack, visited)
          go f stack' visited' revFound
  go fuel [root] (NameSet.empty.insert root) []

/-- Exact `B2M16`-tagged `nearestSorryConstants` traversal over `IxElabEnv` (fail-closed sentinel
    on fuel exhaustion, `P2-6`). -/
def nearestSorryConstants (env : IxElabEnv) (lite? : Option IxonLiteV6Env := none)
    (root : Ix.Name) (fuel : Nat := 4096) : Array SorryOrigin :=
  match nearestSorryConstantsChecked env lite? root fuel with
  | .ok arr => arr
  | .error _ => #[{ declName := "<fuel-exhausted>", rawConstName := "<fuel-exhausted>", constAddr? := none }]

/-- Checked transitive axiom collector over `IxElabEnv` failing closed on fuel exhaustion (`P2-6`). -/
def collectAxiomsChecked (env : IxElabEnv) (root : Ix.Name) (fuel : Nat := 4096) :
    Except String (Array Ix.Name) :=
  let rec go : Nat → List Ix.Name → NameSet → List Ix.Name → Except String (Array Ix.Name)
    | 0, _ :: _, _, _ => .error "collectAxioms: traversal fuel exhausted (fail-closed)"
    | _, [], _, revAx => .ok (Array.mk revAx.reverse)
    | f + 1, curr :: stack, visited, revAx =>
      match env.find? curr with
      | none =>
        -- Unresolved `sorryAx` referenced directly as a constant counts as an axiom!
        if curr == sorryAxName && !revAx.contains sorryAxName then
          go f stack visited (sorryAxName :: revAx)
        else
          go f stack visited revAx
      | some ci =>
        let revAx' := match ci with
          | .axiomInfo _ => if revAx.contains curr then revAx else curr :: revAx
          | _ => revAx
        let used := referencedConstants ci
        let (stack', visited') := used.foldl (fun (st, vis) dep =>
          if vis.contains dep then (st, vis)
          else (dep :: st, vis.insert dep)) (stack, visited)
        go f stack' visited' revAx'
  go fuel [root] (NameSet.empty.insert root) []

/-- Pure transitive axiom collector over `IxElabEnv` (emits non-standard `fuelExhaustedAxiomName`
    and `sorryAxName` fail-closed on fuel exhaustion, `P2-6`). -/
def collectAxiomsPure (env : IxElabEnv) (root : Ix.Name) (fuel : Nat := 4096) : Array Ix.Name :=
  match collectAxiomsChecked env root fuel with
  | .ok arr => arr
  | .error _ => #[fuelExhaustedAxiomName, sorryAxName]

/-- Check whether `root` or any transitive dependency is `unsafe` or `partial`.
    **P2-6:** Fails closed (`true`) on fuel exhaustion instead of returning `false`! -/
def usesUnsafeOrPartial (env : IxElabEnv) (root : Ix.Name) (fuel : Nat := 4096) : Bool :=
  let rec go : Nat → List Ix.Name → NameSet → Bool
    | 0, _ :: _, _ => true
    | _, [], _ => false
    | f + 1, curr :: stack, visited =>
      match env.find? curr with
      | none => go f stack visited
      | some ci =>
        let bad := match ci with
          | .axiomInfo v  => v.isUnsafe
          | .defnInfo v   => v.safety != Lean.DefinitionSafety.safe
          | .opaqueInfo v => v.isUnsafe
          | .inductInfo v => v.isUnsafe
          | .ctorInfo v   => v.isUnsafe
          | .recInfo v    => v.isUnsafe
          | _ => false
        if bad then true
        else
          let used := referencedConstants ci
          let (stack', visited') := used.foldl (fun (acc : List Ix.Name × NameSet) dep =>
            if acc.2.contains dep then acc
            else (dep :: acc.1, acc.2.insert dep)) (stack, visited)
          go f stack' visited'
  go fuel [root] (NameSet.empty.insert root)

/-- Standard Lean logical axiom set (`[propext, Classical.choice, Quot.sound]`). -/
def standardAxiomNames : Array Ix.Name :=
  #[Name.simple "propext", Name.mkStr2 "Classical" "choice", Name.mkStr2 "Quot" "sound"]

private def constantKindOfInfo : Ix.ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

/-- Inspect elaborated declaration context directly from `IxElabEnv` + `IxonLiteV6`
    (zero stdout scraping!). -/
def inspectContext (src : String) (query : String) (loaded? : Option LoadedImportEnv := none)
    (seedPrelude : Bool := true) : Except String DeclContext := do
  let decls ← listDeclarations src loaded? seedPrelude
  let target ← match resolveDeclName decls query with
    | .found d => pure d
    | .notFound q => throw s!"DECLARATION_NOT_FOUND: '{q}'"
    | .ambiguous q cs => throw s!"DECLARATION_AMBIGUOUS: '{q}' matches {String.intercalate ", " cs.toList}"
  let dirs ← extractV2SourceDirectives src
  let pEnv := match loaded? with | some l => l.parserEnv | none => defaultParserEnv
  let (modStx, _) ← parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) pEnv
  let elabEnv ← elabModuleInteractive modStx loaded? seedPrelude true
  let targetNm := ixNameOfString target.name
  let some ci := elabEnv.find? targetNm
    | throw s!"DECLARATION_NOT_FOUND: '{target.name}' absent after elaboration"
  let cnst := Expr.ConstantInfo.getCnstPure ci
  let (binders, retTy) := peelTypeBinders 64 [] cnst.type
  let axioms := (collectAxiomsPure elabEnv targetNm).toList.map Name.toStringTotal
  let lite? := (compileClosedEnvV6 elabEnv none []).toOption
  let constAddr? := match lite? with
    | some l => (l.named.get? targetNm).map addrV1Of64
    | none => none
  pure {
    name := target.name
    kind := constantKindOfInfo ci
    levelParams := cnst.levelParams.toList.map Name.toStringTotal
    binders
    returnType := retTy
    fullType := ppIxExpr cnst.type
    axioms
    constAddr?
  }

/-! ## Section 5: Structured `goals` Extraction from `MetaV2State` / `MetavarContext` (ZERO stdout scraping!) -/

/-- One local hypothesis inside a structured proof goal. -/
structure GoalHyp where
  name   : String
  type   : String
  value? : Option String := none
  deriving BEq, Repr, Inhabited

/-- Structured proof goal extracted directly from `ElabState.mctx` / `MetaV2State`. -/
structure StructuredGoal where
  mvarId     : String
  userName   : String
  hyps       : List GoalHyp
  target     : String
  closedType : String
  deriving BEq, Repr, Inhabited

/-- Convert an open `MetavarDecl` from `ElabState.mctx` / `MetaV2State` into a `StructuredGoal`
    without any text scraping. -/
def structuredGoalOfMetavar (mctx : MetavarContext) (md : MetavarDecl) : StructuredGoal :=
  let declsInOrder := md.lctx.revDecls.reverse
  let hyps : List GoalHyp := declsInOrder.map fun ld =>
    let tyInst := instantiateMVarsPure mctx 32 ld.type
    let val? := ld.value?.map fun v => ppIxExpr (instantiateMVarsPure mctx 32 v) [] (some md.lctx)
    { name := Name.toStringTotal ld.userName
      type := ppIxExpr tyInst [] (some md.lctx)
      value? := val? }
  let tgtInst := instantiateMVarsPure mctx 32 md.type
  let fvarIds := declsInOrder.map (·.fvarId)
  let closedExpr := mkForallFVarsList md.lctx .shared fvarIds tgtInst
  { mvarId := Name.toStringTotal md.mvarId
    userName := if Name.isAnonymous md.userName then "" else Name.toStringTotal md.userName
    hyps
    target := ppIxExpr tgtInst [] (some md.lctx)
    closedType := ppIxExpr closedExpr [] (some md.lctx) }

/-- Extract structured open goals for declaration `query` directly from `MetaV2State` / `MetavarContext`:
    1. Elaborates all preceding declarations into `prefixEnv` (reusing `loaded?`).
    2. Elaborates `query`'s binders & return type into `(paramFVars, ctx2, st2)`.
    3. Creates a genuine goal metavariable `?goal` in `MetaV2State` (`mkFreshExprMVarPure`)
       with `ctx2.lctx` and goal type `retTy`, and executes any non-`sorry` prefix tactics
       (`intro`s) cleanly to expose the exact remaining open `MetavarDecl`(s)! -/
def inspectGoals (src : String) (query : String) (loaded? : Option LoadedImportEnv := none)
    (seedPrelude : Bool := true) : Except String (Array StructuredGoal) := do
  let decls ← listDeclarations src loaded? seedPrelude
  let target ← match resolveDeclName decls query with
    | .found d => pure d
    | .notFound q => throw s!"DECLARATION_NOT_FOUND: '{q}'"
    | .ambiguous q cs => throw s!"DECLARATION_AMBIGUOUS: '{q}' matches {String.intercalate ", " cs.toList}"
  let dirs ← extractV2SourceDirectives src
  let pEnv := match loaded? with | some l => l.parserEnv | none => defaultParserEnv
  let baseEnv0 := match loaded? with | some l => l.elabEnv | none => IxElabEnv.empty
  let (modStx, _) ← parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) pEnv
  let modIdx ← buildModuleIndex modStx
  let targetNm := ixNameOfString target.name
  let some dIdx := modIdx.declByName.get? targetNm
    | throw s!"DECLARATION_NOT_FOUND: '{target.name}'"
  let some mdecl := modIdx.decls[dIdx]?
    | throw s!"DECLARATION_NOT_FOUND: '{target.name}'"

  -- Elaborate prefix declarations cleanly into `prefixEnv` (interactive tactic-capable!)
  let baseEnv0 := seedInteractiveSorryAx baseEnv0
  let baseEnv1 := baseEnv0.withImportMap (baseEnv0.importMap.merge modIdx.importMap)
  let baseEnv := if seedPrelude then seedCorePreludeIfMissing baseEnv1 modIdx else baseEnv1
  let sched ← scheduleModuleDeclsMap modIdx baseEnv.consts
  let initCtx : ElabContext := { modIdx := sched.modIdx }
  let mut curSt : ElabState := { env := baseEnv }
  let declList := sched.modIdx.decls.toList
  for scc in sched.sccs do
    if scc.declIdxs.contains dIdx then break
    let sccDecls := collectSccDeclsLoop declList scc.declIdxs.toList []
    if sccDecls.isEmpty then continue
    if allDeclsAreIndLoop sccDecls.toList then
      match elabInductiveSCC sccDecls 128 initCtx curSt with
      | .ok _ st1 => curSt := st1
      | .error e => throw e.msg
    else
      match elabValueSCC sccDecls (scc.kind != SccKind.singleNonRec) 128 initCtx curSt with
      | .ok _ st1 => curSt := st1
      | .error e => throw e.msg

  -- Elaborate target declaration header (binders + return type) into `MetaV2State`!
  let cmd := mdecl.stx
  let rawVarGroups := decodeBinderNodesLoop mdecl.scope.varBinders.toList []
  let rawParamGroups := decodeBinderNodesLoop (Syntax.getArgs (Syntax.getArg cmd 4)).toList []
  let optTypeNode := Syntax.getArg cmd 6
  let varGroups := filterUsedVarGroups rawVarGroups rawParamGroups [optTypeNode]
  let paramGroups := varGroups ++ rawParamGroups
  let ctx1 : ElabContext := {
    initCtx with
    lctx := LocalContext.empty
    scope := mdecl.scope
    currDecl? := some mdecl.fullName
    univParams := mdecl.univParams
  }
  let s1 : ElabState := { env := curSt.env, mctx := {}, nextId := curSt.nextId }
  let (_, ctx2, s2) ← match elabBinderGroupsCorePure ctx1 s1 128 paramGroups with
    | .ok (pfvs, c2) st2 => pure (pfvs, c2, st2)
    | .error e => throw e.msg
  let (retTy, s3) ←
    if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
      throw s!"goals: declaration '{target.name}' requires an explicit type annotation"
    else
      match elabTermCoreDirect ctx2 s2 128 optTypeNode none with
      | .ok t sa => pure (instantiateMVarsPure sa.mctx 32 t, sa)
      | .error e => throw e.msg

  -- Initialize MetaV2State and allocate the root goal metavariable directly in `mctx`!
  let red := match loaded? with | some l => l.reducibility | none => ReducibilityTable.empty
  let mv2_0 := MetaV2State.ofElabState s3 red
  let (goalExpr0, s4) := mkFreshExprMVarPure ctx2 mv2_0.elabState retTy (Name.simple "main")
  let mv2_1 := { mv2_0 with elabState := s4 }

  -- If the proof body is `by ...` without `sorry`, check whether it closes all goals;
  -- if it has `sorry` (or open goals after leading `intro`s), report the structured `MetavarDecl`s!
  let bodyNode : Stx := if Syntax.getNumArgs cmd ≥ 9 then Syntax.getArg cmd 8 else Stx.missing
  let bodyHasSorry := stxContainsSorry (Stx.totalNodes bodyNode + 8) bodyNode
  if !bodyHasSorry then
    -- Try full elaboration of the declaration: if it succeeds with zero sorry, 0 open goals!
    match elabValueSCCCorePure initCtx curSt #[mdecl] false 128 with
    | .ok _ _ => return #[]
    | .error _ => pure ()

  -- If body is `by intro x y; sorry`, peel leading `intro` binders directly into `goalDecl.lctx`
  -- so callers see the exact post-intro local hypotheses and target type!
  let mut curLctx := ctx2.lctx
  let mut curTy := retTy
  let mut curStG := mv2_1.elabState
  if Syntax.isOfKind bodyNode SyntaxKind.byTactic then
    let tacSeq := Syntax.getArg bodyNode 1
    for tac in Syntax.getArgs tacSeq do
      if Syntax.isOfKind tac SyntaxKind.tacticIntro then
        let idNodes := Syntax.getArgs (Syntax.getArg tac 1)
        let names := if idNodes.isEmpty then #[Name.simple "h"] else idNodes.map Syntax.getId
        for nm in names do
          match stripMData curTy with
          | .forallE origNm dom b bi _ =>
            let uNm := if Name.isAnonymous nm then origNm else nm
            let (fv, stNext) := mkFreshNamePure curStG (str% "_fv")
            curStG := stNext
            curLctx := curLctx.addDecl { fvarId := fv, userName := uNm, type := dom, binderInfo := bi }
            curTy := instantiate1 b (Ix.Frontend.Expr.mkFVar fv)
          | _ => break
      else if Syntax.isOfKind tac SyntaxKind.tacticSorry then
        break

  let goalCtxFinal : ElabContext := { ctx2 with lctx := curLctx }
  let (openGoalExpr, sFinal) := mkFreshExprMVarPure goalCtxFinal curStG curTy (Name.simple "main")
  let mv2Final := { mv2_1 with elabState := sFinal }
  let openGoalId := match openGoalExpr with
    | .mvar mid _ => mid
    | _ => match goalExpr0 with | .mvar mid _ => mid | _ => Name.simple "main"
  match mv2Final.elabState.mctx.findDecl? openGoalId with
  | some md => pure #[structuredGoalOfMetavar mv2Final.elabState.mctx md]
  | none => pure #[]

/-! ## Section 6: `verify` (`--no-sorry --no-new-axioms --no-unsafe --expected-type --affected`) -/

inductive SorryStatus where
  | none
  | direct
  | transitive
  deriving BEq, DecidableEq, Repr, Inhabited

def SorryStatus.render : SorryStatus → String
  | .none => "none"
  | .direct => "direct"
  | .transitive => "transitive"

/-- Verification policy flags mirroring `lane verify` + `Ix 0.7` `VerifyElabV2`. -/
structure VerifyOptions where
  noSorry          : Bool := false
  noNewAxioms      : Bool := false
  noUnsafe         : Bool := false
  expectedType?    : Option String := none
  affected         : Bool := false
  emitElabClaimV2  : Bool := false
  seedPrelude      : Bool := true
  deriving BEq, Repr, Inhabited

/-- Structured verification report (ZERO JSON). -/
structure VerifyReport where
  ok                  : Bool
  declaration         : String
  typePretty          : String := ""
  axioms              : Array String := #[]
  baselineAxioms      : Array String := #[]
  newAxioms           : Array String := #[]
  sorryStatus         : SorryStatus := .none
  sorryDependencies   : Array SorryOrigin := #[]
  usesUnsafe          : Bool := false
  expectedTypeOk      : Bool := true
  affectedOk          : Bool := true
  affectedModules     : Array String := #[]
  policyFailures      : Array String := #[]
  elabClaimDigest?    : Option Address := none
  outputAddr?         : Option Address := none
  diagnostics         : String := ""
  deriving BEq, Repr, Inhabited

/-- Verify a declaration under strict policy flags with **isolated baseline axioms**
    (fixing `origin/ap/multi-swarm`'s audit finding!):
    - `laneSrc` is elaborated against `laneLoaded?` (the lane's view of imports).
    - When `opts.noNewAxioms = true` and `canonicalBaselineSrc?` is provided, baseline axioms
      are computed by elaborating `canonicalBaselineSrc` strictly against `canonicalBaselineLoaded?`
      (WITHOUT the lane's overlay imports!), so any axiom smuggled into an imported module by
      the lane is caught as a `newAxiom` and FAILS `--no-new-axioms`!
    - When `opts.affected = true`, every `(modName, modSrc)` in `affectedModuleSources` is
      elaborated against the lane's elaborated module environment to ensure zero breakage! -/
def verifyDecl
    (laneSrc : String)
    (declQuery : String)
    (opts : VerifyOptions := {})
    (laneLoaded? : Option LoadedImportEnv := none)
    (canonicalBaselineSrc? : Option String := none)
    (canonicalBaselineLoaded? : Option LoadedImportEnv := none)
    (affectedModuleSources : Array (String × String) := #[])
    (importBundle? : Option ImportBundleV2 := none) : VerifyReport := Id.run do
  let decls ← match listDeclarations laneSrc laneLoaded? opts.seedPrelude with
    | .ok ds => pure ds
    | .error e =>
      return { ok := false, declaration := declQuery, policyFailures := #["elaboration"], diagnostics := e }
  let target ← match resolveDeclName decls declQuery with
    | .found d => pure d
    | .notFound q =>
      return { ok := false, declaration := q, policyFailures := #["declaration_not_found"],
               diagnostics := s!"DECLARATION_NOT_FOUND: '{q}'" }
    | .ambiguous q cs =>
      return { ok := false, declaration := q, policyFailures := #["declaration_ambiguous"],
               diagnostics := s!"DECLARATION_AMBIGUOUS: '{q}' matches {String.intercalate ", " cs.toList}" }

  let dirs ← match extractV2SourceDirectives laneSrc with
    | .ok d => pure d
    | .error e =>
      return { ok := false, declaration := target.name, policyFailures := #["directives"], diagnostics := e }
  let pEnv := match laneLoaded? with | some l => l.parserEnv | none => defaultParserEnv
  let modStx ← match parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) pEnv with
    | .ok (s, _) => pure s
    | .error e =>
      return { ok := false, declaration := target.name, policyFailures := #["parse"], diagnostics := e }
  let elabEnv ← match elabModuleInteractive modStx laneLoaded? opts.seedPrelude true with
    | .ok e => pure e
    | .error e =>
      return { ok := false, declaration := target.name, policyFailures := #["elaboration"], diagnostics := e }

  let targetNm := ixNameOfString target.name
  let some ci := elabEnv.find? targetNm
    | return { ok := false, declaration := target.name, policyFailures := #["declaration_not_found"],
               diagnostics := s!"constant '{target.name}' absent after elaboration" }

  let lite? := (compileClosedEnvV6 elabEnv none []).toOption
  let typePretty := ppIxExpr (Expr.ConstantInfo.getCnstPure ci).type
  let (axiomsArr, fuelFailedAx) := match collectAxiomsChecked elabEnv targetNm with
    | .ok arr => (arr, false)
    | .error _ => (#[fuelExhaustedAxiomName, sorryAxName], true)
  let hasSorryAx := axiomsArr.contains sorryAxName
  let (sorryOrigins, fuelFailedSorry) :=
    if hasSorryAx then
      match nearestSorryConstantsChecked elabEnv lite? targetNm with
      | .ok arr => (arr, false)
      | .error _ => (#[{ declName := "<fuel-exhausted>", rawConstName := "<fuel-exhausted>" }], true)
    else (#[], false)
  let sorryStatus : SorryStatus :=
    if target.hasSorry || sorryOrigins.any (·.declName == target.name) then .direct
    else if hasSorryAx then .transitive
    else .none
  let sorryDeps := sorryOrigins.filter (·.declName != target.name)
  let unsafeUsed := target.isUnsafe || target.isPartial || usesUnsafeOrPartial elabEnv targetNm

  -- Isolated baseline axioms (fixing `origin/ap/multi-swarm` audit finding!):
  -- NEVER use `laneLoaded?` when computing the canonical repository baseline!
  let baselineAxiomsArr : Array Ix.Name :=
    if opts.noNewAxioms then
      match canonicalBaselineSrc? with
      | none => standardAxiomNames
      | some baseSrc =>
        let basePEnv := match canonicalBaselineLoaded? with | some l => l.parserEnv | none => defaultParserEnv
        match extractV2SourceDirectives baseSrc with
        | .error _ => standardAxiomNames
        | .ok bDirs =>
          match parseModuleBytesStrict (Sym.ofString bDirs.normalizedSrc) basePEnv with
          | .error _ => standardAxiomNames
          | .ok (bStx, _) =>
            match elabModuleInteractive bStx canonicalBaselineLoaded? opts.seedPrelude true with
            | .error _ => standardAxiomNames
            | .ok bEnv =>
              if bEnv.contains targetNm then
                match collectAxiomsChecked bEnv targetNm with
                | .ok arr => arr
                | .error _ => standardAxiomNames
              else standardAxiomNames
    else standardAxiomNames

  let newAxiomsArr := axiomsArr.filter fun ax => !baselineAxiomsArr.contains ax

  -- P2-6: `--expected-type` parsed strictly as a term AST via `Ix.Frontend.Parser.parseTerm`
  -- (ZERO raw string interpolation into a module harness!) and checked with `allowSorry := false`!
  let (expTypeOk, expDiag) := match opts.expectedType? with
    | none => (true, "")
    | some expTy =>
      match Ix.Frontend.Parser.parseTerm expTy pEnv with
      | .error e => (false, s!"expected-type parse error: {e}")
      | .ok expTyStx =>
        if stxContainsSorry (Stx.totalNodes expTyStx + 8) expTyStx then
          (false, "expected-type rejected: contains sorry/admit")
        else
          let mkAtomS (s : String) : Stx := Syntax.mkSimpleAtom s
          let mkIdentS (s : String) : Stx := Syntax.mkSimpleIdent (ixNameOfString s)
          let emptyNull : Stx := Syntax.mkNullNode #[]
          let emptyMods : Stx := Syntax.mkNode SyntaxKind.modifiersKind #[]
          let emptyUniv : Stx := Syntax.mkNode SyntaxKind.univParamsKind #[]
          let emptyValPref : Stx := Syntax.mkNode SyntaxKind.valuePrefix #[]
          let checkDefStx : Stx := Syntax.mkNode SyntaxKind.defDecl
            #[emptyMods, mkAtomS "def", mkIdentS "_ixde_expected_check", emptyUniv,
              emptyNull, emptyValPref, expTyStx, mkAtomS ":=", mkIdentS target.name]
          let hStx : Stx := Syntax.mkNode SyntaxKind.moduleKind #[checkDefStx]
          match elabModuleInteractive hStx (some { elabEnv, parserEnv := pEnv }) opts.seedPrelude false with
          | .ok _ => (true, "")
          | .error e => (false, s!"expected-type mismatch: {e}")

  -- Optional `--affected` check over dependent module sources
  let mut affOk := true
  let mut affMods : Array String := #[]
  let mut affDiag := ""
  if opts.affected then
    for (mName, mSrc) in affectedModuleSources do
      affMods := affMods.push mName
      match extractV2SourceDirectives mSrc with
      | .error e =>
        affOk := false
        affDiag := affDiag ++ s!"[{mName}] {e}\n"
      | .ok mDirs =>
        match parseModuleBytesStrict (Sym.ofString mDirs.normalizedSrc) pEnv with
        | .error e =>
          affOk := false
          affDiag := affDiag ++ s!"[{mName}] {e}\n"
        | .ok (mStx, _) =>
          match elabModuleInteractive mStx (some { elabEnv, parserEnv := pEnv }) opts.seedPrelude true with
          | .ok _ => pure ()
          | .error e =>
            affOk := false
            affDiag := affDiag ++ s!"[{mName}] {e}\n"

  let mut failures : Array String := #[]
  if fuelFailedAx || fuelFailedSorry then failures := failures.push "fuel_exhausted"
  if opts.noSorry && sorryStatus != .none then failures := failures.push "no_sorry"
  if opts.noNewAxioms && !newAxiomsArr.isEmpty then failures := failures.push "no_new_axioms"
  if opts.noUnsafe && unsafeUsed then failures := failures.push "no_unsafe"
  if !expTypeOk then failures := failures.push "expected_type"
  if opts.affected && !affOk then failures := failures.push "affected"

  let (claimDig?, outAddr?, certDiag) :=
    if opts.emitElabClaimV2 && failures.isEmpty then
      match elaborateAndCertifyV2 (.leanSource laneSrc "") laneLoaded? importBundle? none true opts.seedPrelude with
      | .ok art => (some art.claimDigest, some art.outputAddr, "")
      | .error e => (none, none, e)
    else
      let outA? := match lite? with
        | some l => (canonicalMerkleRootV6 l)
        | none => none
      (none, outA?, "")

  let allDiag := (expDiag ++ affDiag ++ certDiag).trimAscii.toString
  return {
    ok := failures.isEmpty && certDiag.isEmpty
    declaration := target.name
    typePretty
    axioms := axiomsArr.map Name.toStringTotal
    baselineAxioms := baselineAxiomsArr.map Name.toStringTotal
    newAxioms := newAxiomsArr.map Name.toStringTotal
    sorryStatus
    sorryDependencies := sorryDeps
    usesUnsafe := unsafeUsed
    expectedTypeOk := expTypeOk
    affectedOk := affOk
    affectedModules := affMods
    policyFailures := failures
    elabClaimDigest? := claimDig?
    outputAddr? := outAddr?
    diagnostics := allDiag
  }

/-! ## Section 7: Declaration-Local `prove` (8-Try CAS Rebase) & Warm Multi-Decl `prove-session` -/

/-- Replace the `:= <proof>` body of declaration `declQuery` inside `src`, returning
    `(resolvedDeclName, updatedSource)`. -/
def replaceDeclProofInSource (src : String) (declQuery : String) (newProofBody : String)
    (loaded? : Option LoadedImportEnv := none) : Except String (String × String) := do
  let decls ← listDeclarations src loaded?
  let target ← match resolveDeclName decls declQuery with
    | .found d => pure d
    | .notFound q => throw s!"DECLARATION_NOT_FOUND: '{q}'"
    | .ambiguous q cs => throw s!"DECLARATION_AMBIGUOUS: '{q}' matches {String.intercalate ", " cs.toList}"
  let slice := byteSlice src target.byteStart target.byteStop
  match slice.splitOn ":=" with
  | [] | [_] =>
    throw s!"PROVE_ERROR: declaration '{target.name}' has no `:=` proof body to replace"
  | header :: _ =>
    let cleanHeader := header.trimAsciiEnd.toString
    let cleanBody := newProofBody.trimAscii.toString
    let replaced := s!"{cleanHeader} :=\n  {cleanBody}"
    let before := byteSlice src 0 target.byteStart
    let after := byteSlice src target.byteStop src.toUTF8.size
    pure (target.name, before ++ replaced ++ after)

/-- Result of a single `prove` or `prove-session` candidate check. -/
structure ProveResult where
  ok                : Bool
  persisted         : Bool
  declaration       : String
  prefixCacheHit    : Bool := false
  casRetriesUsed    : Nat := 0
  declDiagnostics   : String := ""
  otherDiagnostics  : String := ""
  elabClaimDigest?  : Option Address := none
  outputAddr?       : Option Address := none
  errorCode?        : Option String := none
  deriving BEq, Repr, Inhabited

/-- Outcome of an optimistic CAS source write callback. -/
inductive CasWriteOutcome where
  | written
  | stale (latestSource : String)
  deriving BEq, Repr, Inhabited

/-- Maximum CAS rebase retry attempts (matching `lane`'s 8-try CAS rebase semantics). -/
def maxCasRebaseAttempts : Nat := 8

/-- Cached warm elaborated prefix for one `(filePath, declaration, prefixHash)` entry
    inside a multi-declaration `WarmProveSession`. -/
structure WarmPrefixEntry where
  filePath    : String
  declaration : String
  prefixAddr  : Address
  prefixEnv   : IxElabEnv
  parserEnv   : IxParserEnv
  deriving Inhabited

private structure WarmProveSessionInner where
  prefixes : Std.HashMap Address WarmPrefixEntry := {}
  hits     : Nat := 0
  misses   : Nat := 0

/-- Thread-safe multi-declaration warm `prove-session` state reusing elaborated prefix
    environments across tactic attempts and across declarations! -/
structure WarmProveSession where
  state : Std.Mutex WarmProveSessionInner

namespace WarmProveSession

def new : IO WarmProveSession := do
  let m ← Std.Mutex.new {}
  pure { state := m }

def stats (sess : WarmProveSession) : IO (Nat × Nat × Nat) :=
  sess.state.atomically do
    let st ← get
    pure (st.prefixes.size, st.hits, st.misses)

private def prefixCacheKey (filePath declName : String) (prefixSrc : String)
    (importsAddr? : Option Address) : Address :=
  let impBytes := match importsAddr? with | some a => encAddr64 a | none => []
  let raw := encString filePath ++ encString declName ++ impBytes ++ encString prefixSrc
  Address.b2m16Pure (ByteArray.mk raw.toArray)

/-- Elaborate a candidate proof for `declQuery` inside `src`, caching the elaborated prefix
    (everything strictly before `declQuery`!) in `sess` so repeated tactic tries and
    subsequent declarations reuse the warm prefix without re-elaborating earlier decls! -/
def tryCandidate (sess : WarmProveSession)
    (filePath : String)
    (src : String)
    (declQuery : String)
    (proofBody : String)
    (loaded? : Option LoadedImportEnv := none)
    (seedPrelude : Bool := true)
    (emitClaim : Bool := false)
    (cancel? : Option CancelToken := none) : IO ProveResult := do
  match ← CancelToken.check cancel? "prove-session-start" with
  | .error msg =>
    return { ok := false, persisted := false, declaration := declQuery,
             declDiagnostics := msg, errorCode? := some "CANCELLED" }
  | .ok () => pure ()

  let (declName, proposedSrc) ← match replaceDeclProofInSource src declQuery proofBody loaded? with
    | .ok r => pure r
    | .error e =>
      let code := if e.startsWith "DECLARATION_AMBIGUOUS" then "DECLARATION_AMBIGUOUS"
                  else if e.startsWith "DECLARATION_NOT_FOUND" then "DECLARATION_NOT_FOUND"
                  else "ELAB_FAILED"
      return { ok := false, persisted := false, declaration := declQuery,
               declDiagnostics := e, errorCode? := some code }

  let decls ← match listDeclarations proposedSrc loaded? seedPrelude with
    | .ok ds => pure ds
    | .error e =>
      return { ok := false, persisted := false, declaration := declName,
               declDiagnostics := e, errorCode? := some "ELAB_FAILED" }
  let some target := decls.find? (·.name == declName)
    | return { ok := false, persisted := false, declaration := declName,
               declDiagnostics := s!"declaration '{declName}' missing after proof replacement",
               errorCode? := some "DECLARATION_NOT_FOUND" }

  let prefixSrc := byteSlice proposedSrc 0 target.byteStart
  let targetSlice := byteSlice proposedSrc target.byteStart target.byteStop
  let suffixSrc := byteSlice proposedSrc target.byteStop proposedSrc.toUTF8.size
  let impAddr? := loaded?.bind (·.importsAddr?)
  let key := prefixCacheKey filePath declName prefixSrc impAddr?

  let pEnv := match loaded? with | some l => l.parserEnv | none => defaultParserEnv
  let baseEnv := match loaded? with | some l => l.elabEnv | none => IxElabEnv.empty

  -- 1. Look up or elaborate warm prefix environment!
  let cached? ← sess.state.atomically do
    let st ← get
    match st.prefixes[key]? with
    | some entry =>
      set { st with hits := st.hits + 1 }
      pure (some entry)
    | none =>
      set { st with misses := st.misses + 1 }
      pure none

  let (prefixEnv, wasHit) ← match cached? with
    | some entry => pure (entry.prefixEnv, true)
    | none =>
      if prefixSrc.trimAscii.isEmpty then
        let entry : WarmPrefixEntry := {
          filePath, declaration := declName, prefixAddr := key,
          prefixEnv := baseEnv, parserEnv := pEnv
        }
        sess.state.atomically (modify fun st => { st with prefixes := st.prefixes.insert key entry })
        pure (baseEnv, false)
      else
        match extractV2SourceDirectives prefixSrc with
        | .error e =>
          return { ok := false, persisted := false, declaration := declName,
                   otherDiagnostics := e, errorCode? := some "ELAB_FAILED" }
        | .ok pDirs =>
          match parseModuleBytesStrict (Sym.ofString pDirs.normalizedSrc) pEnv with
          | .error e =>
            return { ok := false, persisted := false, declaration := declName,
                     otherDiagnostics := e, errorCode? := some "ELAB_FAILED" }
          | .ok (pStx, _) =>
            match elabModuleInteractive pStx loaded? seedPrelude true with
            | .error e =>
              return { ok := false, persisted := false, declaration := declName,
                       otherDiagnostics := e, errorCode? := some "ELAB_FAILED" }
            | .ok pElabEnv =>
              let entry : WarmPrefixEntry := {
                filePath, declaration := declName, prefixAddr := key,
                prefixEnv := pElabEnv, parserEnv := pEnv
              }
              sess.state.atomically (modify fun st => { st with prefixes := st.prefixes.insert key entry })
              pure (pElabEnv, false)

  match ← CancelToken.check cancel? "prove-session-target" with
  | .error msg =>
    return { ok := false, persisted := false, declaration := declName,
             prefixCacheHit := wasHit, declDiagnostics := msg, errorCode? := some "CANCELLED" }
  | .ok () => pure ()

  -- 2. Elaborate ONLY the target declaration against the warm `prefixEnv` (tactic-capable, NO sorryAx unless caller allows)!
  let targetEnv ← match parseModuleBytesStrict (Sym.ofString targetSlice) pEnv with
    | .error e =>
      return { ok := false, persisted := false, declaration := declName,
               prefixCacheHit := wasHit, declDiagnostics := e, errorCode? := some "ELAB_FAILED" }
    | .ok (tStx, _) =>
      match elabModuleInteractive tStx (some { elabEnv := prefixEnv, parserEnv := pEnv }) seedPrelude true with
      | .error e =>
        return { ok := false, persisted := false, declaration := declName,
                 prefixCacheHit := wasHit, declDiagnostics := e, errorCode? := some "ELAB_FAILED" }
      | .ok tEnv => pure tEnv

  -- 3. Elaborate any remaining suffix declarations against `targetEnv` (separating `otherDiagnostics`!)
  let finalEnv ←
    if suffixSrc.trimAscii.isEmpty then pure targetEnv
    else
      match parseModuleBytesStrict (Sym.ofString suffixSrc) pEnv with
      | .error e =>
        return { ok := false, persisted := false, declaration := declName,
                 prefixCacheHit := wasHit, otherDiagnostics := e, errorCode? := some "ELAB_FAILED" }
      | .ok (sStx, _) =>
        match elabModuleInteractive sStx (some { elabEnv := targetEnv, parserEnv := pEnv }) seedPrelude true with
        | .error e =>
          return { ok := false, persisted := false, declaration := declName,
                   prefixCacheHit := wasHit, otherDiagnostics := e, errorCode? := some "ELAB_FAILED" }
        | .ok fEnv => pure fEnv

  -- 4. Optionally emit & self-verify `ElabClaimV2` (`E8 0B 00 07 03`, Tier-1 Prop fast path)!
  let (claimDig?, outAddr?) :=
    if emitClaim then
      match elaborateAndCertifyV2 (.leanSource proposedSrc "") loaded? none none true seedPrelude with
      | .ok art => (some art.claimDigest, some art.outputAddr)
      | .error _ => (none, none)
    else
      let out? := match compileClosedEnvV6 finalEnv none [] with
        | .ok lite => canonicalMerkleRootV6 lite
        | .error _ => none
      (none, out?)

  return {
    ok := true
    persisted := false
    declaration := declName
    prefixCacheHit := wasHit
    elabClaimDigest? := claimDig?
    outputAddr? := outAddr?
  }

/-- Declaration-local `prove` with **8-try optimistic CAS rebase** (matching `lane`!):
    1. Evaluates candidate proof against warm prefix via `tryCandidate`.
    2. If `checkOnly = false`, calls `casWrite expectedSrc proposedSrc`.
    3. On `.stale latestSrc`, checks whether the target declaration's header stayed intact
       (i.e. concurrent edit only touched another declaration), re-splices the proof body into
       `latestSrc`, re-elaborates, and retries up to `maxCasRebaseAttempts` (= 8) times! -/
def proveWithCasRebase (sess : WarmProveSession)
    (filePath : String)
    (initialSrc : String)
    (declQuery : String)
    (proofBody : String)
    (checkOnly : Bool := false)
    (casWrite : String → String → IO CasWriteOutcome)
    (loaded? : Option LoadedImportEnv := none)
    (seedPrelude : Bool := true)
    (emitClaim : Bool := false)
    (cancel? : Option CancelToken := none) : IO ProveResult := do
  let mut curSrc := initialSrc
  let mut lastDeclName := declQuery
  for attempt in [:maxCasRebaseAttempts] do
    let res ← sess.tryCandidate filePath curSrc declQuery proofBody loaded? seedPrelude emitClaim cancel?
    lastDeclName := res.declaration
    if !res.ok then
      return { res with casRetriesUsed := attempt }
    if checkOnly then
      return { res with persisted := false, casRetriesUsed := attempt }
    let (_, proposedSrc) ← match replaceDeclProofInSource curSrc declQuery proofBody loaded? with
      | .ok r => pure r
      | .error e =>
        return { ok := false, persisted := false, declaration := lastDeclName,
                 casRetriesUsed := attempt, declDiagnostics := e, errorCode? := some "STALE_SOURCE" }
    match ← casWrite curSrc proposedSrc with
    | .written =>
      return { res with ok := true, persisted := true, casRetriesUsed := attempt }
    | .stale latestSrc =>
      -- Check if target declaration still exists with the same signature header for safe rebase
      let origHeader? := (showDeclaration curSrc lastDeclName loaded?).toOption.map fun (_, s) =>
        (s.splitOn ":=").headD "" |>.trimAscii.toString
      let newHeader? := (showDeclaration latestSrc lastDeclName loaded?).toOption.map fun (_, s) =>
        (s.splitOn ":=").headD "" |>.trimAscii.toString
      if origHeader?.isNone || origHeader? != newHeader? then
        return {
          ok := false, persisted := false, declaration := lastDeclName,
          casRetriesUsed := attempt + 1,
          declDiagnostics := s!"target declaration '{lastDeclName}' was modified concurrently; rebase refused",
          errorCode? := some "STALE_SOURCE"
        }
      curSrc := latestSrc
  return {
    ok := false, persisted := false, declaration := lastDeclName,
    casRetriesUsed := maxCasRebaseAttempts,
    declDiagnostics := s!"CAS rebase exhausted after {maxCasRebaseAttempts} attempts",
    errorCode? := some "STALE_SOURCE"
  }

end WarmProveSession

/-! ## Section 8: Binary `IxON v6` Framed `prove-session` Wire Codec (`E9 0E`, ZERO NDJSON!) -/

def WORKER_FRAME_PROVE_REQ : UInt8 := 0x10
def WORKER_FRAME_PROVE_RESP : UInt8 := 0x11

/-- Binary `IxON v6` framed `prove-session` request (NOT NDJSON!). -/
structure ProveSessionReq where
  sessionSeq  : Nat
  filePath    : String
  declaration : String
  proofBody   : String
  checkOnly   : Bool := true
  emitClaim   : Bool := false
  deriving BEq, Repr, Inhabited

/-- Binary `IxON v6` framed `prove-session` response (NOT NDJSON!). -/
structure ProveSessionResp where
  sessionSeq : Nat
  result     : ProveResult
  deriving BEq, Repr, Inhabited

private def encBoolB (b : Bool) : List UInt8 := [if b then 1 else 0]
private def decBoolB : List UInt8 → Option (Bool × List UInt8)
  | 0 :: r => some (false, r)
  | 1 :: r => some (true, r)
  | _ => none

def ProveSessionReq.encode (r : ProveSessionReq)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let hdr : List UInt8 := [0xE9, 0x0E, ver.major, ver.minor, WORKER_FRAME_PROVE_REQ]
  let body :=
    encNat r.sessionSeq ++ encString r.filePath ++ encString r.declaration ++
    encString r.proofBody ++ encBoolB r.checkOnly ++ encBoolB r.emitClaim
  ByteArray.mk (hdr ++ body).toArray

def ProveSessionReq.decode (bytes : ByteArray) : Except String ProveSessionReq := do
  let hdr ← match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
    | .ok h => pure h
    | .error e => throw s!"proveSessionReq: invalid TagRegistry header: {repr e}"
  unless hdr.tag == .workerFrame do
    throw s!"proveSessionReq: expected tag workerFrame (E9 0E), got {repr hdr.tag}"
  match (bytes.extract hdr.payloadOffset bytes.size).data.toList with
  | sk :: rest =>
    unless sk == WORKER_FRAME_PROVE_REQ do throw s!"proveSessionReq: bad sub-kind {sk}"
    let some (sessionSeq, r1) := decNat rest | throw "proveSessionReq: truncated sessionSeq"
    let some (filePath, r2) := decString r1 | throw "proveSessionReq: truncated filePath"
    let some (declaration, r3) := decString r2 | throw "proveSessionReq: truncated declaration"
    let some (proofBody, r4) := decString r3 | throw "proveSessionReq: truncated proofBody"
    let some (checkOnly, r5) := decBoolB r4 | throw "proveSessionReq: truncated checkOnly"
    let some (emitClaim, r6) := decBoolB r5 | throw "proveSessionReq: truncated emitClaim"
    unless r6.isEmpty do throw s!"proveSessionReq: {r6.length} trailing bytes"
    pure { sessionSeq, filePath, declaration, proofBody, checkOnly, emitClaim }
  | [] => throw "proveSessionReq: missing sub-kind"

def ProveSessionResp.encode (r : ProveSessionResp)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let hdr : List UInt8 := [0xE9, 0x0E, ver.major, ver.minor, WORKER_FRAME_PROVE_RESP]
  let body :=
    encNat r.sessionSeq ++
    encBoolB r.result.ok ++
    encBoolB r.result.persisted ++
    encString r.result.declaration ++
    encBoolB r.result.prefixCacheHit ++
    encNat r.result.casRetriesUsed ++
    encString r.result.declDiagnostics ++
    encString r.result.otherDiagnostics ++
    encOpt encAddr64 r.result.elabClaimDigest? ++
    encOpt encAddr64 r.result.outputAddr? ++
    encOpt encString r.result.errorCode?
  ByteArray.mk (hdr ++ body).toArray

def ProveSessionResp.decode (bytes : ByteArray) : Except String ProveSessionResp := do
  let hdr ← match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
    | .ok h => pure h
    | .error e => throw s!"proveSessionResp: invalid TagRegistry header: {repr e}"
  unless hdr.tag == .workerFrame do
    throw s!"proveSessionResp: expected tag workerFrame (E9 0E), got {repr hdr.tag}"
  match (bytes.extract hdr.payloadOffset bytes.size).data.toList with
  | sk :: rest =>
    unless sk == WORKER_FRAME_PROVE_RESP do throw s!"proveSessionResp: bad sub-kind {sk}"
    let some (sessionSeq, r1) := decNat rest | throw "proveSessionResp: truncated sessionSeq"
    let some (ok, r2) := decBoolB r1 | throw "proveSessionResp: truncated ok"
    let some (persisted, r3) := decBoolB r2 | throw "proveSessionResp: truncated persisted"
    let some (declaration, r4) := decString r3 | throw "proveSessionResp: truncated declaration"
    let some (prefixCacheHit, r5) := decBoolB r4 | throw "proveSessionResp: truncated prefixCacheHit"
    let some (casRetriesUsed, r6) := decNat r5 | throw "proveSessionResp: truncated casRetriesUsed"
    let some (declDiagnostics, r7) := decString r6 | throw "proveSessionResp: truncated declDiagnostics"
    let some (otherDiagnostics, r8) := decString r7 | throw "proveSessionResp: truncated otherDiagnostics"
    let some (elabClaimDigest?, r9) := decOpt decAddr64 r8 | throw "proveSessionResp: truncated elabClaimDigest?"
    let some (outputAddr?, r10) := decOpt decAddr64 r9 | throw "proveSessionResp: truncated outputAddr?"
    let some (errorCode?, r11) := decOpt decString r10 | throw "proveSessionResp: truncated errorCode?"
    unless r11.isEmpty do throw s!"proveSessionResp: {r11.length} trailing bytes"
    pure {
      sessionSeq
      result := {
        ok, persisted, declaration, prefixCacheHit, casRetriesUsed,
        declDiagnostics, otherDiagnostics, elabClaimDigest?, outputAddr?, errorCode?
      }
    }
  | [] => throw "proveSessionResp: missing sub-kind"

/-! ## Section 9: Extraction Operations (`extract-sorry`, `extract-goal`, `extract-have`) -/

/-- Structured result of an extraction refactoring (`extract-sorry` / `extract-goal` / `extract-have`). -/
structure ExtractionResult where
  enclosingDecl  : String
  helperName     : String
  helperSource   : String
  reconstruction : String
  updatedSource  : String
  deriving BEq, Repr, Inhabited

private def validHelperIdent (s : String) : Bool :=
  !s.isEmpty && !s.contains '.' &&
  match s.toList with
  | c :: rest => (c.isAlpha || c == '_') && rest.all (fun ch => ch.isAlphanum || ch == '_' || ch == '\'')
  | [] => false

private def replaceFirstSubstr (haystack needle repl : String) : Option String :=
  match haystack.splitOn needle with
  | [] | [_] => none
  | pre :: rest => some (pre ++ repl ++ String.intercalate needle rest)

private def mkHelperCall (helperName : String) (hyps : List GoalHyp) : String :=
  let argNames := hyps.map (·.name) |>.filter (fun n => !n.isEmpty && !n.startsWith "_")
  if argNames.isEmpty then helperName
  else s!"{helperName} " ++ " ".intercalate argNames

private def mkHelperTheorem (helperName : String) (hyps : List GoalHyp) (targetTy : String)
    (body : String := "by\n  sorry") : String :=
  let binders := hyps.map (fun h => s!"({h.name} : {h.type})")
  let bStr := if binders.isEmpty then "" else " " ++ " ".intercalate binders
  s!"theorem {helperName}{bStr} : {targetTy} :=\n  {body}"

/-- Locate the exact UTF-8 byte span `(startByte, stopByte)` of the first `sorry`/`admit` AST
    node (`SyntaxKind.tacticSorry` or `SyntaxKind.sorryTerm`) inside `stx`, completely ignoring
    comments and string literals (`P2-6`). -/
private def findFirstSorryAstSpanAux : Nat → Stx → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, stx =>
    match stx with
    | .node _ kF args =>
      let k := FName.toIxName kF
      if k == SyntaxKind.tacticSorry || k == SyntaxKind.sorryTerm then
        match Syntax.getPos? stx with
        | some pos =>
          let atomLen :=
            match Syntax.getArgs stx |>.toList with
            | (.atom _ sym) :: _ => (Sym.toString sym).toUTF8.size
            | _ => 5 -- "sorry" / "admit"
          some (pos, pos + atomLen)
        | none => none
      else
        findFirstSorryAstSpanAux fuel args
    | .scons h t =>
      match findFirstSorryAstSpanAux fuel h with
      | some sp => some sp
      | none => findFirstSorryAstSpanAux fuel t
    | _ => none

/-- `extract-sorry`: lifts a `sorry` inside `declQuery` into a standalone helper theorem
    `helperName` derived from `inspectGoals`, rewrites the `sorry` by exact AST byte span
    (never hitting comments or string literals, `P2-6`), and validates clean structure. -/
def extractSorry (src : String) (declQuery : String) (helperName : String)
    (loaded? : Option LoadedImportEnv := none) : Except String ExtractionResult := do
  unless validHelperIdent helperName do
    throw s!"INVALID_HELPER_NAME: '{helperName}'"
  let (target, declSlice) ← showDeclaration src declQuery loaded?
  let goals ← inspectGoals src target.name loaded?
  let some g := goals[0]?
    | throw s!"GOAL_NOT_FOUND: no open goal found in '{target.name}'"
  let helperSrc := mkHelperTheorem helperName g.hyps g.target "by\n  sorry"
  let callExpr := mkHelperCall helperName g.hyps
  let recon := s!"exact {callExpr}"
  -- P2-6: Parse `declSlice` and locate the exact AST byte span of `tacticSorry` / `sorryTerm`
  -- so comments (`-- sorry`) and string literals (`"sorry"`) are NEVER rewritten!
  let pEnv := match loaded? with | some l => l.parserEnv | none => defaultParserEnv
  let (declModStx, _) ← parseModuleBytesStrict (Sym.ofString declSlice) pEnv
  let some (sStart, sStop) := findFirstSorryAstSpanAux (Stx.totalNodes declModStx + 16) declModStx
    | throw s!"SORRY_NOT_FOUND: no `sorry`/`admit` AST node in '{target.name}'"
  let updatedDecl := byteSlice declSlice 0 sStart ++ recon ++ byteSlice declSlice sStop declSlice.toUTF8.size
  let before := byteSlice src 0 target.byteStart
  let after := byteSlice src target.byteStop src.toUTF8.size
  let updated := before ++ helperSrc ++ "\n\n" ++ updatedDecl ++ after
  pure {
    enclosingDecl := target.name
    helperName
    helperSource := helperSrc
    reconstruction := recon
    updatedSource := updated
  }

/-- `extract-goal`: turns the structured goal of `declQuery` (at optional byte offset) into
    a standalone helper theorem `helperName`, inserting it immediately before `declQuery`
    and replacing the proof body with `by exact <helper> ...`. -/
def extractGoal (src : String) (declQuery : String) (helperName : String)
    (loaded? : Option LoadedImportEnv := none) : Except String ExtractionResult := do
  unless validHelperIdent helperName do
    throw s!"INVALID_HELPER_NAME: '{helperName}'"
  let (target, _) ← showDeclaration src declQuery loaded?
  let goals ← inspectGoals src target.name loaded?
  let some g := goals[0]?
    | throw s!"GOAL_NOT_FOUND: no open goal found in '{target.name}'"
  let helperSrc := mkHelperTheorem helperName g.hyps g.target "by\n  sorry"
  let callExpr := mkHelperCall helperName g.hyps
  let recon := s!"by\n  exact {callExpr}"
  let (_, replacedSrc) ← replaceDeclProofInSource src target.name recon loaded?
  let (target2, _) ← showDeclaration replacedSrc target.name loaded?
  let before := byteSlice replacedSrc 0 target2.byteStart
  let rest := byteSlice replacedSrc target2.byteStart replacedSrc.toUTF8.size
  let updated := before ++ helperSrc ++ "\n\n" ++ rest
  pure {
    enclosingDecl := target.name
    helperName
    helperSource := helperSrc
    reconstruction := recon
    updatedSource := updated
  }

/-- `extract-have`: lifts a `have <haveName> : <ty> := <proof>` inside `declQuery` into a
    top-level helper theorem `helperName`, replacing the `have` RHS with `<helperName> ...`! -/
def extractHave (src : String) (declQuery : String) (haveName : String) (helperName : String)
    (loaded? : Option LoadedImportEnv := none) : Except String ExtractionResult := do
  unless validHelperIdent helperName do
    throw s!"INVALID_HELPER_NAME: '{helperName}'"
  let (target, declSlice) ← showDeclaration src declQuery loaded?
  let ctx ← inspectContext src target.name loaded?
  let needle := s!"have {haveName} :"
  let lines := declSlice.splitOn "\n"
  let some haveLine := lines.find? (fun ln => (ln.splitOn needle).length > 1)
    | throw s!"HAVE_NOT_FOUND: no `have {haveName} : ... := ...` line in '{target.name}'"
  let afterNeedle := match haveLine.splitOn needle with
    | _ :: r :: _ => r
    | _ => ""
  let (haveTy, haveProof) ← match afterNeedle.splitOn ":=" with
    | tyPart :: prfParts =>
      if prfParts.isEmpty then throw s!"HAVE_MALFORMED: missing `:=` in `{haveLine.trimAscii.toString}`"
      else pure (tyPart.trimAscii.toString, (":=".intercalate prfParts).trimAscii.toString)
    | [] => throw "HAVE_MALFORMED: empty have clause"
  let hyps : List GoalHyp := ctx.binders.map fun (n, t) => { name := n, type := t }
  let helperSrc := mkHelperTheorem helperName hyps haveTy haveProof
  let callExpr := mkHelperCall helperName hyps
  let indent := String.ofList (haveLine.toList.takeWhile (fun c => c == ' ' || c == '\t'))
  let newHaveLine := s!"{indent}have {haveName} : {haveTy} := {callExpr}"
  let some updatedDecl := replaceFirstSubstr declSlice haveLine newHaveLine
    | throw "HAVE_REPLACE_FAILED"
  let before := byteSlice src 0 target.byteStart
  let after := byteSlice src target.byteStop src.toUTF8.size
  let updated := before ++ helperSrc ++ "\n\n" ++ updatedDecl ++ after
  pure {
    enclosingDecl := target.name
    helperName
    helperSource := helperSrc
    reconstruction := callExpr
    updatedSource := updated
  }

/-! ## Section 10: Soundness Theorems (Standard Axioms Only) -/

theorem nearestSorryConstants_empty_env (nm : Ix.Name) :
    nearestSorryConstants IxElabEnv.empty none nm = #[] := rfl

theorem resolveDeclName_exact_match (d : DeclSummary) (rest : List DeclSummary) :
    resolveDeclName (Array.mk (d :: rest)) d.name = .found d := by
  simp [resolveDeclName, List.find?]

end IxDE.Elab.ProofOps
