import IxDE.PreIxon.Core
import IxDE.Store.Core
import Ix.Frontend.VerifyElabV2
import Ix.Frontend.Elab.ImportBridge
import Ix.Frontend.Format

/-!
# `IxDE.Elab.PreIxonBridge` — Dual Frontend (`.lean` & `PreIxon` `.ixp`) → `VerifyElabV2`

Upgrades `IxOS.SelfHost.PreIxonToElab` onto **`Ix 0.7` ("Gauss")**:
1. Bridges **`IxDE.PreIxon.PreModule`** (`64 B` `B2M16`, `E9 1D` binary or in-memory AST)
   AND Lean `.lean` surface text directly into **`Ix.Frontend.VerifyElabV2`** and
   **`Ix.Frontend.Elab.ImportBridge.LoadedImportEnv`**.
2. Preserves α-invariance (resolving de Bruijn `PreExpr.var idx` to collision-free local names),
   supports all 12 `PreExpr` constructors + extensible `PreExpr.form` (`Core.match`, `Core.if`,
   `Core.dite`, `Core.binOp`, `Core.unaryOp`, `Core.struct`, `Core.anonCtor`, `Core.tuple`,
   `Core.list`, `Core.have`, `Core.letRec`, `Core.by` + `Tactic.{rfl,trivial,assumption,done,
   exact,intro,apply,simp,constructor,sorry}`), and resolves `64 B` `B2M16` `PreRef.hash`
   references cleanly.
3. Emits `ImportManifestV2` + `ElabClaimV2` (`E8 0B 00 07 03`, Tier-1 `Prop` proof-irrelevance
   fast path via `ProofWitnessBundleV2`) and verifies via `verifyStandaloneElabV2` and
   `verifyPairedElabV2`!

100% pure, total, zero JSON, zero `sorry`, zero `partial`, zero `unsafe`.
-/

set_option autoImplicit false

namespace IxDE.Elab.PreIxonBridge

open _root_.Ix
open _root_.Ix.ClaimV1
open _root_.Ix.Frontend
open _root_.Ix.Frontend.Parser
open _root_.Ix.Frontend.Elab
open _root_.Ix.Frontend.Elab.ImportBridge
open _root_.Ix.Frontend.ImportManifest
open _root_.Ix.Frontend.ImportManifestV2
open _root_.Ix.Frontend.Visibility
open _root_.Ix.Frontend.VerifyElabV1
open _root_.Ix.Frontend.VerifyElabV2
open _root_.Ix.Frontend.Circuit.IxonLiteV6
open _root_.Ix.IxonV6.RoleTableV6
open IxDE.PreIxon

/-! ## Section 1: Name & Local-Scope Helpers -/

private def splitDotsAux : List Char → List Char → List String → List String
  | [], cur, acc =>
    let part := String.ofList cur.reverse
    let acc' := if part.isEmpty && acc.isEmpty then [] else part :: acc
    acc'.reverse
  | '.' :: rest, cur, acc =>
    splitDotsAux rest [] (String.ofList cur.reverse :: acc)
  | c :: rest, cur, acc =>
    splitDotsAux rest (c :: cur) acc

def ixNameOfString (s : String) : Ix.Name :=
  if s.isEmpty then Ix.Frontend.Name.mkAnon
  else Ix.Frontend.Name.fromComponents (splitDotsAux s.toList [] [])

private def startsWithUnderscoreV (s : String) : Bool :=
  match s.toList with
  | '_' :: 'v' :: _ => true
  | _ => false

private def hasDot (s : String) : Bool :=
  s.toList.any (· == '.')

private def mkFreshLocalName (raw : String) (env : List String) : String :=
  if !raw.isEmpty && raw != "_" && !hasDot raw && !startsWithUnderscoreV raw && !env.contains raw then
    raw
  else
    s!"_v{env.length}"

private def lookupLocalEnv : List String → Nat → Option String
  | [], _ => none
  | nm :: _, 0 => some nm
  | _ :: rest, idx + 1 => lookupLocalEnv rest idx

private def mkEmptyValPref : Stx := Syntax.mkNode SyntaxKind.valuePrefix #[]
private def mkEmptyBinderPref : Stx := Syntax.mkNode SyntaxKind.binderPrefix #[]
private def mkEmptyNull : Stx := Syntax.mkNullNode #[]
private def mkAtom (s : String) : Stx := Syntax.mkSimpleAtom s
private def mkIdent (s : String) : Stx := Syntax.mkSimpleIdent (ixNameOfString s)

private def stripPrefix? (pfx s : String) : Option String :=
  let rec go : List Char → List Char → Option (List Char)
    | [], cs => some cs
    | p :: ps, c :: cs => if p == c then go ps cs else none
    | _ :: _, [] => none
  match go pfx.toList s.toList with
  | some rest => some (String.ofList rest)
  | none => none

private def lookupAddrName? (addrMap : List (Address × String)) (a : Address) : Option String :=
  (addrMap.find? (fun p => p.1 == a)).map Prod.snd

/-! ## Section 2: Universe Levels (`PreLevel → Stx`) -/

private def peelLevelSucc : PreLevel → Nat → PreLevel × Nat
  | .succ l, k => peelLevelSucc l (k + 1)
  | l, k => (l, k)

def lowerPreLevelToStx : Nat → PreLevel → Stx
  | 0, _ => Syntax.mkNode SyntaxKind.levelLit #[mkAtom "0"]
  | fuel + 1, l =>
    match l with
    | .zero => Syntax.mkNode SyntaxKind.levelLit #[mkAtom "0"]
    | .param nm => mkIdent nm
    | .hole => mkIdent "_"
    | .succ _ =>
      let (base, k) := peelLevelSucc l 0
      match base with
      | .zero => Syntax.mkNode SyntaxKind.levelLit #[mkAtom (toString k)]
      | _ =>
        let baseStx := lowerPreLevelToStx fuel base
        let offNode := Syntax.mkNode SyntaxKind.numLit #[mkAtom (toString k)]
        Syntax.mkNode SyntaxKind.levelAdd #[baseStx, mkAtom "+", offNode]
    | .max a b =>
      Syntax.mkNode SyntaxKind.levelMax
        #[mkAtom "max", Syntax.mkNullNode #[lowerPreLevelToStx fuel a, lowerPreLevelToStx fuel b]]
    | .imax a b =>
      Syntax.mkNode SyntaxKind.levelIMax
        #[mkAtom "imax", Syntax.mkNullNode #[lowerPreLevelToStx fuel a, lowerPreLevelToStx fuel b]]

private def lowerPreLevelsToStx (fuel : Nat) : List PreLevel → List Stx → Array Stx
  | [], rev => Array.mk rev.reverse
  | l :: rest, rev => lowerPreLevelsToStx fuel rest (lowerPreLevelToStx fuel l :: rev)

/-! ## Section 3: First-Order Expression & Extensible `form` Lowering (`PreExpr → Stx`) -/

private abbrev LowerExprFn := List String → PreExpr → Except String Stx

private def binderKindOfInfo : IxDE.PreIxon.BinderInfo → Ix.Name
  | .default => SyntaxKind.explicitBinder
  | .implicit => SyntaxKind.implicitBinder
  | .strictImplicit => SyntaxKind.strictImplicitBinder
  | .instImplicit => SyntaxKind.instBinder

private def lowerBindersToStxGo (lowerExpr : LowerExprFn) :
    List String → List PreBinder → List Stx → Except String (Array Stx × List String)
  | env, [], rev => .ok (Array.mk rev.reverse, env)
  | env, .mk rawNm bi ty? :: rest, rev => do
    let nm := mkFreshLocalName rawNm env
    let tyNode ← match ty? with
      | none => .ok mkEmptyNull
      | some ty => lowerExpr env ty
    let bStx := Syntax.mkNode (binderKindOfInfo bi)
      #[mkEmptyBinderPref, Syntax.mkNullNode #[mkIdent nm], mkEmptyValPref, tyNode]
    lowerBindersToStxGo lowerExpr (nm :: env) rest (bStx :: rev)

private def lowerExprListToStx (lowerExpr : LowerExprFn) (env : List String) :
    List PreExpr → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | e :: rest, rev => do
    let s ← lowerExpr env e
    lowerExprListToStx lowerExpr env rest (s :: rev)

private def lowerFormExprSeq (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | .expr e :: rest, rev => do
    let s ← lowerExpr env e
    lowerFormExprSeq lowerExpr env rest (s :: rev)
  | _ :: _, _ => .error "preixon-bridge: expected expression item in form sequence"

private def freshPatBinders (env : List String) :
    List PreBinder → List String → List Stx → List Stx × List String
  | [], _, rev => (rev.reverse, env)
  | .mk rawNm _ _ :: rest, curEnv, rev =>
    let nm := mkFreshLocalName rawNm curEnv
    freshPatBinders (nm :: curEnv) rest (nm :: curEnv) (mkIdent nm :: rev)

private def foldAppStxList (head : Stx) : List Stx → Stx
  | [] => head
  | a :: rest => foldAppStxList (Syntax.mkNode SyntaxKind.appTerm #[head, a]) rest

private def lowerMatchArmToStx (lowerExpr : LowerExprFn) (env : List String)
    (arm : FormArg) : Except String Stx :=
  match arm with
  | .kv "ctor" (.seq [.tag ctorNm, .bind patBs (.expr rhs)]) => do
    let (patIdStxs, env') := freshPatBinders env patBs env []
    let patStx := foldAppStxList (mkIdent ctorNm) patIdStxs
    let rhsStx ← lowerExpr env' rhs
    pure (Syntax.mkNode SyntaxKind.matchAlt
      #[mkAtom "|", Syntax.mkNullNode #[patStx], mkAtom "=>", rhsStx])
  | .kv "anon" (.bind patBs (.expr rhs)) => do
    let (patIdStxs, env') := freshPatBinders env patBs env []
    let patStx := Syntax.mkNode SyntaxKind.anonCtor
      #[mkAtom "⟨", Syntax.mkNullNode (Array.mk patIdStxs), mkAtom "⟩"]
    let rhsStx ← lowerExpr env' rhs
    pure (Syntax.mkNode SyntaxKind.matchAlt
      #[mkAtom "|", Syntax.mkNullNode #[patStx], mkAtom "=>", rhsStx])
  | .kv "wild" (.expr rhs) => do
    let rhsStx ← lowerExpr env rhs
    let patStx := Syntax.mkNode SyntaxKind.holeTerm #[mkAtom "_"]
    pure (Syntax.mkNode SyntaxKind.matchAlt
      #[mkAtom "|", Syntax.mkNullNode #[patStx], mkAtom "=>", rhsStx])
  | .kv "var" (.bind [PreBinder.mk rawNm _ _] (.expr rhs)) => do
    let nm := mkFreshLocalName rawNm env
    let rhsStx ← lowerExpr (nm :: env) rhs
    pure (Syntax.mkNode SyntaxKind.matchAlt
      #[mkAtom "|", Syntax.mkNullNode #[mkIdent nm], mkAtom "=>", rhsStx])
  | _ => .error "preixon-bridge: malformed Core.match arm"

private def lowerMatchArmsToStx (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | a :: rest, rev => do
    let s ← lowerMatchArmToStx lowerExpr env a
    lowerMatchArmsToStx lowerExpr env rest (s :: rev)

private def lowerStructAssignsToStx (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | .kv fName (.expr v) :: rest, rev => do
    let vStx ← lowerExpr env v
    let node := Syntax.mkNode SyntaxKind.structFieldAssign #[mkIdent fName, mkAtom ":=", vStx]
    lowerStructAssignsToStx lowerExpr env rest (node :: rev)
  | _ :: _, _ => .error "preixon-bridge: malformed Core.struct field assignment"

private def refLabel : PreRef → String
  | .name s => s
  | .hash h => "#" ++ hexOfBytes h.hash

private def lowerTagListToIdents : List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | .tag nm :: rest, rev => lowerTagListToIdents rest (mkIdent nm :: rev)
  | _ :: _, _ => .error "preixon-bridge: expected tag identifier in tactic argument list"

private def lowerTacticFormToStx (lowerExpr : LowerExprFn) (env : List String)
    (tacArg : FormArg) : Except String Stx :=
  match tacArg with
  | .expr (.form (.name "Tactic.rfl") []) =>
    .ok (Syntax.mkNode SyntaxKind.tacticRfl #[mkAtom "rfl"])
  | .expr (.form (.name "Tactic.trivial") []) =>
    .ok (Syntax.mkNode SyntaxKind.tacticTrivial #[mkAtom "trivial"])
  | .expr (.form (.name "Tactic.assumption") []) =>
    .ok (Syntax.mkNode SyntaxKind.tacticAssumption #[mkAtom "assumption"])
  | .expr (.form (.name "Tactic.done") []) =>
    .ok (Syntax.mkNode SyntaxKind.tacticDone #[mkAtom "done"])
  | .expr (.form (.name "Tactic.constructor") []) =>
    .ok (Syntax.mkNode SyntaxKind.tacticConstructor #[mkAtom "constructor"])
  | .expr (.form (.name "Tactic.sorry") []) =>
    .ok (Syntax.mkNode SyntaxKind.tacticSorry #[mkAtom "sorry"])
  | .expr (.form (.name "Tactic.exact") [.expr e]) => do
    let eStx ← lowerExpr env e
    pure (Syntax.mkNode SyntaxKind.tacticExact #[mkAtom "exact", eStx])
  | .expr (.form (.name "Tactic.apply") [.expr e]) => do
    let eStx ← lowerExpr env e
    pure (Syntax.mkNode SyntaxKind.tacticApply #[mkAtom "apply", eStx])
  | .expr (.form (.name "Tactic.intro") [.seq tags]) => do
    let ids ← lowerTagListToIdents tags []
    pure (Syntax.mkNode SyntaxKind.tacticIntro #[mkAtom "intro", Syntax.mkNullNode ids])
  | .expr (.form (.name "Tactic.simp") []) =>
    .ok (Syntax.mkNode SyntaxKind.tacticSimp #[mkAtom "simp", mkEmptyNull, mkEmptyNull, mkEmptyNull])
  | .expr (.form head _) =>
    .error s!"preixon-bridge: unknown tactic form '{refLabel head}'"
  | _ => .error "preixon-bridge: malformed tactic entry in Core.by"

private def lowerTacticListToStx (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | t :: rest, rev => do
    let s ← lowerTacticFormToStx lowerExpr env t
    lowerTacticListToStx lowerExpr env rest (s :: rev)

private def lowerFormToStx (lowerExpr : LowerExprFn) (env : List String)
    (head : PreRef) (args : List FormArg) : Except String Stx :=
  match head with
  | .name "Core.match" =>
    match args with
    | [.seq discrs, .seq alts] => do
      let discrStxs ← lowerFormExprSeq lowerExpr env discrs []
      let altStxs ← lowerMatchArmsToStx lowerExpr env alts []
      pure (Syntax.mkNode SyntaxKind.matchTerm
        #[mkAtom "match", Syntax.mkNullNode discrStxs, mkAtom "with", Syntax.mkNullNode altStxs])
    | _ => .error "preixon-bridge: Core.match expects (seq discrs) (seq alts)"
  | .name "Core.if" =>
    match args with
    | [.expr c, .expr t, .expr e] => do
      let cStx ← lowerExpr env c
      let tStx ← lowerExpr env t
      let eStx ← lowerExpr env e
      pure (Syntax.mkNode SyntaxKind.ifTerm
        #[mkAtom "if", mkEmptyNull, cStx, mkAtom "then", tStx, mkAtom "else", eStx])
    | _ => .error "preixon-bridge: Core.if expects 3 expression arguments"
  | .name "Core.dite" =>
    match args with
    | [.expr c, .bind [PreBinder.mk hRaw _ _] (.expr t), .bind [_] (.expr e)] => do
      let hNm := mkFreshLocalName hRaw env
      let cStx ← lowerExpr env c
      let tStx ← lowerExpr (hNm :: env) t
      let eStx ← lowerExpr (hNm :: env) e
      pure (Syntax.mkNode SyntaxKind.ifTerm
        #[mkAtom "if", mkIdent hNm, mkAtom ":", cStx, mkAtom "then", tStx, mkAtom "else", eStx])
    | _ => .error "preixon-bridge: Core.dite expects cond, (bind (h) then), (bind (h) else)"
  | .name "Core.binOp" =>
    match args with
    | [.tag sym, .expr lhs, .expr rhs] => do
      let lStx ← lowerExpr env lhs
      let rStx ← lowerExpr env rhs
      pure (Syntax.mkNode SyntaxKind.binOpTerm #[lStx, mkAtom sym, rStx])
    | _ => .error "preixon-bridge: Core.binOp expects (tag op) lhs rhs"
  | .name "Core.unaryOp" =>
    match args with
    | [.tag sym, .expr arg] => do
      let aStx ← lowerExpr env arg
      pure (Syntax.mkNode SyntaxKind.unaryOpTerm #[mkAtom sym, aStx])
    | _ => .error "preixon-bridge: Core.unaryOp expects (tag op) arg"
  | .name "Core.struct" =>
    match args with
    | [.seq baseItems, .seq assigns] => do
      let baseNode ← match baseItems with
        | [] => .ok mkEmptyNull
        | [.expr b] => do
          let bStx ← lowerExpr env b
          pure (Syntax.mkNullNode #[bStx])
        | _ => .error "preixon-bridge: Core.struct base expects 0 or 1 expr"
      let assignStxs ← lowerStructAssignsToStx lowerExpr env assigns []
      pure (Syntax.mkNode SyntaxKind.structInst
        #[mkAtom "{", baseNode, Syntax.mkNullNode assignStxs, mkAtom "}"])
    | _ => .error "preixon-bridge: Core.struct expects (seq base?) (seq assigns)"
  | .name "Core.anonCtor" =>
    match args with
    | [.seq elems] => do
      let elemStxs ← lowerFormExprSeq lowerExpr env elems []
      pure (Syntax.mkNode SyntaxKind.anonCtor #[mkAtom "⟨", Syntax.mkNullNode elemStxs, mkAtom "⟩"])
    | _ => .error "preixon-bridge: Core.anonCtor expects (seq elems)"
  | .name "Core.tuple" =>
    match args with
    | [.seq []] => .ok (Syntax.mkNode SyntaxKind.tupleTerm #[mkAtom "(", mkAtom ")"])
    | [.seq [.expr e]] => lowerExpr env e
    | [.seq (.expr e0 :: rest)] => do
      let e0Stx ← lowerExpr env e0
      let restStxs ← lowerFormExprSeq lowerExpr env rest []
      pure (Syntax.mkNode SyntaxKind.tupleTerm
        #[mkAtom "(", e0Stx, mkAtom ",", Syntax.mkNullNode restStxs, mkAtom ")"])
    | _ => .error "preixon-bridge: Core.tuple expects (seq elems)"
  | .name "Core.list" =>
    match args with
    | [.seq elems] => do
      let elemStxs ← lowerFormExprSeq lowerExpr env elems []
      pure (Syntax.mkNode SyntaxKind.listLit #[mkAtom "[", Syntax.mkNullNode elemStxs, mkAtom "]"])
    | _ => .error "preixon-bridge: Core.list expects (seq elems)"
  | .name "Core.have" =>
    match args with
    | [.seq tyOpt, .expr val, .bind [PreBinder.mk hRaw _ _] (.expr body)] => do
      let hNm := mkFreshLocalName hRaw env
      let optTyNode ← match tyOpt with
        | [] => .ok mkEmptyNull
        | [.expr ty] => do
          let tyStx ← lowerExpr env ty
          pure (Syntax.mkNullNode #[mkAtom ":", tyStx])
        | _ => .error "preixon-bridge: Core.have type expects 0 or 1 expr"
      let valStx ← lowerExpr env val
      let bodyStx ← lowerExpr (hNm :: env) body
      pure (Syntax.mkNode SyntaxKind.haveTerm
        #[mkAtom "have", mkIdent hNm, optTyNode, mkAtom ":=", valStx, mkAtom ";", bodyStx])
    | _ => .error "preixon-bridge: Core.have expects (seq ty?) val (bind (h) body)"
  | .name "Core.letRec" =>
    match args with
    | [.bind [PreBinder.mk fRaw _ _] (.seq [.bind params (.seq [.seq tyOpt, .expr val]), .expr body])] => do
      let fNm := mkFreshLocalName fRaw env
      let envWithRec := fNm :: env
      let (paramStxs, envP) ← lowerBindersToStxGo lowerExpr envWithRec params []
      let optTyNode ← match tyOpt with
        | [] => .ok mkEmptyNull
        | [.expr ty] => do
          let tyStx ← lowerExpr envP ty
          pure (Syntax.mkNullNode #[mkAtom ":", mkEmptyValPref, tyStx])
        | _ => .error "preixon-bridge: Core.letRec return type expects 0 or 1 expr"
      let valStx ← lowerExpr envP val
      let bodyStx ← lowerExpr envWithRec body
      pure (Syntax.mkNode SyntaxKind.letRecTerm
        #[mkAtom "let", mkAtom "rec", mkEmptyBinderPref, mkIdent fNm,
          Syntax.mkNullNode paramStxs, optTyNode, mkAtom ":=", valStx, mkAtom ";", bodyStx])
    | _ => .error "preixon-bridge: malformed Core.letRec form"
  | .name "Core.by" =>
    match args with
    | [.seq tacs] => do
      let tacStxs ← lowerTacticListToStx lowerExpr env tacs []
      pure (Syntax.mkNode SyntaxKind.byTactic
        #[mkAtom "by", Syntax.mkNode SyntaxKind.tacticSeq tacStxs])
    | _ => .error "preixon-bridge: Core.by expects (seq tactics...)"
  | other =>
    .error s!"preixon-bridge: unknown form '{refLabel other}'"

private def lowerNameRefToStx (fuel : Nat) (isAt : Bool) (s : String) (univs : List PreLevel) :
    Except String Stx :=
  match stripPrefix? "#" s with
  | some hex =>
    if isAt || !univs.isEmpty then
      .error "preixon-bridge: hash reference does not accept @ or universe arguments"
    else
      .ok (Syntax.mkNode SyntaxKind.hashRef #[mkAtom hex])
  | none =>
    let idStx := mkIdent s
    if isAt then
      let uNode := if univs.isEmpty then mkEmptyNull else Syntax.mkNullNode (lowerPreLevelsToStx fuel univs [])
      .ok (Syntax.mkNode SyntaxKind.explicitTerm #[mkAtom "@", idStx, uNode])
    else if univs.isEmpty then
      .ok idStx
    else
      let uNode := Syntax.mkNullNode (lowerPreLevelsToStx fuel univs [])
      .ok (Syntax.mkNode SyntaxKind.explicitTerm #[idStx, uNode])

private def lowerPreRefToStx (addrMap : List (Address × String)) (fuel : Nat) (isAt : Bool)
    (target : PreRef) (univs : List PreLevel) : Except String Stx :=
  match target with
  | .name s => lowerNameRefToStx fuel isAt s univs
  | .hash addr =>
    match lookupAddrName? addrMap addr with
    | some resolvedName => lowerNameRefToStx fuel isAt resolvedName univs
    | none =>
      if isAt || !univs.isEmpty then
        .error "preixon-bridge: raw B2M16 hash reference does not accept @ or universe arguments"
      else
        .ok (Syntax.mkNode SyntaxKind.hashRef #[mkAtom (hexOfBytes addr.hash)])

private def lowerPreArgsExprs : List PreArg → Except String (List PreExpr)
  | [] => .ok []
  | .mk .explicit e :: rest => do
    let tail ← lowerPreArgsExprs rest
    pure (e :: tail)
  | .mk (.named k) _ :: _ =>
    .error s!"preixon-bridge: named application argument '({k} := ...)' not supported in VerifyElabV2 lowering"

def lowerPreExprToStx (addrMap : List (Address × String) := []) :
    Nat → List String → PreExpr → Except String Stx
  | 0, _, _ => .error "preixon-bridge: expression lowering fuel exhausted"
  | fuel + 1, env, expr =>
    let lowerRec : LowerExprFn := lowerPreExprToStx addrMap fuel
    match expr with
    | .var idx =>
      match lookupLocalEnv env idx with
      | some nm => .ok (mkIdent nm)
      | none => .error s!"preixon-bridge: unbound de Bruijn index #{idx} (depth={env.length})"
    | .ref target univs =>
      lowerPreRefToStx addrMap fuel false target univs
    | .sort .zero =>
      .ok (Syntax.mkNode SyntaxKind.propTerm #[mkAtom "Prop"])
    | .sort (.succ .zero) =>
      .ok (Syntax.mkNode SyntaxKind.typeTerm #[mkAtom "Type", mkEmptyNull])
    | .sort (.succ l) =>
      .ok (Syntax.mkNode SyntaxKind.typeTerm #[mkAtom "Type", Syntax.mkNullNode #[lowerPreLevelToStx fuel l]])
    | .sort l =>
      .ok (Syntax.mkNode SyntaxKind.sortTerm #[mkAtom "Sort", Syntax.mkNullNode #[lowerPreLevelToStx fuel l]])
    | .lit (.nat n) =>
      .ok (Syntax.mkNode SyntaxKind.numLit #[mkAtom (toString n)])
    | .lit (.str s) =>
      .ok (Syntax.mkNode SyntaxKind.strLit #[mkAtom s])
    | .lit (.char c) =>
      -- P2-7: Validate Unicode scalar range (reject surrogates 0xD800..0xDFFF and > 0x10FFFF) fail-closed!
      if c.toNat < 0xD800 || (0xE000 ≤ c.toNat && c.toNat ≤ 0x10FFFF) then
        .ok (Syntax.mkNode SyntaxKind.charLit #[mkAtom (String.ofList [Char.ofNat c.toNat])])
      else
        .error s!"preixon-bridge: invalid Unicode scalar value {c.toNat} in char literal"
    | .hole none =>
      .ok (Syntax.mkNode SyntaxKind.holeTerm #[mkAtom "_"])
    | .hole (some holeNm) =>
      -- P2-7: Preserve non-empty named holes (`?name`) or fail closed on malformed hole name
      if holeNm.isEmpty || holeNm == "_" then
        .ok (Syntax.mkNode SyntaxKind.holeTerm #[mkAtom "_"])
      else
        .error s!"preixon-bridge: named hole '?{holeNm}' is not supported by SyntaxKind.holeTerm (fail-closed)"
    | .app explicitAt fn args => do
      let headStx ←
        if explicitAt then
          match fn with
          | .ref target univs => lowerPreRefToStx addrMap fuel true target univs
          | _ => lowerRec env fn
        else
          lowerRec env fn
      let argExprs ← lowerPreArgsExprs args
      let argStxs ← lowerExprListToStx lowerRec env argExprs []
      pure (foldAppStxList headStx argStxs.toList)
    | .lam bs body => do
      let (bStxs, env') ← lowerBindersToStxGo lowerRec env bs []
      let bodyStx ← lowerRec env' body
      pure (Syntax.mkNode SyntaxKind.funTerm #[mkAtom "fun", Syntax.mkNullNode bStxs, mkAtom "=>", bodyStx])
    | .pi bs ret => do
      let (bStxs, env') ← lowerBindersToStxGo lowerRec env bs []
      let retStx ← lowerRec env' ret
      pure (Syntax.mkNode SyntaxKind.forallTerm
        #[mkAtom "forall", Syntax.mkNullNode bStxs, mkAtom ",", mkEmptyValPref, retStx])
    | .letE (.mk rawNm _ ty?) val body => do
      let nm := mkFreshLocalName rawNm env
      let optTyNode ← match ty? with
        | none => .ok mkEmptyNull
        | some ty => do
          let tyStx ← lowerRec env ty
          pure (Syntax.mkNullNode #[mkAtom ":", mkEmptyValPref, tyStx])
      let valStx ← lowerRec env val
      let bodyStx ← lowerRec (nm :: env) body
      pure (Syntax.mkNode SyntaxKind.letTerm
        #[mkAtom "let", mkEmptyBinderPref, mkIdent nm, mkEmptyNull, optTyNode,
          mkAtom ":=", valStx, mkAtom ";", bodyStx])
    | .ann e ty => do
      let eStx ← lowerRec env e
      let tyStx ← lowerRec env ty
      pure (Syntax.mkNode SyntaxKind.typeAscription
        #[mkAtom "(", eStx, mkAtom ":", mkEmptyValPref, tyStx, mkAtom ")"])
    | .proj e (.named f) => do
      let eStx ← lowerRec env e
      pure (Syntax.mkNode SyntaxKind.projTerm #[eStx, mkAtom ".", mkIdent f])
    | .proj e (.idx i) => do
      let eStx ← lowerRec env e
      let idxNode := Syntax.mkNode SyntaxKind.numLit #[mkAtom (toString (i + 1))]
      pure (Syntax.mkNode SyntaxKind.projTerm #[eStx, mkAtom ".", idxNode])
    | .form head formArgs =>
      lowerFormToStx lowerRec env head formArgs

/-! ## Section 4: Top-Level Declarations & `PreModule → Stx` Lowering -/

private def isModifierKeyword (s : String) : Bool :=
  s == "private" || s == "protected" || s == "noncomputable" || s == "partial" || s == "unsafe"

private def splitAttrs : List String → List Stx × List Stx × List Stx
  | [] => ([], [], [])
  | a :: rest =>
    let (mods, exts, derivs) := splitAttrs rest
    match stripPrefix? "deriving:" a with
    | some d => (mods, exts, mkIdent d :: derivs)
    | none =>
      match stripPrefix? "extends:" a with
      | some p => (mods, mkIdent p :: exts, derivs)
      | none =>
        let mNode := if isModifierKeyword a then mkAtom a else mkIdent a
        (mNode :: mods, exts, derivs)

private def mkUnivParamsNode (us : List String) : Stx :=
  let rec go : List String → List Stx → Array Stx
    | [], rev => Array.mk rev.reverse
    | u :: rest, rev => go rest (mkIdent u :: rev)
  Syntax.mkNode SyntaxKind.univParamsKind (go us [])

private def lowerCtorToStx (lowerExpr : LowerExprFn) (envP : List String)
    (c : PreCtor) : Except String Stx := do
  let (cBStxs, envC) ← lowerBindersToStxGo lowerExpr envP c.binders []
  let retNode ← match c.retTy? with
    | none => .ok mkEmptyNull
    | some rt => lowerExpr envC rt
  pure (Syntax.mkNode SyntaxKind.ctorDecl
    #[mkAtom "|", mkIdent c.name, Syntax.mkNullNode cBStxs, mkEmptyValPref, retNode])

private def lowerCtorsToStx (lowerExpr : LowerExprFn) (envP : List String) :
    List PreCtor → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | c :: rest, rev => do
    let s ← lowerCtorToStx lowerExpr envP c
    lowerCtorsToStx lowerExpr envP rest (s :: rev)

private def lowerStructFieldsToStx (lowerExpr : LowerExprFn) :
    List String → List PreBinder → List Stx → Except String (Array Stx)
  | _, [], rev => .ok (Array.mk rev.reverse)
  | env, .mk rawNm bi ty? :: rest, rev => do
    let nm := if rawNm.isEmpty then s!"_f{env.length}" else rawNm
    let tyStx ← match ty? with
      | none => .ok (Syntax.mkNode SyntaxKind.holeTerm #[mkAtom "_"])
      | some ty => lowerExpr env ty
    let (openSym, closeSym) := if bi == .implicit then ("{", "}") else ("(", ")")
    let fStx := Syntax.mkNode SyntaxKind.fieldDecl
      #[mkAtom openSym, mkEmptyBinderPref, Syntax.mkNullNode #[mkIdent nm],
        mkAtom ":", mkEmptyValPref, tyStx, mkEmptyNull, mkAtom closeSym]
    lowerStructFieldsToStx lowerExpr (nm :: env) rest (fStx :: rev)

private def defKindSyntax : PreDefKind → Ix.Name × String
  | .defn => (SyntaxKind.defDecl, "def")
  | .abbrev => (SyntaxKind.abbrevDecl, "abbrev")
  | .theorem => (SyntaxKind.theoremDecl, "theorem")
  | .opaque => (SyntaxKind.opaqueDecl, "opaque")
  | .instance => (SyntaxKind.instanceDecl, "instance")

private def lowerPreDeclsLoop (lowerOne : PreDecl → Except String Stx) :
    List PreDecl → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | d :: rest, rev => do
    let s ← lowerOne d
    lowerPreDeclsLoop lowerOne rest (s :: rev)

def lowerPreDeclToStx (addrMap : List (Address × String) := []) :
    Nat → PreDecl → Except String Stx
  | 0, _ => .error "preixon-bridge: declaration lowering fuel exhausted"
  | fuel + 1, decl =>
    let lowerExpr : LowerExprFn := lowerPreExprToStx addrMap 512
    match decl with
    | .defn kind nm univs binders retTy? body attrs => do
      let (declK, kw) := defKindSyntax kind
      let (modStxs, _, _) := splitAttrs attrs
      let modsNode := Syntax.mkNode SyntaxKind.modifiersKind (Array.mk modStxs)
      let (bStxs, envP) ← lowerBindersToStxGo lowerExpr [] binders []
      let optTyNode ← match retTy? with
        | none => .ok mkEmptyNull
        | some rt => lowerExpr envP rt
      let bodyStx ← lowerExpr envP body
      pure (Syntax.mkNode declK
        #[modsNode, mkAtom kw, mkIdent nm, mkUnivParamsNode univs,
          Syntax.mkNullNode bStxs, mkEmptyValPref, optTyNode, mkAtom ":=", bodyStx])
    | .axio nm univs binders retTy attrs => do
      let (modStxs, _, _) := splitAttrs attrs
      let modsNode := Syntax.mkNode SyntaxKind.modifiersKind (Array.mk modStxs)
      let (bStxs, envP) ← lowerBindersToStxGo lowerExpr [] binders []
      let rtStx ← lowerExpr envP retTy
      pure (Syntax.mkNode SyntaxKind.axiomDecl
        #[modsNode, mkAtom "axiom", mkIdent nm, mkUnivParamsNode univs,
          Syntax.mkNullNode bStxs, mkEmptyValPref, rtStx])
    | .induct kind nm univs params retTy? ctors attrs => do
      let (modStxs, extStxs, derivStxs) := splitAttrs attrs
      let modsNode := Syntax.mkNode SyntaxKind.modifiersKind (Array.mk modStxs)
      let (pStxs, envP) ← lowerBindersToStxGo lowerExpr [] params []
      let optTyNode ← match retTy? with
        | none => .ok mkEmptyNull
        | some rt => lowerExpr envP rt
      match kind with
      | .inductive => do
        let ctorStxs ← lowerCtorsToStx lowerExpr envP ctors []
        pure (Syntax.mkNode SyntaxKind.inductiveDecl
          #[modsNode, mkAtom "inductive", mkIdent nm, mkUnivParamsNode univs,
            Syntax.mkNullNode pStxs, mkEmptyValPref, optTyNode,
            Syntax.mkNullNode ctorStxs, Syntax.mkNullNode (Array.mk derivStxs)])
      | .structure | .class =>
        let declK := if kind == .structure then SyntaxKind.structureDecl else SyntaxKind.classDecl
        let kw := if kind == .structure then "structure" else "class"
        match ctors with
        | [singleCtor] => do
          let customCtorNode :=
            if singleCtor.name == "mk" || singleCtor.name.isEmpty then mkEmptyNull
            else mkIdent singleCtor.name
          let fieldStxs ← lowerStructFieldsToStx lowerExpr envP singleCtor.binders []
          pure (Syntax.mkNode declK
            #[modsNode, mkAtom kw, mkIdent nm, mkUnivParamsNode univs,
              Syntax.mkNullNode pStxs, Syntax.mkNullNode (Array.mk extStxs),
              mkEmptyValPref, optTyNode, customCtorNode,
              Syntax.mkNullNode fieldStxs, Syntax.mkNullNode (Array.mk derivStxs)])
        | _ => do
          let ctorStxs ← lowerCtorsToStx lowerExpr envP ctors []
          pure (Syntax.mkNode declK
            #[modsNode, mkAtom kw, mkIdent nm, mkUnivParamsNode univs,
              Syntax.mkNullNode pStxs, Syntax.mkNullNode (Array.mk extStxs),
              mkEmptyValPref, optTyNode, mkEmptyNull,
              Syntax.mkNullNode ctorStxs, Syntax.mkNullNode (Array.mk derivStxs)])
    | .mutual ds => do
      let dStxs ← lowerPreDeclsLoop (lowerPreDeclToStx addrMap fuel) ds []
      pure (Syntax.mkNode SyntaxKind.mutualDecl
        #[mkAtom "mutual", Syntax.mkNullNode dStxs, mkAtom "end"])

private def lowerImportsToStx (addrMap : List (Address × String)) :
    List PreRef → List Stx → Except String (List Stx)
  | [], rev => .ok rev.reverse
  | .name s :: rest, rev =>
    match stripPrefix? "#" s with
    | some hex =>
      let node := Syntax.mkNode SyntaxKind.hashImport
        #[mkAtom "import", Syntax.mkNode SyntaxKind.hashRef #[mkAtom hex]]
      lowerImportsToStx addrMap rest (node :: rev)
    | none =>
      let node := Syntax.mkNode SyntaxKind.importDecl #[mkAtom "import", mkIdent s, mkEmptyNull]
      lowerImportsToStx addrMap rest (node :: rev)
  | .hash a :: rest, rev =>
    -- P2-7: Fail closed on unresolved `.hash` imports instead of silently dropping them!
    if a.hash.size != 64 then
      .error s!"preixon-bridge: malformed .hash import width ({a.hash.size} bytes, expected 64)"
    else
      match lookupAddrName? addrMap a with
      | some modName =>
        let node := Syntax.mkNode SyntaxKind.importDecl #[mkAtom "import", mkIdent modName, mkEmptyNull]
        lowerImportsToStx addrMap rest (node :: rev)
      | none =>
        .error s!"preixon-bridge: unresolved .hash import #{hexOfBytes a.hash} (missing from addrMap)"

/-- Lower an `IxDE.PreIxon.PreModule` (`64 B` `B2M16`) into a resolved `moduleKind` `Stx`
    ready for `ImportBridge.elabStxWithLoadedImports` and `VerifyElabV2`. -/
def preModuleToStx (m : PreModule) (addrMap : List (Address × String) := []) : Except String Stx := do
  let impStxs ← lowerImportsToStx addrMap m.imports []
  let declStxs ← lowerPreDeclsLoop (lowerPreDeclToStx addrMap 32) m.decls []
  pure (Syntax.mkNode SyntaxKind.moduleKind (Array.mk impStxs ++ declStxs))

/-- Render a `PreModule` to canonical Lean surface syntax text via `Ix.Frontend.formatSyntaxAux`,
    enabling identical `VerifyElabV2` + `ElabClaimV2` (`E8 0B 00 07 03`) certification for
    both `.lean` and `.ixp` (`PreIxon`) inputs! -/
def preModuleToSurfaceSource (m : PreModule) (addrMap : List (Address × String) := []) :
    Except String String := do
  let modStx ← preModuleToStx m addrMap
  pure (formatSyntaxAux 4096 modStx)

/-- Directly elaborate a `PreModule` against a warm `LoadedImportEnv` (no text re-parse!). -/
def elabPreModuleWithLoaded (m : PreModule) (loaded : LoadedImportEnv)
    (seedMissingPrelude : Bool := true) (addrMap : List (Address × String) := []) :
    Except String IxElabEnv := do
  let modStx ← preModuleToStx m addrMap
  match elabStxWithLoadedImports modStx loaded seedMissingPrelude false with
  | .ok env => .ok env
  | .error e => .error e.msg

/-! ## Section 5: Dual Frontend (`.lean` & `.ixp` `PreIxon`) → `VerifyElabV2` + `verifyPairedElabV2` -/

/-- Unified elaboration input accepting either Lean `.lean` surface text, an in-memory
    `IxDE.PreIxon.PreModule`, or a canonical binary `E9 1D` `.ixp` byte envelope. -/
inductive ElabInput where
  | leanSource (src : String) (moduleName : String := "")
  | preIxon (mod : PreModule) (moduleName : String := "") (addrMap : List (Address × String) := [])
  | preIxonBytes (wire : ByteArray) (moduleName : String := "") (addrMap : List (Address × String) := [])
  deriving Inhabited

/-- Materialize an `ElabInput` into canonical UTF-8 source text, module name, and optional
    `64 B` `B2M16` `PreIxon` digest (validating the `E9 1D` wire envelope fail-closed!). -/
def materializeElabInput : ElabInput → Except String (String × String × Option Address)
  | .leanSource src modNm => .ok (src, modNm, none)
  | .preIxon m modNm addrMap => do
    let src ← preModuleToSurfaceSource m addrMap
    pure (src, modNm, some (hashPreModule m))
  | .preIxonBytes wire modNm addrMap => do
    let some m := decodePreModule wire
      | throw "preixon-bridge: invalid E9 1D PreIxon binary envelope"
    let src ← preModuleToSurfaceSource m addrMap
    pure (src, modNm, some (hashPreModule m))

/-- Complete certified `Ix 0.7` elaboration artifact emitted by `elaborateAndCertifyV2`. -/
structure ElabV2Artifact where
  moduleName          : String
  sourceText          : String
  sourceBytes         : ByteArray
  sourceAddr          : Address
  preIxonAddr?        : Option Address := none
  elabEnv             : IxElabEnv
  liteV6              : IxonLiteV6Env
  outputAddr          : Address
  claim               : ElabClaimV2
  claimBytes          : ByteArray
  claimDigest         : Address
  proofWitnessBundle? : Option ProofWitnessBundleV2 := none
  verified            : VerifiedElabV2
  certifiedTheorems   : Array Ix.Name := #[]

/-- Automatically build a Tier-1 `ProofWitnessBundleV2` for all `Prop`-typed `.thmInfo`
    declarations declared in `modIdx` whose proof terms in `elabEnv` are closed and satisfy
    Pollack Defense 5 (zero `sorryAx` / banned axioms). -/
def extractTier1PropWitnesses (modIdx : ModuleIndex) (elabEnv : IxElabEnv) :
    Option ProofWitnessBundleV2 := Id.run do
  let mut wits : Array TheoremProofWitnessV2 := #[]
  for decl in modIdx.decls do
    if decl.kind == .thm then
      match elabEnv.find? decl.fullName with
      | some (.thmInfo tv) =>
        if !hasLooseBVars tv.value && !hasExprMVar tv.value && !hasExprLevelMVar tv.value &&
           !exprMentionsBannedAxiom tv.value then
          wits := wits.push (mkTheoremProofWitnessV2 decl.fullName tv.cnst.levelParams tv.value)
      | _ => pure ()
  if wits.isEmpty then none else some { witnesses := wits }

/-- Build a canonical `RoleTableV6` (`E8 0C`) binding the Tier-0 core roles for standalone
    and server-side `ImportManifestV2` / `verifyPairedElabV2` workflows. -/
def mkDefaultCoreRoleTableV6 (seedTag : String := "ixde/0.7/role") :
    Except String (RoleTableV6 × ByteArray × Address) := do
  let bound : Array (Nat × Ixon.V6.Addr64) :=
    (List.range tier0Count).toArray.map fun i =>
      (i, ⟨(Address.b2m16Pure s!"{seedTag}/{i}".toUTF8).hash⟩)
  let rt : RoleTableV6 := { version := IxVersion.current, bound, evidence := #[] }
  let bytes ← rt.encode
  let (decoded, dig) ← validateRoleTableV6Bytes bytes
  pure (decoded, bytes, dig)

/-- Elaborate a `.lean` or `.ixp` (`PreIxon`) input on `Ix 0.7` `VerifyElabV2` against an
    optional warm `LoadedImportEnv` / authenticated `ImportBundleV2`, emit `ElabClaimV2`
    (`E8 0B 00 07 03`, optionally with Tier-1 `Prop` proof-irrelevance `ProofWitnessBundleV2`),
    and immediately self-verify via `verifyStandaloneElabV2`! -/
def elaborateAndCertifyV2
    (input : ElabInput)
    (loaded? : Option LoadedImportEnv := none)
    (importBundle? : Option ImportBundleV2 := none)
    (proofWitnessBundle? : Option ProofWitnessBundleV2 := none)
    (autoTier1PropWitnesses : Bool := false)
    (seedPrelude : Bool := true)
    (roleTable? : Option RoleTableV6 := none)
    (targetConstName? : Option Ix.Name := none) : Except String ElabV2Artifact := do
  let (srcText, modName, preIxonAddr?) ← materializeElabInput input
  let srcBytes := srcText.toUTF8
  let sourceAddr := AddressV1.b2m16Pure srcBytes
  let dirs ← extractV2SourceDirectives srcText

  -- Resolve parser & base env from warm `LoadedImportEnv` or `ImportBundleV2`
  let (parserEnv, baseEnv, importsAddr?, effRoleTable?) ←
    match importBundle?, loaded? with
    | some bundle, some loaded =>
      let impAddr := bundle.manifest.computeImportsAddrV2
      let (rt, _) ← validateRoleTableV6Bytes bundle.roleTableBytes
      -- Ensure warm `LoadedImportEnv` matches the authenticated bundle's importsAddr!
      match loaded.importsAddr? with
      | some cachedAddr =>
        if cachedAddr == impAddr then
          pure (loaded.parserEnv, loaded.elabEnv, some impAddr, some rt)
        else
          let v ← validateImportBundleV2 bundle impAddr modName dirs.isModuleFile dirs.importEdges
          pure (v.parserEnv, v.baseEnv, some impAddr, some v.roleTable)
      | none =>
        let v ← validateImportBundleV2 bundle impAddr modName dirs.isModuleFile dirs.importEdges
        pure (v.parserEnv, v.baseEnv, some impAddr, some v.roleTable)
    | some bundle, none =>
      let impAddr := bundle.manifest.computeImportsAddrV2
      let v ← validateImportBundleV2 bundle impAddr modName dirs.isModuleFile dirs.importEdges
      pure (v.parserEnv, v.baseEnv, some impAddr, some v.roleTable)
    | none, some loaded =>
      pure (loaded.parserEnv, loaded.elabEnv, none, roleTable?)
    | none, none =>
      pure (defaultParserEnv, IxElabEnv.empty, none, roleTable?)

  let (modStx, _) ← parseModuleBytesStrict (Sym.ofString dirs.normalizedSrc) parserEnv
  let modIdx ← buildModuleIndex modStx

  -- Optionally auto-extract Tier-1 `Prop` proof witnesses after first tactic-capable elaboration pass!
  let wb? ← match proofWitnessBundle? with
    | some wb => pure (some wb)
    | none =>
      if autoTier1PropWitnesses then
        let tmpLoaded : LoadedImportEnv := match loaded? with
          | some l => { l with elabEnv := baseEnv, parserEnv }
          | none => { elabEnv := baseEnv, parserEnv }
        let fullEnv ← match elabStxWithLoadedImports modStx tmpLoaded seedPrelude false with
          | .ok e => pure e
          | .error err => throw err.msg
        pure (extractTier1PropWitnesses modIdx fullEnv)
      else
        pure none

  let (elabEnv, certThms) ← elabModuleWithTier1Witnesses modStx baseEnv seedPrelude wb?
  let liteV6 ← compileClosedEnvV6 elabEnv effRoleTable? []

  let (kind, outputAddr) ← match targetConstName? with
    | some targetName =>
      let some targetAddr64 := liteV6.named.get? targetName
        | throw s!"preixon-bridge: target constant '{targetName}' missing from IxonLiteV6 output"
      pure (Ixon.ElabOutputKind.singleConst, addrV1Of64 targetAddr64)
    | none =>
      let some rootAddr := canonicalMerkleRootV6 liteV6
        | throw "preixon-bridge: IxonLiteV6 produced no claimable ConstantV6 records"
      pure (Ixon.ElabOutputKind.ixonEnv, rootAddr)

  let claim : ElabClaimV2 := {
    base := {
      kind
      seedPrelude
      sourceAddr
      outputAddr
      importsAddr := importsAddr?
    }
    proofWitness? := wb?.map ProofWitnessBundleV2.computeDigest
    moduleName := modName
  }
  let claimBytes := claim.encode
  let verified ← verifyStandaloneElabV2 claimBytes srcBytes importBundle? wb? targetConstName?
  pure {
    moduleName := modName
    sourceText := srcText
    sourceBytes := srcBytes
    sourceAddr
    preIxonAddr?
    elabEnv
    liteV6
    outputAddr
    claim
    claimBytes
    claimDigest := claim.commitV2
    proofWitnessBundle? := wb?
    verified
    certifiedTheorems := certThms
  }

/-- Pair an `ElabV2Artifact` with an unconditional `ClaimV1.checkEnv` or `ClaimV1.check`
    and verify end-to-end via **`Ix.Frontend.VerifyElabV2.verifyPairedElabV2`**! -/
def pairAndVerifyElabV2
    (art : ElabV2Artifact)
    (specDigest : Address)
    (roleTableDigest : Address)
    (importBundle? : Option ImportBundleV2 := none)
    (targetConstName? : Option Ix.Name := none) : Except String PairedElabLinkV2 := do
  let ctx : ClaimContextV1 := {
    spec := specDigest
    binding := roleTableDigest
    axioms := none
    bindingAssumed := false
    literalClass := false
  }
  let targetClaim : ClaimV1 :=
    match targetConstName? with
    | some _ => .check ctx art.outputAddr none
    | none   => .checkEnv ctx art.outputAddr none
  verifyPairedElabV2 art.claimBytes (Ix.ClaimV1.ser targetClaim) art.sourceBytes
    importBundle? art.proofWitnessBundle? targetConstName?

/-! ## Section 6: Machine-Checked Bridge Soundness Lemmas (Standard Axioms Only) -/

theorem preModuleToStx_empty_ok :
    preModuleToStx { imports := [], decls := [] } =
      .ok (Syntax.mkNode SyntaxKind.moduleKind #[]) := rfl

theorem elabClaimV2_encode_decode_roundtrip (c : ElabClaimV2) (hwf : c.WF) :
    ElabClaimV2.decode c.encode = .ok c :=
  ElabClaimV2.roundtrip c hwf

theorem preIxonBridge_claimDigest_size (c : ElabClaimV2) :
    c.commitV2.hash.size = 64 :=
  ElabClaimV2.commitV2_size c

end IxDE.Elab.PreIxonBridge
