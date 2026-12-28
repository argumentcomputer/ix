import IxOS.PreIxon
import Ix.Frontend.Elab.CorePure

/-!
# `PreIxon` → `Ixon` Elaborator (`IxOS.SelfHost.PreIxonToElab`)

Elaborates a syntax-agnostic `IxOS.PreIxon.PreModule` (decoded from binary `.ixp` or
parsed directly from `PreIxon` S-expr text, with ZERO Lean surface parsing) into a
kernel-ready `Ix.Frontend.Elab.IxElabEnv`:

- Resolves de Bruijn `PreExpr.var idx` indices to collision-free local binders (preserving
  α-invariance even when all binder display names have been stripped to `""`).
- Dispatches extensible `PreExpr.form` nodes through `lowerFormToStx` (`Core.match`,
  `Core.if`, `Core.dite`, `Core.binOp`, `Core.unaryOp`, `Core.struct`, `Core.anonCtor`,
  `Core.tuple`, `Core.list`, `Core.have`, `Core.letRec`, `Core.by` + `Tactic.*`),
  failing closed on unknown form or tactic heads.
- Hands the resolved AST directly to `Ix.Frontend.Elab.elabModuleSyntaxCorePure` for full
  bidirectional typechecking, implicit/typeclass synthesis, SCC ordering, structural
  recursion lowering (`casesOn → recOn`), and inductive/structure canonicalization.

100% pure, total, first-order; zero `Lean.*`, zero `partial`, zero `unsafe`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.PreIxonToElab

open IxOS.PreIxon
open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Elab

/-! ## 1. Name & Local-Scope Helpers -/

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
  if s.isEmpty then Name.mkAnon
  else Name.fromComponents (splitDotsAux s.toList [] [])

private def startsWithUnderscoreV (s : String) : Bool :=
  match s.toList with
  | '_' :: 'v' :: _ => true
  | _ => false

private def hasDot (s : String) : Bool :=
  let rec go : List Char → Bool
    | [] => false
    | '.' :: _ => true
    | _ :: rest => go rest
  go s.toList

private def mkFreshLocalName (raw : String) (env : List String) : String :=
  if !raw.isEmpty && raw != "_" && !hasDot raw && !startsWithUnderscoreV raw && !env.contains raw then
    raw
  else
    s!"_v{env.length}"

private def lookupLocalEnv : List String → Nat → Option String
  | [], _ => none
  | nm :: _, 0 => some nm
  | _ :: rest, idx + 1 => lookupLocalEnv rest idx

private def mkEmptyValPref : Stx :=
  Syntax.mkNode SyntaxKind.valuePrefix #[]

private def mkEmptyBinderPref : Stx :=
  Syntax.mkNode SyntaxKind.binderPrefix #[]

private def mkEmptyNull : Stx :=
  Syntax.mkNullNode #[]

private def mkAtom (s : String) : Stx :=
  Syntax.mkSimpleAtom s

private def mkIdent (s : String) : Stx :=
  Syntax.mkSimpleIdent (ixNameOfString s)

private def stripPrefix? (pfx s : String) : Option String :=
  let rec go : List Char → List Char → Option (List Char)
    | [], cs => some cs
    | p :: ps, c :: cs => if p == c then go ps cs else none
    | _ :: _, [] => none
  match go pfx.toList s.toList with
  | some rest => some (String.ofList rest)
  | none => none

/-! ## 2. Universe Levels (`PreLevel → Stx`) -/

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
      let aStx := lowerPreLevelToStx fuel a
      let bStx := lowerPreLevelToStx fuel b
      Syntax.mkNode SyntaxKind.levelMax #[mkAtom "max", Syntax.mkNullNode #[aStx, bStx]]
    | .imax a b =>
      let aStx := lowerPreLevelToStx fuel a
      let bStx := lowerPreLevelToStx fuel b
      Syntax.mkNode SyntaxKind.levelIMax #[mkAtom "imax", Syntax.mkNullNode #[aStx, bStx]]

private def lowerPreLevelsToStx (fuel : Nat) : List PreLevel → List Stx → Array Stx
  | [], rev => Array.mk rev.reverse
  | l :: rest, rev => lowerPreLevelsToStx fuel rest (lowerPreLevelToStx fuel l :: rev)

/-! ## 3. First-Order Expression & Extensible `form` Elaboration (`PreExpr → Stx`) -/

private abbrev LowerExprFn := List String → PreExpr → Except String Stx

private def binderKindOfInfo : BinderInfo → Ix.Name
  | .default => SyntaxKind.explicitBinder
  | .implicit => SyntaxKind.implicitBinder
  | .strictImplicit => SyntaxKind.strictImplicitBinder
  | .instImplicit => SyntaxKind.instBinder

private def lowerBindersToStxGo (lowerExpr : LowerExprFn) :
    List String → List PreBinder → List Stx → Except String (Array Stx × List String)
  | env, [], rev => .ok (Array.mk rev.reverse, env)
  | env, .mk rawNm bi ty? :: rest, rev =>
    let nm := mkFreshLocalName rawNm env
    let tyNodeRes : Except String Stx :=
      match ty? with
      | none => .ok mkEmptyNull
      | some ty => lowerExpr env ty
    match tyNodeRes with
    | .error e => .error e
    | .ok tyNode =>
      let bStx := Syntax.mkNode (binderKindOfInfo bi)
        #[mkEmptyBinderPref, Syntax.mkNullNode #[mkIdent nm], mkEmptyValPref, tyNode]
      lowerBindersToStxGo lowerExpr (nm :: env) rest (bStx :: rev)

private def lowerExprListToStx (lowerExpr : LowerExprFn) (env : List String) :
    List PreExpr → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | e :: rest, rev =>
    match lowerExpr env e with
    | .error err => .error err
    | .ok s => lowerExprListToStx lowerExpr env rest (s :: rev)

private def lowerFormExprSeq (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | .expr e :: rest, rev =>
    match lowerExpr env e with
    | .error err => .error err
    | .ok s => lowerFormExprSeq lowerExpr env rest (s :: rev)
  | _ :: _, _ => .error "preixon-elab: expected expression item in form sequence"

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
  | .kv "ctor" (.seq [.tag ctorNm, .bind patBs (.expr rhs)]) =>
    let (patIdStxs, env') := freshPatBinders env patBs env []
    let patStx := foldAppStxList (mkIdent ctorNm) patIdStxs
    match lowerExpr env' rhs with
    | .error e => .error e
    | .ok rhsStx =>
      .ok (Syntax.mkNode SyntaxKind.matchAlt
        #[mkAtom "|", Syntax.mkNullNode #[patStx], mkAtom "=>", rhsStx])
  | .kv "anon" (.bind patBs (.expr rhs)) =>
    let (patIdStxs, env') := freshPatBinders env patBs env []
    let patStx := Syntax.mkNode SyntaxKind.anonCtor
      #[mkAtom "⟨", Syntax.mkNullNode (Array.mk patIdStxs), mkAtom "⟩"]
    match lowerExpr env' rhs with
    | .error e => .error e
    | .ok rhsStx =>
      .ok (Syntax.mkNode SyntaxKind.matchAlt
        #[mkAtom "|", Syntax.mkNullNode #[patStx], mkAtom "=>", rhsStx])
  | .kv "wild" (.expr rhs) =>
    match lowerExpr env rhs with
    | .error e => .error e
    | .ok rhsStx =>
      let patStx := Syntax.mkNode SyntaxKind.holeTerm #[mkAtom "_"]
      .ok (Syntax.mkNode SyntaxKind.matchAlt
        #[mkAtom "|", Syntax.mkNullNode #[patStx], mkAtom "=>", rhsStx])
  | .kv "var" (.bind [PreBinder.mk rawNm _ _] (.expr rhs)) =>
    let nm := mkFreshLocalName rawNm env
    match lowerExpr (nm :: env) rhs with
    | .error e => .error e
    | .ok rhsStx =>
      .ok (Syntax.mkNode SyntaxKind.matchAlt
        #[mkAtom "|", Syntax.mkNullNode #[mkIdent nm], mkAtom "=>", rhsStx])
  | _ => .error "preixon-elab: malformed Core.match arm"

private def lowerMatchArmsToStx (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | a :: rest, rev =>
    match lowerMatchArmToStx lowerExpr env a with
    | .error e => .error e
    | .ok s => lowerMatchArmsToStx lowerExpr env rest (s :: rev)

private def lowerStructAssignsToStx (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | .kv fName (.expr v) :: rest, rev =>
    match lowerExpr env v with
    | .error e => .error e
    | .ok vStx =>
      let node := Syntax.mkNode SyntaxKind.structFieldAssign #[mkIdent fName, mkAtom ":=", vStx]
      lowerStructAssignsToStx lowerExpr env rest (node :: rev)
  | _ :: _, _ => .error "preixon-elab: malformed Core.struct field assignment"

private def refLabel : PreRef → String
  | .name s => s
  | .hash _ => "#<hash>"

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
  | .expr (.form (.name "Tactic.exact") [.expr e]) =>
    match lowerExpr env e with
    | .error err => .error err
    | .ok eStx => .ok (Syntax.mkNode SyntaxKind.tacticExact #[mkAtom "exact", eStx])
  | .expr (.form head _) =>
    .error s!"preixon-elab: unknown tactic form '{refLabel head}'"
  | _ => .error "preixon-elab: malformed tactic entry in Core.by"

private def lowerTacticListToStx (lowerExpr : LowerExprFn) (env : List String) :
    List FormArg → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | t :: rest, rev =>
    match lowerTacticFormToStx lowerExpr env t with
    | .error e => .error e
    | .ok s => lowerTacticListToStx lowerExpr env rest (s :: rev)

private def lowerFormToStx (lowerExpr : LowerExprFn) (env : List String)
    (head : PreRef) (args : List FormArg) : Except String Stx :=
  match head with
  | .name "Core.match" =>
    match args with
    | [.seq discrs, .seq alts] =>
      match lowerFormExprSeq lowerExpr env discrs [] with
      | .error e => .error e
      | .ok discrStxs =>
        match lowerMatchArmsToStx lowerExpr env alts [] with
        | .error e => .error e
        | .ok altStxs =>
          .ok (Syntax.mkNode SyntaxKind.matchTerm
            #[mkAtom "match", Syntax.mkNullNode discrStxs, mkAtom "with", Syntax.mkNullNode altStxs])
    | _ => .error "preixon-elab: Core.match expects (seq discrs) (seq alts)"
  | .name "Core.if" =>
    match args with
    | [.expr c, .expr t, .expr e] =>
      match lowerExpr env c with
      | .error err => .error err
      | .ok cStx =>
        match lowerExpr env t with
        | .error err => .error err
        | .ok tStx =>
          match lowerExpr env e with
          | .error err => .error err
          | .ok eStx =>
            .ok (Syntax.mkNode SyntaxKind.ifTerm
              #[mkAtom "if", mkEmptyNull, cStx, mkAtom "then", tStx, mkAtom "else", eStx])
    | _ => .error "preixon-elab: Core.if expects 3 expression arguments"
  | .name "Core.dite" =>
    match args with
    | [.expr c, .bind [PreBinder.mk hRaw _ _] (.expr t), .bind [_] (.expr e)] =>
      let hNm := mkFreshLocalName hRaw env
      match lowerExpr env c with
      | .error err => .error err
      | .ok cStx =>
        match lowerExpr (hNm :: env) t with
        | .error err => .error err
        | .ok tStx =>
          match lowerExpr (hNm :: env) e with
          | .error err => .error err
          | .ok eStx =>
            .ok (Syntax.mkNode SyntaxKind.ifTerm
              #[mkAtom "if", mkIdent hNm, mkAtom ":", cStx, mkAtom "then", tStx, mkAtom "else", eStx])
    | _ => .error "preixon-elab: Core.dite expects cond, (bind (h) then), (bind (h) else)"
  | .name "Core.binOp" =>
    match args with
    | [.tag sym, .expr lhs, .expr rhs] =>
      match lowerExpr env lhs with
      | .error e => .error e
      | .ok lStx =>
        match lowerExpr env rhs with
        | .error e => .error e
        | .ok rStx => .ok (Syntax.mkNode SyntaxKind.binOpTerm #[lStx, mkAtom sym, rStx])
    | _ => .error "preixon-elab: Core.binOp expects (tag op) lhs rhs"
  | .name "Core.unaryOp" =>
    match args with
    | [.tag sym, .expr arg] =>
      match lowerExpr env arg with
      | .error e => .error e
      | .ok aStx => .ok (Syntax.mkNode SyntaxKind.unaryOpTerm #[mkAtom sym, aStx])
    | _ => .error "preixon-elab: Core.unaryOp expects (tag op) arg"
  | .name "Core.struct" =>
    match args with
    | [.seq baseItems, .seq assigns] =>
      let baseNodeRes : Except String Stx :=
        match baseItems with
        | [] => .ok mkEmptyNull
        | [.expr b] =>
          match lowerExpr env b with
          | .error e => .error e
          | .ok bStx => .ok (Syntax.mkNullNode #[bStx])
        | _ => .error "preixon-elab: Core.struct base expects 0 or 1 expr"
      match baseNodeRes with
      | .error e => .error e
      | .ok baseNode =>
        match lowerStructAssignsToStx lowerExpr env assigns [] with
        | .error e => .error e
        | .ok assignStxs =>
          .ok (Syntax.mkNode SyntaxKind.structInst
            #[mkAtom "{", baseNode, Syntax.mkNullNode assignStxs, mkAtom "}"])
    | _ => .error "preixon-elab: Core.struct expects (seq base?) (seq assigns)"
  | .name "Core.anonCtor" =>
    match args with
    | [.seq elems] =>
      match lowerFormExprSeq lowerExpr env elems [] with
      | .error e => .error e
      | .ok elemStxs =>
        .ok (Syntax.mkNode SyntaxKind.anonCtor #[mkAtom "⟨", Syntax.mkNullNode elemStxs, mkAtom "⟩"])
    | _ => .error "preixon-elab: Core.anonCtor expects (seq elems)"
  | .name "Core.tuple" =>
    match args with
    | [.seq []] =>
      .ok (Syntax.mkNode SyntaxKind.tupleTerm #[mkAtom "(", mkAtom ")"])
    | [.seq [.expr e]] => lowerExpr env e
    | [.seq (.expr e0 :: rest)] =>
      match lowerExpr env e0 with
      | .error e => .error e
      | .ok e0Stx =>
        match lowerFormExprSeq lowerExpr env rest [] with
        | .error e => .error e
        | .ok restStxs =>
          .ok (Syntax.mkNode SyntaxKind.tupleTerm
            #[mkAtom "(", e0Stx, mkAtom ",", Syntax.mkNullNode restStxs, mkAtom ")"])
    | _ => .error "preixon-elab: Core.tuple expects (seq elems)"
  | .name "Core.list" =>
    match args with
    | [.seq elems] =>
      match lowerFormExprSeq lowerExpr env elems [] with
      | .error e => .error e
      | .ok elemStxs =>
        .ok (Syntax.mkNode SyntaxKind.listLit #[mkAtom "[", Syntax.mkNullNode elemStxs, mkAtom "]"])
    | _ => .error "preixon-elab: Core.list expects (seq elems)"
  | .name "Core.have" =>
    match args with
    | [.seq tyOpt, .expr val, .bind [PreBinder.mk hRaw _ _] (.expr body)] =>
      let hNm := mkFreshLocalName hRaw env
      let optTyRes : Except String Stx :=
        match tyOpt with
        | [] => .ok mkEmptyNull
        | [.expr ty] =>
          match lowerExpr env ty with
          | .error e => .error e
          | .ok tyStx => .ok (Syntax.mkNullNode #[mkAtom ":", tyStx])
        | _ => .error "preixon-elab: Core.have type expects 0 or 1 expr"
      match optTyRes with
      | .error e => .error e
      | .ok optTyNode =>
        match lowerExpr env val with
        | .error e => .error e
        | .ok valStx =>
          match lowerExpr (hNm :: env) body with
          | .error e => .error e
          | .ok bodyStx =>
            .ok (Syntax.mkNode SyntaxKind.haveTerm
              #[mkAtom "have", mkIdent hNm, optTyNode, mkAtom ":=", valStx, mkAtom ";", bodyStx])
    | _ => .error "preixon-elab: Core.have expects (seq ty?) val (bind (h) body)"
  | .name "Core.letRec" =>
    match args with
    | [.bind [PreBinder.mk fRaw _ _] (.seq [.bind params (.seq [.seq tyOpt, .expr val]), .expr body])] =>
      let fNm := mkFreshLocalName fRaw env
      let envWithRec := fNm :: env
      match lowerBindersToStxGo lowerExpr envWithRec params [] with
      | .error e => .error e
      | .ok (paramStxs, envP) =>
        let optTyRes : Except String Stx :=
          match tyOpt with
          | [] => .ok mkEmptyNull
          | [.expr ty] =>
            match lowerExpr envP ty with
            | .error e => .error e
            | .ok tyStx => .ok (Syntax.mkNullNode #[mkAtom ":", mkEmptyValPref, tyStx])
          | _ => .error "preixon-elab: Core.letRec return type expects 0 or 1 expr"
        match optTyRes with
        | .error e => .error e
        | .ok optTyNode =>
          match lowerExpr envP val with
          | .error e => .error e
          | .ok valStx =>
            match lowerExpr envWithRec body with
            | .error e => .error e
            | .ok bodyStx =>
              .ok (Syntax.mkNode SyntaxKind.letRecTerm
                #[mkAtom "let", mkAtom "rec", mkEmptyBinderPref, mkIdent fNm,
                  Syntax.mkNullNode paramStxs, optTyNode, mkAtom ":=", valStx, mkAtom ";", bodyStx])
    | _ => .error "preixon-elab: malformed Core.letRec form"
  | .name "Core.by" =>
    match args with
    | [.seq tacs] =>
      match lowerTacticListToStx lowerExpr env tacs [] with
      | .error e => .error e
      | .ok tacStxs =>
        .ok (Syntax.mkNode SyntaxKind.byTactic
          #[mkAtom "by", Syntax.mkNode SyntaxKind.tacticSeq tacStxs])
    | _ => .error "preixon-elab: Core.by expects (seq tactics...)"
  | other =>
    .error s!"preixon-elab: unknown form '{refLabel other}'"

private def lowerPreRefToStx (fuel : Nat) (isAt : Bool) (target : PreRef) (univs : List PreLevel) :
    Except String Stx :=
  match target with
  | .name s =>
    match stripPrefix? "#" s with
    | some hex =>
      if isAt || !univs.isEmpty then
        .error "preixon-elab: hash reference does not accept @ or universe arguments"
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
  | .hash _ =>
    .error "preixon-elab: unresolved content-hash reference (requires ix-store resolution)"

private def lowerPreArgsExprs : List PreArg → Except String (List PreExpr)
  | [] => .ok []
  | .mk .explicit e :: rest =>
    match lowerPreArgsExprs rest with
    | .error err => .error err
    | .ok tail => .ok (e :: tail)
  | .mk (.named k) _ :: _ =>
    .error s!"preixon-elab: named application argument '({k} := ...)' not yet supported in CorePure"

def lowerPreExprToStx : Nat → List String → PreExpr → Except String Stx
  | 0, _, _ => .error "preixon-elab: expression lowering fuel exhausted"
  | fuel + 1, env, expr =>
    let lowerRec : LowerExprFn := lowerPreExprToStx fuel
    match expr with
    | .var idx =>
      match lookupLocalEnv env idx with
      | some nm => .ok (mkIdent nm)
      | none => .error s!"preixon-elab: unbound de Bruijn index #{idx} (depth={env.length})"
    | .ref target univs =>
      lowerPreRefToStx fuel false target univs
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
      let chStr := String.ofList [Char.ofNat c.toNat]
      .ok (Syntax.mkNode SyntaxKind.charLit #[mkAtom chStr])
    | .hole _ =>
      .ok (Syntax.mkNode SyntaxKind.holeTerm #[mkAtom "_"])
    | .app explicitAt fn args =>
      let headRes : Except String Stx :=
        if explicitAt then
          match fn with
          | .ref target univs => lowerPreRefToStx fuel true target univs
          | _ => lowerRec env fn
        else
          lowerRec env fn
      match headRes with
      | .error e => .error e
      | .ok headStx =>
        match lowerPreArgsExprs args with
        | .error e => .error e
        | .ok argExprs =>
          match lowerExprListToStx lowerRec env argExprs [] with
          | .error e => .error e
          | .ok argStxs => .ok (foldAppStxList headStx argStxs.toList)
    | .lam bs body =>
      match lowerBindersToStxGo lowerRec env bs [] with
      | .error e => .error e
      | .ok (bStxs, env') =>
        match lowerRec env' body with
        | .error e => .error e
        | .ok bodyStx =>
          .ok (Syntax.mkNode SyntaxKind.funTerm #[mkAtom "fun", Syntax.mkNullNode bStxs, mkAtom "=>", bodyStx])
    | .pi bs ret =>
      match lowerBindersToStxGo lowerRec env bs [] with
      | .error e => .error e
      | .ok (bStxs, env') =>
        match lowerRec env' ret with
        | .error e => .error e
        | .ok retStx =>
          .ok (Syntax.mkNode SyntaxKind.forallTerm
            #[mkAtom "forall", Syntax.mkNullNode bStxs, mkAtom ",", mkEmptyValPref, retStx])
    | .letE (.mk rawNm _ ty?) val body =>
      let nm := mkFreshLocalName rawNm env
      let optTyRes : Except String Stx :=
        match ty? with
        | none => .ok mkEmptyNull
        | some ty =>
          match lowerRec env ty with
          | .error e => .error e
          | .ok tyStx => .ok (Syntax.mkNullNode #[mkAtom ":", mkEmptyValPref, tyStx])
      match optTyRes with
      | .error e => .error e
      | .ok optTyNode =>
        match lowerRec env val with
        | .error e => .error e
        | .ok valStx =>
          match lowerRec (nm :: env) body with
          | .error e => .error e
          | .ok bodyStx =>
            .ok (Syntax.mkNode SyntaxKind.letTerm
              #[mkAtom "let", mkEmptyBinderPref, mkIdent nm, mkEmptyNull, optTyNode,
                mkAtom ":=", valStx, mkAtom ";", bodyStx])
    | .ann e ty =>
      match lowerRec env e with
      | .error err => .error err
      | .ok eStx =>
        match lowerRec env ty with
        | .error err => .error err
        | .ok tyStx =>
          .ok (Syntax.mkNode SyntaxKind.typeAscription
            #[mkAtom "(", eStx, mkAtom ":", mkEmptyValPref, tyStx, mkAtom ")"])
    | .proj e (.named f) =>
      match lowerRec env e with
      | .error err => .error err
      | .ok eStx => .ok (Syntax.mkNode SyntaxKind.projTerm #[eStx, mkAtom ".", mkIdent f])
    | .proj e (.idx i) =>
      match lowerRec env e with
      | .error err => .error err
      | .ok eStx =>
        let idxNode := Syntax.mkNode SyntaxKind.numLit #[mkAtom (toString (i + 1))]
        .ok (Syntax.mkNode SyntaxKind.projTerm #[eStx, mkAtom ".", idxNode])
    | .form head formArgs =>
      lowerFormToStx lowerRec env head formArgs

/-! ## 4. Top-Level Declarations & Module Reconstruction (`PreModule → Stx`) -/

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

private def mkUnivParamsNode : List String → Stx
  | us =>
    let rec go : List String → List Stx → Array Stx
      | [], rev => Array.mk rev.reverse
      | u :: rest, rev => go rest (mkIdent u :: rev)
    Syntax.mkNode SyntaxKind.univParamsKind (go us [])

private def lowerCtorToStx (lowerExpr : LowerExprFn) (envP : List String)
    (c : PreCtor) : Except String Stx :=
  match lowerBindersToStxGo lowerExpr envP c.binders [] with
  | .error e => .error e
  | .ok (cBStxs, envC) =>
    let retRes : Except String Stx :=
      match c.retTy? with
      | none => .ok mkEmptyNull
      | some rt => lowerExpr envC rt
    match retRes with
    | .error e => .error e
    | .ok retNode =>
      .ok (Syntax.mkNode SyntaxKind.ctorDecl
        #[mkAtom "|", mkIdent c.name, Syntax.mkNullNode cBStxs, mkEmptyValPref, retNode])

private def lowerCtorsToStx (lowerExpr : LowerExprFn) (envP : List String) :
    List PreCtor → List Stx → Except String (Array Stx)
  | [], rev => .ok (Array.mk rev.reverse)
  | c :: rest, rev =>
    match lowerCtorToStx lowerExpr envP c with
    | .error e => .error e
    | .ok s => lowerCtorsToStx lowerExpr envP rest (s :: rev)

private def lowerStructFieldsToStx (lowerExpr : LowerExprFn) :
    List String → List PreBinder → List Stx → Except String (Array Stx)
  | _, [], rev => .ok (Array.mk rev.reverse)
  | env, .mk rawNm bi ty? :: rest, rev =>
    let nm := if rawNm.isEmpty then s!"_f{env.length}" else rawNm
    let tyRes : Except String Stx :=
      match ty? with
      | none => .ok (Syntax.mkNode SyntaxKind.holeTerm #[mkAtom "_"])
      | some ty => lowerExpr env ty
    match tyRes with
    | .error e => .error e
    | .ok tyStx =>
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
  | d :: rest, rev =>
    match lowerOne d with
    | .error e => .error e
    | .ok s => lowerPreDeclsLoop lowerOne rest (s :: rev)

def lowerPreDeclToStx : Nat → PreDecl → Except String Stx
  | 0, _ => .error "preixon-elab: declaration lowering fuel exhausted"
  | fuel + 1, decl =>
    let lowerExpr : LowerExprFn := lowerPreExprToStx 512
    match decl with
    | .defn kind nm univs binders retTy? body attrs =>
      let (declK, kw) := defKindSyntax kind
      let (modStxs, _, _) := splitAttrs attrs
      let modsNode := Syntax.mkNode SyntaxKind.modifiersKind (Array.mk modStxs)
      match lowerBindersToStxGo lowerExpr [] binders [] with
      | .error e => .error e
      | .ok (bStxs, envP) =>
        let optTyRes : Except String Stx :=
          match retTy? with
          | none => .ok mkEmptyNull
          | some rt => lowerExpr envP rt
        match optTyRes with
        | .error e => .error e
        | .ok optTyNode =>
          match lowerExpr envP body with
          | .error e => .error e
          | .ok bodyStx =>
            .ok (Syntax.mkNode declK
              #[modsNode, mkAtom kw, mkIdent nm, mkUnivParamsNode univs,
                Syntax.mkNullNode bStxs, mkEmptyValPref, optTyNode, mkAtom ":=", bodyStx])
    | .axio nm univs binders retTy attrs =>
      let (modStxs, _, _) := splitAttrs attrs
      let modsNode := Syntax.mkNode SyntaxKind.modifiersKind (Array.mk modStxs)
      match lowerBindersToStxGo lowerExpr [] binders [] with
      | .error e => .error e
      | .ok (bStxs, envP) =>
        match lowerExpr envP retTy with
        | .error e => .error e
        | .ok rtStx =>
          .ok (Syntax.mkNode SyntaxKind.axiomDecl
            #[modsNode, mkAtom "axiom", mkIdent nm, mkUnivParamsNode univs,
              Syntax.mkNullNode bStxs, mkEmptyValPref, rtStx])
    | .induct kind nm univs params retTy? ctors attrs =>
      let (modStxs, extStxs, derivStxs) := splitAttrs attrs
      let modsNode := Syntax.mkNode SyntaxKind.modifiersKind (Array.mk modStxs)
      match lowerBindersToStxGo lowerExpr [] params [] with
      | .error e => .error e
      | .ok (pStxs, envP) =>
        let optTyRes : Except String Stx :=
          match retTy? with
          | none => .ok mkEmptyNull
          | some rt => lowerExpr envP rt
        match optTyRes with
        | .error e => .error e
        | .ok optTyNode =>
          match kind with
          | .inductive =>
            match lowerCtorsToStx lowerExpr envP ctors [] with
            | .error e => .error e
            | .ok ctorStxs =>
              .ok (Syntax.mkNode SyntaxKind.inductiveDecl
                #[modsNode, mkAtom "inductive", mkIdent nm, mkUnivParamsNode univs,
                  Syntax.mkNullNode pStxs, mkEmptyValPref, optTyNode,
                  Syntax.mkNullNode ctorStxs, Syntax.mkNullNode (Array.mk derivStxs)])
          | .structure | .class =>
            let declK := if kind == .structure then SyntaxKind.structureDecl else SyntaxKind.classDecl
            let kw := if kind == .structure then "structure" else "class"
            match ctors with
            | [singleCtor] =>
              let customCtorNode :=
                if singleCtor.name == "mk" || singleCtor.name.isEmpty then mkEmptyNull
                else mkIdent singleCtor.name
              match lowerStructFieldsToStx lowerExpr envP singleCtor.binders [] with
              | .error e => .error e
              | .ok fieldStxs =>
                .ok (Syntax.mkNode declK
                  #[modsNode, mkAtom kw, mkIdent nm, mkUnivParamsNode univs,
                    Syntax.mkNullNode pStxs, Syntax.mkNullNode (Array.mk extStxs),
                    mkEmptyValPref, optTyNode, customCtorNode,
                    Syntax.mkNullNode fieldStxs, Syntax.mkNullNode (Array.mk derivStxs)])
            | _ =>
              match lowerCtorsToStx lowerExpr envP ctors [] with
              | .error e => .error e
              | .ok ctorStxs =>
                .ok (Syntax.mkNode declK
                  #[modsNode, mkAtom kw, mkIdent nm, mkUnivParamsNode univs,
                    Syntax.mkNullNode pStxs, Syntax.mkNullNode (Array.mk extStxs),
                    mkEmptyValPref, optTyNode, mkEmptyNull,
                    Syntax.mkNullNode ctorStxs, Syntax.mkNullNode (Array.mk derivStxs)])
    | .mutual ds =>
      match lowerPreDeclsLoop (lowerPreDeclToStx fuel) ds [] with
      | .error e => .error e
      | .ok dStxs =>
        .ok (Syntax.mkNode SyntaxKind.mutualDecl
          #[mkAtom "mutual", Syntax.mkNullNode dStxs, mkAtom "end"])

private def lowerImportsToStx : List PreRef → List Stx → List Stx
  | [], rev => rev.reverse
  | .name s :: rest, rev =>
    match stripPrefix? "#" s with
    | some hex =>
      let node := Syntax.mkNode SyntaxKind.hashImport
        #[mkAtom "import", Syntax.mkNode SyntaxKind.hashRef #[mkAtom hex]]
      lowerImportsToStx rest (node :: rev)
    | none =>
      let node := Syntax.mkNode SyntaxKind.importDecl #[mkAtom "import", mkIdent s, mkEmptyNull]
      lowerImportsToStx rest (node :: rev)
  | .hash _ :: rest, rev =>
    -- Hash-addressed PreIxon imports are resolved at the ix-store / bundle level.
    lowerImportsToStx rest rev

/-- Lower a `PreModule` into a resolved `moduleKind` syntax node ready for `CorePure`. -/
def preModuleToStx (m : PreModule) : Except String Stx :=
  let impStxs := lowerImportsToStx m.imports []
  match lowerPreDeclsLoop (lowerPreDeclToStx 32) m.decls [] with
  | .error e => .error e
  | .ok declStxs =>
    .ok (Syntax.mkNode SyntaxKind.moduleKind (Array.mk impStxs ++ declStxs))

/-- Elaborate a `PreIxon.PreModule` directly into a kernel-ready `IxElabEnv`. -/
def elabPreModule (m : PreModule) (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv :=
  match preModuleToStx m with
  | .error e => .error e
  | .ok modStx => elabModuleSyntaxCorePure modStx initEnv seedPrelude

end IxOS.SelfHost.PreIxonToElab
