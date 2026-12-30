import IxCC.Src.Relevance.Check

/-!
# Syntactic Relevance Annotator (`IxCC.Bootstrap.SelfHost.RelAnnotate`)

Extracted cleanly from `IxonIngress` so `StageSrcCheck` (`st1`) can run `annotateProgram`
without importing `Ixon.V3.Env`, `Blake3.Pure`, `Src.AutoHints`, or `Src.Ingress`.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.RelAnnotate

abbrev SrcProg := IxCC.Src.Program
abbrev SrcTerm := IxCC.Src.Term
abbrev SrcBinder := IxCC.Src.Binder
abbrev SrcRel := IxCC.Src.Rel
abbrev SrcPropWhen := IxCC.Src.PropWhen

private def instPropWhen (us : List IxCC.Ixon.Univ) : SrcPropWhen → SrcPropWhen
  | .never => .never
  | .allZero ps =>
    let rec go : List Nat → Option (List Nat)
      | [] => some []
      | i :: rest =>
        match IxCC.Src.zeroCond (us.getD i .zero), go rest with
        | .allZero qs, some rs => some (qs ++ rs)
        | _, _ => none
    match go ps with
    | some qs => .allZero qs.eraseDups
    | none => .never

private def instRel (us : List IxCC.Ixon.Univ) : SrcRel → SrcRel
  | .rel => .rel
  | .type => .type
  | .proof pw =>
    match instPropWhen us pw with
    | .never => .rel
    | w => .proof w

private def sanitizePw (lvls : Nat) (pw : SrcPropWhen) : SrcPropWhen :=
  if IxCC.Src.Relevance.Check.pwOk lvls pw then pw else .never

private def sanitizeRel (lvls : Nat) (r : SrcRel) : SrcRel :=
  if IxCC.Src.Relevance.Check.relOk lvls r then r else .rel

private def domSortOf (p : SrcProg) (d : SrcTerm) : Option IxCC.Ixon.Univ :=
  match (IxCC.Src.Relevance.Check.Canonical.whnfType p 8 d).pis.2 with
  | .sort u => some u
  | _ => none

private def classifyDomRel (p : SrcProg) (ctx : List (SrcTerm × Option IxCC.Ixon.Univ))
    (lvls : Nat) (b : SrcBinder) (d : SrcTerm) : SrcRel :=
  let raw :=
    if b.isErased then .proof .always
    else (IxCC.Src.Relevance.Check.Canonical.classifyDomain p ctx b d).getD .rel
  sanitizeRel lvls raw

private def classifySpineArgs (p : SrcProg) (ctx : List (SrcTerm × Option IxCC.Ixon.Univ))
    (lvls : Nat) (us : List IxCC.Ixon.Univ) (paramRels : List SrcRel) (covered : Nat) :
    Option SrcTerm → Nat → List IxCC.Src.Term.Arg → List IxCC.Src.Term.Arg
  | _, _, [] => []
  | fnTy?, i, (a, m, _) :: rest =>
    let fromParam? : Option SrcRel :=
      (paramRels[i]?).map fun pr => sanitizeRel lvls (instRel us pr)
    let (r, nextTy?) :=
      match fnTy? with
      | some fnTy =>
        match IxCC.Src.Relevance.Check.Canonical.whnfType p 8 fnTy with
        | .pi b d body =>
          let b' : SrcBinder := if i < covered then b else {}
          let r :=
            if b'.isErased then .proof .always
            else
              match IxCC.Src.Relevance.Check.Canonical.classifyDomain p ctx b' d with
              | some exp => sanitizeRel lvls exp
              | none => fromParam?.getD .rel
          (r, some (IxCC.Src.Relevance.Check.Canonical.substTerm a 0 body))
        | _ => (fromParam?.getD .rel, fnTy?)
      | none => (fromParam?.getD .rel, none)
    (a, m, r) :: classifySpineArgs p ctx lvls us paramRels covered nextTy? (i + 1) rest

private def classifyBetaSpineArgs (p : SrcProg) (ctx : List (SrcTerm × Option IxCC.Ixon.Univ))
    (lvls : Nat) (lamHead : SrcTerm) (args : List IxCC.Src.Term.Arg) : List IxCC.Src.Term.Arg :=
  let lamBinders := IxCC.Src.Relevance.Check.lamRels lamHead
  let n := lamBinders.length
  let headArgs := (args.take n).zip lamBinders |>.map fun ((a, m, _), r) => (a, m, r)
  let extra := args.drop n
  if extra.isEmpty then headArgs
  else
    let reduced := IxCC.Src.Relevance.Check.Canonical.betaApps lamHead (args.take n)
    let (rhead, inner) := reduced.spine
    let fnTy? : Option SrcTerm :=
      match rhead with
      | .const c us =>
        (p.decl? c).map fun d => IxCC.Src.Relevance.Check.Canonical.instUnivsTerm us d.type
      | .var idx =>
        ctx[idx]?.map fun (vt, _) => IxCC.Src.Relevance.Check.Canonical.liftTerm (idx + 1) 0 vt
      | .proj s i e => IxCC.Src.Relevance.Check.Canonical.inferSimpleType p ctx 8 (.proj s i e)
      | _ => none
    let fnTyAfterInner? :=
      fnTy?.bind fun ft => IxCC.Src.Relevance.Check.Canonical.applyTypeArgs p ft inner
    let extraTagged := classifySpineArgs p ctx lvls [] [] 0 fnTyAfterInner? 0 extra
    headArgs ++ extraTagged

private def annotateTermLoop (p : SrcProg)
    (consts : IxCC.Src.NatMap IxCC.Src.Relevance.ConstRel) (lvls : Nat) :
    Nat → List (SrcTerm × Option IxCC.Ixon.Univ) → Option SrcPropWhen → SrcTerm → SrcTerm
  | 0, _, _, t => t
  | fuel + 1, ctx, leadPw?, t =>
    match t with
    | .lam b d body =>
      let r := classifyDomRel p ctx lvls b d
      let pw :=
        if b.propWhen != .never then sanitizePw lvls b.propWhen
        else sanitizePw lvls (leadPw?.getD .never)
      let b' := { b with rel := r, propWhen := pw }
      if pw == .always then
        .lam b' d body
      else
        let ctx' := (d, domSortOf p d) :: ctx
        .lam b' d (annotateTermLoop p consts lvls fuel ctx' leadPw? body)
    | .letE nonDep m _ ty val body =>
      let lb : SrcBinder := { mode := { input := m.binderMode } }
      let r := classifyDomRel p ctx lvls lb ty
      let val' := if r.alwaysIrr then val else annotateTermLoop p consts lvls fuel ctx none val
      let ctx' := (ty, domSortOf p ty) :: ctx
      let body' := annotateTermLoop p consts lvls fuel ctx' none body
      .letE nonDep m r ty val' body'
    | .proj s i e =>
      .proj s i (annotateTermLoop p consts lvls fuel ctx none e)
    | .app .. =>
      let (head, args) := t.spine
      let head' := annotateTermLoop p consts lvls fuel ctx none head
      let taggedArgs : List IxCC.Src.Term.Arg :=
        match head' with
        | .const c us =>
          let fnTy? :=
            (p.decl? c).map fun d => IxCC.Src.Relevance.Check.Canonical.instUnivsTerm us d.type
          let paramRels : List SrcRel :=
            match consts.get? c with
            | some cr => cr.params
            | none => []
          classifySpineArgs p ctx lvls us paramRels paramRels.length fnTy? 0 args
        | .lam .. =>
          classifyBetaSpineArgs p ctx lvls head' args
        | .var idx =>
          let fnTy? :=
            ctx[idx]?.map fun (vt, _) => IxCC.Src.Relevance.Check.Canonical.liftTerm (idx + 1) 0 vt
          classifySpineArgs p ctx lvls [] [] 0 fnTy? 0 args
        | .proj s i e =>
          let fnTy? := IxCC.Src.Relevance.Check.Canonical.inferSimpleType p ctx 8 (.proj s i e)
          classifySpineArgs p ctx lvls [] [] 0 fnTy? 0 args
        | other =>
          let fnTy? := IxCC.Src.Relevance.Check.Canonical.inferSimpleType p ctx 8 other
          classifySpineArgs p ctx lvls [] [] 0 fnTy? 0 args
      let finalArgs := taggedArgs.map fun (a, m, r) =>
        let a' := if r.alwaysIrr then a else annotateTermLoop p consts lvls fuel ctx none a
        (a', m, r)
      IxCC.Src.Term.mkApps head' finalArgs
    | other => other

private def annotateRulesLoop (p : SrcProg) (consts : IxCC.Src.NatMap IxCC.Src.Relevance.ConstRel)
    (lvls fuel c : Nat) :
    List IxCC.Src.Rule → Nat → SrcProg → List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag) →
    SrcProg × List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag)
  | [], _, pAnn, nodes => (pAnn, nodes)
  | rule :: rest, j, pAnn, nodes =>
    let rhs' := annotateTermLoop p consts lvls fuel [] none rule.rhs
    let pAnn1 := pAnn.setTerm (.rule c j) rhs'
    annotateRulesLoop p consts lvls fuel c rest (j + 1) pAnn1 ((.rule c j, rhs'.tagOrder) :: nodes)

private def annotateConstsLoop (p : SrcProg) (consts : IxCC.Src.NatMap IxCC.Src.Relevance.ConstRel)
    (fuel : Nat) :
    List (IxCC.Src.CId × IxCC.Src.ConstEntry) → SrcProg →
    List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag) →
    SrcProg × List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag)
  | [], pAnn, nodes => (pAnn, nodes)
  | (c, e) :: rest, pAnn, nodes =>
    if p.byStatement.contains c then
      annotateConstsLoop p consts fuel rest pAnn nodes
    else
      let lvls := e.decl.lvls
      match e.decl with
      | .defn .defn .safe _ _ v =>
        let v' := annotateTermLoop p consts lvls fuel [] none v
        annotateConstsLoop p consts fuel rest (pAnn.setTerm (.value c) v') ((.value c, v'.tagOrder) :: nodes)
      | .defn .opaq .safe _ _ v =>
        if p.table.isOpaqueByValue c then
          let v' := annotateTermLoop p consts lvls fuel [] none v
          annotateConstsLoop p consts fuel rest (pAnn.setTerm (.value c) v') ((.value c, v'.tagOrder) :: nodes)
        else
          annotateConstsLoop p consts fuel rest pAnn nodes
      | .recr _ _ _ _ _ _ _ _ rules _ =>
        let (pAnn1, nodes1) := annotateRulesLoop p consts lvls fuel c rules 0 pAnn nodes
        annotateConstsLoop p consts fuel rest pAnn1 nodes1
      | _ => annotateConstsLoop p consts fuel rest pAnn nodes

private def annotateEqnsLoop (p : SrcProg) (consts : IxCC.Src.NatMap IxCC.Src.Relevance.ConstRel)
    (fuel : Nat) :
    List (IxCC.Src.CId × IxCC.Src.Resolve) → SrcProg →
    List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag) →
    SrcProg × List (IxCC.Src.TermKey × List IxCC.Src.Relevance.Tag)
  | [], pAnn, nodes => (pAnn, nodes)
  | (c, ent) :: rest, pAnn, nodes =>
    match ent with
    | .eqn _ body =>
      let lvls := ((p.decl? c).map IxCC.Src.Decl.lvls).getD 0
      let leadPw? : Option SrcPropWhen :=
        match consts.get? c with
        | some cr => match cr.result with | .proof w => some w | _ => none
        | none => none
      let body' := annotateTermLoop p consts lvls fuel [] leadPw? body
      annotateEqnsLoop p consts fuel rest (pAnn.setTerm (.eqn c) body') ((.eqn c, body'.tagOrder) :: nodes)
    | _ => annotateEqnsLoop p consts fuel rest pAnn nodes

/-- Build a canonical `Relevance.Ann` syntactically and install tags into `p`. -/
def annotateProgram (p : SrcProg) : SrcProg × IxCC.Src.Relevance.Ann :=
  let consts : IxCC.Src.NatMap IxCC.Src.Relevance.ConstRel :=
    p.consts.toList.foldl (init := .leaf) fun acc (c, e) =>
      match p.table.resolveOf c with
      | some (.prim op) =>
        acc.insert c { result := .rel, params := List.replicate op.arity .rel }
      | some (.word _ op _) =>
        acc.insert c { result := .rel, params := List.replicate op.arity .rel }
      | _ =>
        let ty := e.decl.type
        let lvls := e.decl.lvls
        let (ps, res) :=
          IxCC.Src.Relevance.Check.Canonical.classifyTelescope p [] (ty.piCount + 1) ty
        let paramRels := ps.map fun (b, exp?) =>
          sanitizeRel lvls (if b.isErased then .proof .always else exp?.getD .rel)
        let resRel := sanitizeRel lvls (res.getD .rel)
        acc.insert c { result := resRel, params := paramRels }
  let ctors : IxCC.Src.NatMap IxCC.Src.Relevance.CtorRel :=
    p.consts.toList.foldl (init := .leaf) fun acc (c, e) =>
      match e.decl with
      | .ctor _ lvls _ _ np nf ty =>
        let (ps, _) :=
          IxCC.Src.Relevance.Check.Canonical.classifyTelescope p [] (ty.piCount + 1) ty
        let fields := (ps.drop np).map fun (b, exp?) =>
          IxCC.Src.Relevance.FieldClass.ofRel
            (sanitizeRel lvls (if b.isErased then .proof .always else exp?.getD .rel))
        let fields := if fields.length == nf then fields else List.replicate nf .keep
        acc.insert c { fields }
      | _ => acc
  let fuel : Nat := IxCC.Src.maxTermDepth * 2 + 64
  let (pAnn1, nodes1) := annotateConstsLoop p consts fuel p.consts.toList p []
  let (pAnn2, nodes2) := annotateEqnsLoop p consts fuel p.table.resolve.toList pAnn1 nodes1
  (pAnn2, { consts, ctors, nodes := nodes2.reverse })

end IxCC.Bootstrap.SelfHost.RelAnnotate
