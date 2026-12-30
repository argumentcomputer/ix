import IxCC.Src.Table.Check

/-!
# Self-Hosted `checkEqnC` Without 2-Arg `Bool` `sameHeaderBinderMode`

Exact functional equivalent of `IxCC.Src.Table.equationBody` and `IxCC.Src.Table.checkEqnC`
returning `Except String Unit` from the header-binder loop so neither `sameHeaderBinderMode`
nor the binder loop has a 2-arg `.enum`-returning FIR signature (preventing exponential
join-point expansion in `Cfg.Rc.PtrEq.discoverPtrEqCandsCtorBounded`).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.SrcEqnClean

open IxCC.Src
open IxCC.Src.Table

private def checkHeaderBindersLoop (p : Program) :
    List ((Binder × Term) × ((Binder × Term) × (Binder × Term))) → Except String Unit
  | [] => .ok ()
  | ((b, d), ((vb, vd), (_, td))) :: rest =>
    if b.usage != vb.usage || b.isUnique != vb.isUnique || b.isBorrowed != vb.isBorrowed ||
       b.resultMode.isUnique != vb.resultMode.isUnique ||
       b.resultMode.isBorrowed != vb.resultMode.isBorrowed ||
       !d.leanFragment || !vd.leanFragment || !td.leanFragment ||
       !domainEqv p d vd || !domainEqv p d td then
      .error "eqn-drops-contracts: header contracts or domains disagree"
    else checkHeaderBindersLoop p rest

def equationBodyClean (p : Program) (tf vf rhs : Term)
    (fBinders binders : List (Binder × Term)) : Except String Term := do
  if vf.leanFragment && tf.leanFragment then
    return binders.foldr (fun (_, d) acc => .lam {} d acc) rhs
  unless fBinders.length == tf.pis.1.length && supportedHeaderResults tf do
    throw "eqn-drops-contracts: partial or curried-result header is unsupported"
  let some (bodyBinders, rest) := peelLams binders.length vf
    | throw "eqn-drops-contracts: subject body has too few header lambdas"
  unless rest.leanFragment && rhs.leanFragment do
    throw "eqn-drops-contracts: body-internal contracts cannot be transported"
  checkHeaderBindersLoop p (fBinders.zip (bodyBinders.zip binders))
  return fBinders.foldr (fun (b, d) acc =>
    .lam { b with rel := .rel, propWhen := .never } d acc) rhs

def checkEqnCClean (p : Program) (cache : RefsCache) (f thm : CId) :
    Except String Resolve × RefsCache :=
  match safeDefn? p f with
  | none => (.error "eqn: the subject is not a safe definition", cache)
  | some (n, tf, vf) =>
    match p.decl? thm with
    | some (.thm .safe n' tθ _vθ) =>
      if p.byStatement.contains thm then
        (.error "eqn: the equation was read by its statement; its proof is not in the program", cache)
      else if !(tf.nodesLe maxTermNodes && vf.nodesLe maxBodyNodes && tθ.nodesLe maxTermNodes) then
        (.error "eqn: term exceeds node budget", cache)
      else
        let (axRes, cache') := checkAxiomClosureC p cache thm
        let res : Except String Resolve := do
          axRes
          unless n == n' do throw "eqn: universe parameter counts differ"
          let (binders, body) := tθ.pis
          let some (b, lhs, rhs) := eqApp? p body
            | throw "eqn: the theorem is not a Π-telescope over Eq"
          let k := binders.length
          let expectedLhs := Term.mkApps (.const f (paramUnivs n))
            ((boundVars k).map (·, Mode.strict, Rel.rel))
          unless lhs.eqv expectedLhs do
            throw "eqn: the left-hand side is not f applied to the bound variables in order"
          if rhs.eqv expectedLhs then
            throw "eqn: trivial self-cyclic equation (right-hand side equals left-hand side)"
          if rhs.mentions f && (uncondCalls p k maxTermNodes 0 rhs).contains f then
            throw "eqn: non-reducing self-cyclic equation (right-hand side unconditionally calls subject)"
          let some (fBinders, fBody) := peelPis k tf
            | throw "eqn: the subject's type has fewer binders than the equation"
          unless (fBinders.zip binders).all (fun ((_, a), (_, a')) => domainEqv p a a') do
            throw "eqn: binder domains differ from the subject's type"
          unless domainEqv p fBody b do
            throw "eqn: the equation's type differs from the subject's result"
          let body ← equationBodyClean p tf vf rhs fBinders binders
          return .eqn thm body
        (res, cache')
    | _ => (.error "eqn: the equation is not a safe theorem", cache)

end IxCC.Bootstrap.SelfHost.SrcEqnClean