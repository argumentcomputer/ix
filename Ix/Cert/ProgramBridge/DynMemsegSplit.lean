import Lean

set_option autoImplicit false

/-! # Splitting `do`-Block Loop Bodies into Auxiliary Definitions

`split_forIn_bodies f as P` reads the compiled value of the definition `f` and, for every
outermost `ForIn.forIn` application in it, adds a definition `P.loopN` (numbered in traversal
order, from `1`) whose value is that application's body lambda, abstracted over its free
variables (binders and `let`/`have` variables alike become explicit parameters, in scope order).

`P.loopN xs` unfolds (delta + beta) to the original body syntactically. Proofs about `f`
`generalize` a loop's result (`forIn X init _ = r`, the hole matching the body exactly) and then
restate that equation with `P.loopN xs` in place of the body. That restatement is a local defeq
check on the loop alone, so lemmas about each loop body live in their own declarations. Nothing
is assumed: every new declaration is an ordinary definition. -/

namespace Ix.Cert.ProgramBridge.DefSplit

open Lean Meta Elab Command

/-- Free variables of `e`, closed under the free variables of their types, in local-context
order. -/
private def closedFVars (e : Expr) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let mut seen : Std.HashSet FVarId := {}
  let mut todo : Array FVarId := (collectFVars {} e).fvarIds
  while !todo.isEmpty do
    let fv := todo.back!
    todo := todo.pop
    if seen.contains fv then continue
    seen := seen.insert fv
    let ty ← instantiateMVars (← fv.getDecl).type
    todo := todo ++ (collectFVars {} ty).fvarIds
  let sorted := seen.toArray.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index
  return sorted.map mkFVar

/-- `fun (x₁ : T₁) … (xₙ : Tₙ) => e` with every `xᵢ` (including `let` variables) as a lambda
binder. -/
private def abstractAsLambdas (xs : Array Expr) (e : Expr) : MetaM Expr := do
  let mut body := e
  for x in xs.reverse do
    let decl ← x.fvarId!.getDecl
    body := mkLambda decl.userName .default (← instantiateMVars decl.type) (body.abstract #[x])
  return body

/-- Core of `split_forIn_bodies`. -/
def splitForInBodies (decl : Name) (pfx : Name) : MetaM (Array Name) := do
  let info ← getConstInfoDefn decl
  let cnt ← IO.mkRef (0 : Nat)
  let names ← IO.mkRef (#[] : Array Name)
  let pre (e : Expr) : MetaM TransformStep := do
    if e.isAppOfArity ``ForIn.forIn 8 then
      let f := e.appArg!
      let xs ← closedFVars f
      let auxVal ← abstractAsLambdas xs f
      let i ← cnt.modifyGet fun n => (n + 1, n + 1)
      let auxName := pfx ++ Name.mkSimple s!"loop{i}"
      let auxTy ← inferType auxVal
      addDecl <| .defnDecl {
        name := auxName, levelParams := info.levelParams, type := auxTy, value := auxVal
        hints := .regular (getMaxHeight (← getEnv) auxVal + 1), safety := .safe }
      names.modify (·.push auxName)
      return .done e
    return .continue
  let _ ← transform info.value (pre := pre)
  names.get

/-- `split_forIn_bodies f as P`: see the module docstring. -/
syntax (name := splitForInBodiesCmd) "split_forIn_bodies " ident " as " ident : command

@[command_elab splitForInBodiesCmd]
def elabSplitForInBodies : CommandElab := fun stx => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let pfx := (← getCurrNamespace) ++ stx[3].getId
  let _ ← liftTermElabM <| splitForInBodies decl pfx

/-! ## Shallow program-walking tactics

Walking a `do` block whose prefix computes on concrete data (`{}`, literal affines) must never
ask the kernel to compare two goals that differ *inside* a `match` or `bind`: the kernel unfolds
those (abbreviation hints) and evaluates the discriminants. The tactics below only ever change
the goal at the head of the first `Id.run e` in it, so every kernel defeq check between the old
and the new goal is settled by one `whnf_core` step on `e`. -/

open Tactic

/-- One head step on `e`: zeta a `let`/`have`, beta a redex, or reduce a `match` whose
discriminants reduce to constructor applications by reducible unfolding only (so a
discriminant is never evaluated through a non-reducible definition). -/
private def headStep (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  match e with
  | .letE _ _ v b _ => return some (b.instantiate1 v)
  | _ =>
    if e.isHeadBetaTarget then return some e.headBeta
    let .const fn _ := e.getAppFn | return none
    let some info ← getMatcherInfo? fn | return none
    let args := e.getAppArgs
    if args.size < info.arity then return none
    let env ← getEnv
    for i in [info.numParams + 1 : info.numParams + 1 + info.numDiscrs] do
      let d' ← whnfR args[i]!
      let isCtor := match d'.getAppFn with
        | .const n _ => (env.find? n matches some (.ctorInfo _))
        | _ => false
      unless isCtor do return none
    match ← Meta.reduceMatcher? e with
    | .reduced e' => return some e'
    | _ => return none

/-- The first `Id.run e` in `t` (pre-order). -/
private def firstIdRun (t : Expr) : Option Expr :=
  t.find? fun s => s.isAppOfArity ``Id.run 2

/-- `prog_step n`: perform `n` (default `1`) head steps on the first `Id.run e` in the goal. -/
syntax (name := progStep) "prog_step" (ppSpace num)? : tactic

@[tactic progStep]
def evalProgStep : Tactic := fun stx => do
  let n := match stx[1].getOptional? with
    | some k => k.isNatLit?.getD 1
    | none => 1
  for _ in [0:n] do
    withMainContext do
      let g ← getMainGoal
      let t ← instantiateMVars (← g.getType)
      let some run := firstIdRun t | throwError "prog_step: no `Id.run` in the goal"
      let some e' ← headStep run.appArg! | throwError "prog_step: no head step on{indentExpr run}"
      let run' := mkApp run.appFn! e'
      let t' := t.replace fun s => if s == run then some run' else none
      replaceMainGoal [← g.replaceTargetDefEq t']

end Ix.Cert.ProgramBridge.DefSplit
