import IxCC.X86.Proof.Sep
import Lean.Elab.Tactic
import Lean.Meta.Tactic.AC

/-!
# `O(n)` Separation-Logic Cancellation Tactic (`ecancel`)

Port of Kraken's `Kraken/SeparationTactics.lean` (MIT License, Copyright (c) 2026
AeneasVerif; see `IxCC/IxCC/X86/Proof/NOTICE`) to `IxCC.X86.Proof.SepPred`.

Collects `⋆`-clauses on LHS and RHS, greedily cancels closed matching pairs,
backtracks over metavariable-bearing clauses (synthesizing frame metavariables `?R`),
and closes the AC permutation equality in `O(n)` via Lean 4.37's
`Lean.Meta.AC.rewriteUnnormalizedRefl`.

Supports:
1. Predicate equality goals: `P ⋆ Q ⋆ R = R ⋆ P ⋆ Q`
2. Fragment satisfaction goals: `f =⋆ P ⋆ ?R` (i.e. `(P ⋆ ?R) f`) from `h : f =⋆ Q`
3. `IxCC.X86.Memory` satisfaction goals: `m ⊨ P ⋆ ?R` from `h : m ⊨ Q`
4. Entailment goals: `P ⊢ₛ Q` (when `P` and `Q` are AC-equivalent up to `?R`)
-/

set_option autoImplicit false

open Lean Elab Tactic Meta

namespace IxCC.X86.Proof.Tactic

private def denoteClauses : List Expr → MetaM Expr
  | [] => return mkConst ``IxCC.X86.Proof.SepPred.emp
  | [p] => return p
  | p :: ps => do
    let rest ← denoteClauses ps
    mkAppM ``IxCC.X86.Proof.SepPred.sep #[p, rest]

private def reifyClausesFuel : Nat → Expr → MetaM (List Expr)
  | 0, e => return [e]
  | fuel + 1, e => do
    let e ← instantiateMVars e
    if e.getAppFn.constName? == some ``IxCC.X86.Proof.SepPred.emp then
      return []
    if e.getAppFn.constName? == some ``IxCC.X86.Proof.SepPred.sep then
      let args := e.getAppArgs
      let p ← reifyClausesFuel fuel args[args.size - 2]!
      let q ← reifyClausesFuel fuel args[args.size - 1]!
      return p ++ q
    return [e]

private def reifyClauses (e : Expr) : MetaM (List Expr) :=
  reifyClausesFuel 1024 e

private def assignNaked (lhs rhs : List Expr) : MetaM Bool := do
  let [.mvar mvarId] := lhs | return false
  isDefEq (.mvar mvarId) (← denoteClauses rhs)

private def reduceProjectionApp (e : Expr) : MetaM Expr := do
  let some declName := e.getAppFn.constName? | return e
  let some info ← getProjectionFnInfo? declName | return e
  if info.fromClass then return e
  let some unfolded ← unfoldDefinition? e | return e
  let some fn ← reduceProj? unfolded.getAppFn | return e
  return mkAppN fn unfolded.getAppArgs

/-- Bounded definitional matching for closed clauses without expensive full reduction. -/
private def matchClosedFuel : Nat → Expr → Expr → Nat → MetaM Bool
  | 0, _, _, _ => return false
  | depth + 1, lhs, rhs, fuel => do
    let lhs ← reduceProjectionApp lhs
    let rhs ← reduceProjectionApp rhs
    if lhs == rhs then return true
    if lhs.getAppFn == rhs.getAppFn then
      let lhsArgs := lhs.getAppArgs
      let rhsArgs := rhs.getAppArgs
      unless lhsArgs.size == rhsArgs.size do return false
      for lhsArg in lhsArgs, rhsArg in rhsArgs do
        unless ← matchClosedFuel depth lhsArg rhsArg fuel do return false
      return true
    if fuel == 0 then return false
    if let some lhs ← unfoldDefinition? lhs then
      if ← matchClosedFuel depth lhs rhs (fuel - 1) then return true
    if let some rhs ← unfoldDefinition? rhs then
      if ← matchClosedFuel depth lhs rhs (fuel - 1) then return true
    return false

private def matchClosed (lhs rhs : Expr) (fuel : Nat := 2) : MetaM Bool :=
  matchClosedFuel 256 lhs rhs fuel

private def matchAtom (lhs rhs : Expr) : MetaM Bool := do
  if lhs == rhs then return true
  if lhs.hasExprMVar || rhs.hasExprMVar then
    -- Match head + arguments at reducible transparency so semireducible `SepPred` definitions
    -- (`word64RW`, `word64RO`, `vec512RW`, `Reserve`, `Owned`) are never unfolded on mismatches.
    withReducible do
      let lhs ← reduceProjectionApp (← instantiateMVars lhs)
      let rhs ← reduceProjectionApp (← instantiateMVars rhs)
      if lhs.getAppFn == rhs.getAppFn then
        let lhsArgs := lhs.getAppArgs
        let rhsArgs := rhs.getAppArgs
        unless lhsArgs.size == rhsArgs.size do return false
        for lArg in lhsArgs, rArg in rhsArgs do
          unless ← isDefEq lArg rArg do return false
        return true
      else
        isDefEq lhs rhs
  else matchClosed lhs rhs

private def isNakedMVar : Expr → Bool
  | .mvar _ => true
  | _ => false

/-- Closed clauses are cancelled greedily before backtracking on metavariable-bearing clauses. -/
private def cancelClosedClauses : List Expr → List Expr → MetaM (List Expr × List Expr)
  | [], rhs => return ([], rhs)
  | l :: ls, rhs => do
    if l.hasExprMVar then
      let (ls, rhs) ← cancelClosedClauses ls rhs
      return (l :: ls, rhs)
    let some j ← rhs.toArray.findIdxM? (fun r => do
        if r.hasExprMVar then return false
        matchClosed l r) | do
      let (ls, rhs) ← cancelClosedClauses ls rhs
      return (l :: ls, rhs)
    cancelClosedClauses ls (rhs.eraseIdx j)

private def cancelClausesFuel : Nat → List Expr → List Expr → MetaM Bool
  | 0, _, _ => return false
  | fuel + 1, lhs, rhs => do
    let (lhs, rhs) ← cancelClosedClauses lhs rhs
    if lhs.isEmpty && rhs.isEmpty then return true
    for i in List.range lhs.length do
      for j in List.range rhs.length do
        let l := lhs[i]!
        let r := rhs[j]!
        if (l.hasExprMVar || r.hasExprMVar) && !isNakedMVar l && !isNakedMVar r then
          let matched ← commitWhen do
            unless ← matchAtom l r do return false
            let lhs ← (lhs.eraseIdx i).mapM instantiateMVars
            let rhs ← (rhs.eraseIdx j).mapM instantiateMVars
            cancelClausesFuel fuel lhs rhs
          if matched then return true
    assignNaked lhs rhs <||> assignNaked rhs lhs

private def cancelClauses (lhs rhs : List Expr) : MetaM Bool :=
  cancelClausesFuel 256 lhs rhs

private def alignClauses : List Expr → List Expr → MetaM (Option (List Expr))
  | [], [] => return some []
  | lhs, r :: rs => do
    let some i ← lhs.toArray.findIdxM? (fun l => matchAtom l r) | return none
    let some rest ← alignClauses (lhs.eraseIdx i) rs | return none
    return some (lhs[i]! :: rest)
  | _, _ => return none

/-- Rebuilds `e` preserving its `sep`/`emp` tree structure while replacing each atomic leaf
from left to right with the aligned canonical entry from `clauses`. -/
private def canonicalizeFuel : Nat → Expr → List Expr → MetaM (Option (Expr × List Expr))
  | 0, _, _ => return none
  | fuel + 1, e, clauses => do
    let e ← instantiateMVars e
    if e.getAppFn.constName? == some ``IxCC.X86.Proof.SepPred.emp then
      return some (e, clauses)
    if e.getAppFn.constName? == some ``IxCC.X86.Proof.SepPred.sep then
      let args := e.getAppArgs
      let some (p, clauses) ← canonicalizeFuel fuel args[args.size - 2]! clauses | return none
      let some (q, clauses) ← canonicalizeFuel fuel args[args.size - 1]! clauses | return none
      return some (← mkAppM ``IxCC.X86.Proof.SepPred.sep #[p, q], clauses)
    return match clauses with
    | c :: clauses => some (c, clauses)
    | [] => none

private def canonicalize (e : Expr) (clauses : List Expr) :
    MetaM (Option (Expr × List Expr)) :=
  canonicalizeFuel 1024 e clauses

private def proveSeqEq (lhs rhs : Expr) : MetaM (Option Expr) :=
  commitWhenSomeNoEx? do
    let lhs ← instantiateMVars lhs
    let rhs ← instantiateMVars rhs
    let lhsClauses ← reifyClauses lhs
    let rhsClauses ← reifyClauses rhs
    let some rhsClauses ← alignClauses lhsClauses rhsClauses | return none
    let some (lhs, []) ← canonicalize lhs lhsClauses | return none
    let some (rhs, []) ← canonicalize rhs rhsClauses | return none
    let proof ← mkFreshExprMVar (← mkEq lhs rhs)
    Lean.Meta.AC.rewriteUnnormalizedRefl proof.mvarId!
    return some (← instantiateMVars proof)

/-- Prove `lhs = rhs` (for `lhs rhs : SepPred`) via AC cancellation, instantiating any
metavariables (including frame metavariables `?R`). -/
def solveSepEq (lhs rhs : Expr) : MetaM (Option Expr) := do
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if lhs == rhs then
    return some (← mkEqRefl lhs)
  let lhsClauses ← reifyClauses lhs
  let rhsClauses ← reifyClauses rhs
  unless ← cancelClauses lhsClauses rhsClauses do return none
  proveSeqEq lhs rhs

/-- Extract `(pred, fragOrMem, isSatisfies)` from `m ⊨ P` or `P f`. -/
private def unpackSepApp (e : Expr) : Option (Expr × Expr × Bool) :=
  if e.isAppOfArity ``IxCC.X86.Proof.SepPred.satisfies 2 then
    some (e.getArg! 1, e.getArg! 0, true)
  else if e.isApp then
    some (e.appFn!, e.appArg!, false)
  else
    none

private def solveFromHypothesis (target : Expr) (localDecl : LocalDecl) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  let hypType ← instantiateMVars localDecl.type
  let some (targetPred, targetMem, targetIsSat) := unpackSepApp target | return none
  let some (hypPred, hypMem, hypIsSat) := unpackSepApp hypType | return none
  if targetIsSat && hypIsSat then
    unless ← matchAtom (← reduceProjectionApp targetMem) (← reduceProjectionApp hypMem) do
      return none
    let some hSeps ← solveSepEq hypPred targetPred | return none
    let hEq ← mkAppM ``congrArg #[mkApp (mkConst ``IxCC.X86.Proof.SepPred.satisfies) hypMem, hSeps]
    return some (← mkAppM ``Eq.mp #[hEq, localDecl.toExpr])
  else if !targetIsSat && !hypIsSat then
    unless ← matchAtom (← reduceProjectionApp targetMem) (← reduceProjectionApp hypMem) do
      return none
    let some hSeps ← solveSepEq hypPred targetPred | return none
    let hFunEq ← mkAppM ``congrFun #[hSeps, hypMem]
    return some (← mkAppM ``Eq.mp #[hFunEq, localDecl.toExpr])
  else
    -- Cross-match `m ⊨ P` (`P (MemFrag.ofMemory m)`) with `P (MemFrag.ofMemory m)`
    let tFrag ← if targetIsSat then
        mkAppM ``IxCC.X86.Proof.MemFrag.ofMemory #[targetMem]
      else pure targetMem
    let hFrag ← if hypIsSat then
        mkAppM ``IxCC.X86.Proof.MemFrag.ofMemory #[hypMem]
      else pure hypMem
    unless ← matchAtom (← reduceProjectionApp tFrag) (← reduceProjectionApp hFrag) do
      return none
    let some hSeps ← solveSepEq hypPred targetPred | return none
    let hFunEq ← mkAppM ``congrFun #[hSeps, hFrag]
    return some (← mkAppM ``Eq.mp #[hFunEq, localDecl.toExpr])

private def solveFromExpr (target : Expr) (hypExpr : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  let hypType ← instantiateMVars (← inferType hypExpr)
  let some (targetPred, targetMem, targetIsSat) := unpackSepApp target | return none
  let some (hypPred, hypMem, hypIsSat) := unpackSepApp hypType | return none
  if targetIsSat && hypIsSat then
    unless ← matchAtom (← reduceProjectionApp targetMem) (← reduceProjectionApp hypMem) do
      return none
    let some hSeps ← solveSepEq hypPred targetPred | return none
    let hEq ← mkAppM ``congrArg #[mkApp (mkConst ``IxCC.X86.Proof.SepPred.satisfies) hypMem, hSeps]
    return some (← mkAppM ``Eq.mp #[hEq, hypExpr])
  else if !targetIsSat && !hypIsSat then
    unless ← matchAtom (← reduceProjectionApp targetMem) (← reduceProjectionApp hypMem) do
      return none
    let some hSeps ← solveSepEq hypPred targetPred | return none
    let hFunEq ← mkAppM ``congrFun #[hSeps, hypMem]
    return some (← mkAppM ``Eq.mp #[hFunEq, hypExpr])
  else
    let tFrag ← if targetIsSat then
        mkAppM ``IxCC.X86.Proof.MemFrag.ofMemory #[targetMem]
      else pure targetMem
    let hFrag ← if hypIsSat then
        mkAppM ``IxCC.X86.Proof.MemFrag.ofMemory #[hypMem]
      else pure hypMem
    unless ← matchAtom (← reduceProjectionApp tFrag) (← reduceProjectionApp hFrag) do
      return none
    let some hSeps ← solveSepEq hypPred targetPred | return none
    let hFunEq ← mkAppM ``congrFun #[hSeps, hFrag]
    return some (← mkAppM ``Eq.mp #[hFunEq, hypExpr])

/-- Programmatic entry point for `ecancel`: attempts to close `goal` by separation-logic AC
cancellation. Returns `true` iff `goal` was solved. -/
def ecancelGoal (goal : MVarId) : MetaM Bool :=
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    withConfig (fun config => { config with assignSyntheticOpaque := true }) do
      -- 1. Predicate equality `P = Q`
      if target.isAppOfArity ``Eq 3 then
        let args := target.getAppArgs
        if let some proof ← solveSepEq args[1]! args[2]! then
          goal.assign proof
          return true
      -- 2. Entailment `P ⊢ₛ Q`
      if target.isAppOfArity ``IxCC.X86.Proof.SepPred.entails 2 then
        let P := target.getArg! 0
        let Q := target.getArg! 1
        if let some hSeps ← solveSepEq P Q then
          let proof ← withLocalDeclD `f (mkConst ``IxCC.X86.Proof.MemFrag) fun f => do
            withLocalDeclD `hf (mkApp P f) fun hf => do
              let hFunEq ← mkAppM ``congrFun #[hSeps, f]
              let body ← mkAppM ``Eq.mp #[hFunEq, hf]
              mkLambdaFVars #[f, hf] body
          goal.assign proof
          return true
      -- 3. Satisfaction from a local hypothesis (`m ⊨ P` or `f =⋆ P`)
      for localDecl? in (← getLCtx).decls.toArray.reverse do
        if let some localDecl := localDecl? then
          if let some proof ← solveFromHypothesis target localDecl then
            goal.assign proof
            return true
      return false

/-- `ecancel` (or `ecancel h`) closes separation-logic equalities (`P = Q`), entailments
(`P ⊢ₛ Q`), and heap satisfactions (`m ⊨ P`, `f =⋆ P`) in `O(n)` via `Lean.Meta.AC.rewriteUnnormalizedRefl`,
automatically synthesizing existential frame metavariables `?R`. -/
elab "ecancel" h:(term)? : tactic => withMainContext do
  let goal ← getMainGoal
  match h with
  | none =>
      let solved ← ecancelGoal goal
      unless solved do
        let target ← instantiateMVars (← goal.getType)
        throwError "ecancel: could not automatically solve goal {target}"
      replaceMainGoal []
  | some hStx =>
      let hE ← Term.elabTerm hStx none
      let target ← instantiateMVars (← goal.getType)
      let solved ← withConfig (fun config => { config with assignSyntheticOpaque := true }) do
        if let some proof ← solveFromExpr target hE then
          goal.assign proof
          return true
        return false
      unless solved do
        throwError "ecancel: could not solve goal {target} from {← inferType hE}"
      replaceMainGoal []

end IxCC.X86.Proof.Tactic
