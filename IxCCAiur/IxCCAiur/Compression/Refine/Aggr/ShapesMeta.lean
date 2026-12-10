import Lean
import Aiur.Generic.Observe

/-! # Tactics for many-path derivations (`Refine.Aggregation`)

A derived path lemma `«f».obs` gives one constructor of `«f».Path` per evaluation path of `f`.
For functions with many paths one proof script handles each path, and each path is a theorem of
its own:

* `consume_obs "M::f" with tac` names `hcur` the first hypothesis `ObsFn _ "M::f" …`, runs `tac`
  on it, and clears it; `repeat consume_obs …` processes every such hypothesis.
* `#obs_path_lemmas P pre M by tac` declares, for every constructor `c` of the inductive `P`
  whose parameters are `xs`, the theorem `pre.c : ∀ xs fields, M xs` proved by `tac`, and the
  theorem `pre.all : ∀ xs, P xs → M xs` that dispatches on the constructor. -/

set_option autoImplicit false

namespace Refine.Aggregation

open Lean Elab Tactic Meta

elab "consume_obs " s:str " with " t:tacticSeq : tactic => do
  let found ← withMainContext do
    let lctx ← getLCtx
    let mut res : Option FVarId := none
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``Aiur.Generic.SourceSemantics.ObsFn then
        if ty.getAppArgs.any (fun a => a == mkStrLit s.getString) then
          res := some d.fvarId
          break
    pure res
  let some fv := found | throwError "consume_obs: no derivation of {s.getString}"
  let g ← getMainGoal
  let g ← g.rename fv `hcur
  replaceMainGoal [g]
  evalTactic t
  evalTactic (← `(tactic| try clear $(mkIdent `hcur)))

open Command Term in
elab "#obs_path_lemmas " ind:ident pre:ident motive:term " by " tac:tacticSeq : command => do
  let indName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo ind)
  let some (.inductInfo iv) := (← getEnv).find? indName | throwError "not an inductive"
  let mut auxs : Array Name := #[]
  for ctor in iv.ctors do
    let declName := pre.getId ++ Name.mkSimple ctor.lastComponentAsString
    auxs := auxs.push declName
    liftTermElabM <| withCurrHeartbeats do
      let cinfo ← getConstInfo ctor
      let ty ← forallTelescope cinfo.type fun xs body => do
        let m ← elabTerm motive none
        let ps := body.getAppArgs
        mkForallFVars xs (mkAppN m ps).headBeta
      let ty ← instantiateMVars ty
      let pf ← elabTermEnsuringType (← `(by $tac)) ty
      synthesizeSyntheticMVarsNoPostponing
      let pf ← instantiateMVars pf
      addDecl (.thmDecl { name := declName, levelParams := [], type := ty, value := pf })
  let allName := pre.getId ++ `all
  liftTermElabM do
    let ty ← forallTelescope iv.type fun xs _ => do
      let pTy := mkAppN (Lean.mkConst indName) xs
      withLocalDeclD `p pTy fun p => do
        let m ← elabTerm motive none
        let concl := (mkAppN m xs).headBeta
        let motiveE ← mkLambdaFVars #[p] concl
        let minors ← auxs.mapM fun a => pure (mkAppN (Lean.mkConst a) xs)
        let casesOn := Lean.mkConst (indName ++ `casesOn)
        let value := mkAppN casesOn (xs ++ #[motiveE, p] ++ minors)
        let value ← mkLambdaFVars (xs.push p) value
        let ty ← mkForallFVars (xs.push p) concl
        pure (ty, value)
    let (ty, value) := ty
    let ty ← instantiateMVars ty
    let value ← instantiateMVars value
    addDecl (.thmDecl { name := allName, levelParams := [], type := ty, value := value })

end Refine.Aggregation
