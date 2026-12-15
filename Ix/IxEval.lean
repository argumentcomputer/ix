module

public import Lean
public meta import Ix.Replay
public meta import Ix.CompileCertified
public meta import Ix.Commit
public meta import Ix.ClaimContext

/-!
  `#ixeval`: evaluate a term through the ix pipeline and surface the
  content-addressed evaluation claim.

  `#ixeval t` elaborates `t`, computes a candidate normal form with `Meta.reduceAll`,
  compiles the term's reference closure with the certified Lean compiler, and
  builds an `Ix.Claim.eval` from the input and output content
  addresses (`Ix.Commit.evalClaim`). The reduced value, the claim, and
  its digest (blake3 of the serialized claim — the public input
  `verify_claim` consumes) are reported.

  This is the evaluation surface for `import_ixe`-materialized
  constants, which carry no compiled code and so are invisible to
  `#eval`: `#ixeval` reduces them kernel-style and anchors the result
  in ix's content addressing. The compile is scoped to the term's
  transitive reference closure, not the whole environment, so cost
  tracks the term.

  Proving the claim is out-of-band (`ix prove --claim <digest>`). An
  `Eval(input, output, assumptions)` claim (validator `erased-lean-v2`, never
  `erased-lean-v2-assumed`) names a safe body-bearing input constant and a safe
  standalone output definition with matching universe parameter count and
  structurally identical erased type. IxVM checks it by:
  1. typechecking `input` and its transitive closure (assumptions cannot waive `input`);
  2. authenticating `output` and checking exact universe-count and erased-type equality;
  3. recursively normalizing `input`'s body with the WHNF reducer (preserving opaque/theorem
     refs and compact symbolic arithmetic forms);
  4. structurally comparing that normal form with `output`'s unreduced erased body;
  5. typechecking `output` and its closure (and every non-assumed leaf of the context's
     user-axioms tree) under the claim's role binding and assumptions.

  **Verification policy & soundness status:** For handwritten `--ixvm-a`,
  `IxVM.Refinement.Endpoint.circuitComposed_eval_sound` yields a model and definitional
  equality (requiring an accepted binding run alongside the eval run), but does not prove
  normality; the default compiled `IxVM-C` route has no evaluation soundness theorem.
  Therefore `ix verify` refuses `eval` claims unless `--allow-eval-claim` is explicitly
  passed (`Ix/Cli/ClaimPolicy.lean`), and `ix compress` rejects them. Resource annotations
  are erased and termination is not asserted. Tested by `IxVMTests ixvm-eval` / `ixvm-eval-full`.

  Note on qualification: bare `Name`/`Expr` inside the `Ix` namespace
  resolve to ix's own mirror types, so Lean's are `Lean.`-qualified
  explicitly throughout (repo convention).
-/

public section

namespace Ix.IxEval

/-- `#ixeval t`: reduce `t`, compile its reference closure, and report
    the value plus the content-addressed evaluation claim. -/
syntax (name := ixEval) "#ixeval " term : command

open Lean Elab Command in
@[command_elab ixEval]
meta def elabIxEval : CommandElab := fun stx => do
  match stx with
  | `(command| #ixeval $t:term) =>
    let (outFmt, claimLine, digestLine) ← liftTermElabM do
      let input ← Term.elabTerm t none
      Term.synthesizeSyntheticMVarsNoPostponing
      let input ← Lean.instantiateMVars input
      if input.hasMVar then
        throwError "#ixeval: term has unresolved metavariables"
      if input.hasFVar then
        throwError "#ixeval: term has free variables"
      let output ← Lean.Meta.reduceAll input
      let type ← Lean.Meta.inferType input
      let lvls := (Lean.collectLevelParams default input).params.toList
      -- Closure-scoped compile: every constant reachable from the
      -- input, output, or type.
      let env ← getEnv
      let roots := Ix.Replay.expressionReferences input
        ++ Ix.Replay.expressionReferences output
        ++ Ix.Replay.expressionReferences type
      let mut seen : Lean.NameSet := {}
      let mut work : Array Lean.Name := roots.toArray
      let mut closure : List (Lean.Name × Lean.ConstantInfo) := []
      while !work.isEmpty do
        let n := work.back!
        work := work.pop
        if seen.contains n then continue
        seen := seen.insert n
        let some ci := env.find? n
          | throwError "#ixeval: unknown constant {n}"
        closure := (n, ci) :: closure
        for r in Ix.Replay.constantInfoReferences ci do
          unless seen.contains r do
            work := work.push r
        -- an inductive's recursors too: the binder-data annotator installs a block
        -- only with its recursor, and over a block it could not install the
        -- records get undecided binder data, which IxVM refuses
        if let .inductInfo v := ci then
          let recs := v.all.map Lean.mkRecName ++
            (List.range v.numNested).map fun i => Lean.Name.mkStr (v.all.headD v.name) s!"rec_{i + 1}"
          for r in recs do
            unless seen.contains r || !env.contains r do
              work := work.push r
      let phases ← Ix.CompileM.compilePhasesOf env closure
      let compileEnv := Ix.Commit.mkCompileEnv phases
      let ctx ← match Ix.ClaimContext.ofDefaultTable with
        | .ok ctx => pure ctx
        | .error e => throwError "#ixeval: {e}"
      let claim ← match Ix.Commit.evalClaim ctx compileEnv lvls input output
          type with
        | .ok claim => pure claim
        | .error e => throwError "#ixeval: claim build failed: {e}"
      let digest := Address.blake3 (Ix.Claim.ser claim)
      return (← Lean.Meta.ppExpr output, s!"{claim}", s!"{digest}")
    logInfo m!"{outFmt}\n{claimLine}\ndigest {digestLine}"
  | _ => throwUnsupportedSyntax

end Ix.IxEval

end
