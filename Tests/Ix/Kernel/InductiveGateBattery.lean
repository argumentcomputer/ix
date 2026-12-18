/-!
# The conformance battery's inductive rows, for the inductive installer's fixture test

con-leche's end-to-end fixtures that Lean v4.34.1 rejects and `ixck` at `kernel-0.5-k0`
accepts (`Tests/Fixtures/con-leche-e2e/ix-verdicts.tsv`), restated as blocks in the
fixture format of `Tests/Ix/Kernel/InductiveGateInstall.lean` on `kernel-0.5-k3`, so
that each runs through the gate check that is to refuse it and through
`Ix.Kernel.checkDeclU`.

This file is data for that test, not a module of this branch: it uses the test's
definitions (`Fixture`, `syntacticRow`, `g2Gate`, `admit!`, `leanReplayThen`,
`recursorsEq`, …) and the gate modules, which are not on `kernel-0.5-k0`. To run it,
paste the namespace's contents into `InductiveGateInstall.lean` before `def fixtures`,
and add `batteryFixtures` to `fixtures`.

Rows of the battery that the test already has, with the same block:

| battery fixture | existing row |
| --- | --- |
| `uh_let_erase_type` | `G2/let_type` |
| `uh_let_erase_value` | `G2/let_value` |
| `uh_root_erase_nonunif` | `G2/param_in_redex` |
| `restrict_a27_m2prime_redex` | `G2/levels_in_redex` |
| `nested_nonuniform_param` | `G2/nested_nonuniform` (the upstream block's container and parameter differ: `E (w : W) \| mk : L (E (W.mk false)) → E w`) |
| `ind_defhead_param_bad` | `params/first_former_defhead` |

The rows below are the others. `level_complete_leq` and `nested_aux_clash` are differences
no gate check mirrors, and `differs` says why.

Through `checkDeclU`, a block Lean rejects is handed with no recursor (Lean generates
none), so the recogniser does not read it and the installer declines it ("shape not
recognised") before `leanGate` runs: on those rows the installer column shows the refusal,
not the gate check at its call point. Only the G6 row, whose block Lean accepts before
the recursor is forged, reaches its check through the installer.
-/

namespace GateInstall

def batteryRefs : String := "con-leche e3f386afa tests/e2e; Tests/Fixtures/con-leche-e2e/ix-verdicts.tsv"

/-- A G2 row whose block needs auxiliary declarations (containers) added first. -/
def batteryG2Row (case summary : String) (pre : List Declaration) (d : Declaration) : Fixture :=
  { id := s!"battery/{case}", summary, refs := s!"{g2Refs}; {batteryRefs}", closes := "gate G, G2",
    lean := .reject "invalid occurrence of datatype", command := cAdd, gate := .reject,
    run := do
      for p in pre do addDecl p
      pure (.ofExcept (← leanAdd d), g2Gate d) }

/-- Wrap the last argument of every application of `recN` in `(fun x : ty => x)`. -/
def wrapRecArg (recN : Name) (ty : Expr) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isApp && t.getAppFn.isConstOf recN then
      let args := t.getAppArgs
      some (mkAppN t.getAppFn (args.pop.push (.app (lam ty (.bvar 0)) args.back!)))
    else none

def batteryFixtures : List Fixture :=
  let u := Level.param `u
  let L := fun (e : Expr) => Expr.app (cst ``List [.zero]) e
  -- `P (α : Type) | mk : P α`: a container that does not use its parameter
  let phantom := fun (P : Name) =>
    indDecl [] 1 [ity P (pi ty0 ty0) [(P ++ `mk, pi ty0 (.app (cst P) (.bvar 0)))]]
  -- `Wrap (F : Type → Type) | mk : Nat → Wrap F`
  let wrap := fun (W : Name) =>
    indDecl [] 1 [ity W (pi (pi ty0 ty0) ty0) [(W ++ `mk, pi (pi ty0 ty0) (pi nat (.app (cst W) (.bvar 1))))]]
  let pairTy := fun (a b x y : Expr) => mkAppN (cst ``Prod.mk [.succ .zero, .succ .zero]) #[a, b, x, y]
  [ batteryG2Row "uh_root_beta_param"
      "T (α) | mk : (fun y => T y) α → T α: the member at a bound variable, uniform only after β"
      [] (unary `GBa.T [(`GBa.T.mk, pi ty0 (pi (.app (lam ty0 (.app (cst `GBa.T) (.bvar 0))) (.bvar 0))
        (.app (cst `GBa.T) (.bvar 1))))]),
    batteryG2Row "uh_nest_key_beta_param"
      "T (α) | mk : List ((fun y => T y) α) → T α: the same inside a container argument"
      [] (unary `GBb.T [(`GBb.T.mk, pi ty0 (pi (L (.app (lam ty0 (.app (cst `GBb.T) (.bvar 0))) (.bvar 0)))
        (.app (cst `GBb.T) (.bvar 1))))]),
    batteryG2Row "uh_param_domain"
      "T (α : (fun _ => Type) (T Nat)) | mk : T α: the member in a constructor's parameter domain"
      [] (unary `GBc.T [(`GBc.T.mk, pi (.app (lam ty0 ty0) (.app (cst `GBc.T) nat)) (.app (cst `GBc.T) (.bvar 0)))]),
    batteryG2Row "restrict_a28_m2prime_phantom"
      "T.{u} : Type | mk : P T.{0} → T.{u}, P phantom: the member at other levels in an unused container argument"
      [phantom `GBd.P]
      (indDecl [`u] 0 [ity `GBd.T ty0 [(`GBd.T.mk, pi (.app (cst `GBd.P) (cst `GBd.T [.zero])) (cst `GBd.T [u]))]]),
    batteryG2Row "restrict_a29_m3_phantom_unapplied"
      "T (α) | mk : Wrap T → T α, Wrap phantom: the member unapplied in an unused container argument"
      [wrap `GBe.Wrap]
      (unary `GBe.T [(`GBe.T.mk, pi ty0 (pi (.app (cst `GBe.Wrap) (cst `GBe.T)) (.app (cst `GBe.T) (.bvar 1))))]),
    batteryG2Row "complete_m3_proj_unapplied"
      "T (α) | mk : List ((T, α).1 α) → T α: the member unapplied under a projection"
      [] (unary `GBf.T [(`GBf.T.mk, pi ty0 (pi
        (L (.app (.proj ``Prod 0 (pairTy (pi ty0 ty0) ty0 (cst `GBf.T) (.bvar 0))) (.bvar 0)))
        (.app (cst `GBf.T) (.bvar 1))))]),
    batteryG2Row "complete_m3_proj_phantom"
      "T (α) | mk : List ((T Nat, α).2) → T α: the member at a non-parameter under a projection that discards it"
      [] (unary `GBg.T [(`GBg.T.mk, pi ty0 (pi
        (L (.proj ``Prod 1 (pairTy ty0 ty0 (.app (cst `GBg.T) nat) (.bvar 0))))
        (.app (cst `GBg.T) (.bvar 1))))]),
    batteryG2Row "restrict_m2_defeq_levels"
      "T.{u} : Type | mk : (fun _ => Nat) T.{max u u} → T.{u}: the member at an equivalent level spelling"
      [] (indDecl [`u] 0 [ity `GBh.T ty0
        [(`GBh.T.mk, pi (.app (lam ty0 nat) (cst `GBh.T [.max u u])) (cst `GBh.T [u]))]]),
    -- G6: the auxiliary recursor's rule recurses on `(fun x => x) tail`
    let d := indDecl [] 0 [ity `GBi.Tr ty0 [(`GBi.Tr.node, pi (L (cst `GBi.Tr)) (cst `GBi.Tr))]]
    { id := "battery/corner_tshadow_aux_nonfield_bad",
      summary := "Tr | node : List Tr → Tr, Tr.rec_1's cons rule recursing on (fun x => x) tail",
      refs := s!"{recEqRefs}; {batteryRefs}", closes := "gate G, G6",
      lean := .reject "Invalid recursor", command := cReplay, gate := .reject,
      run := do
        let names := memberNames d
        let (before, after) ← admit! d
        let fam := leanFamily after names
        let aux := auxRecName `GBi.Tr 1
        let cs := mapRec aux (fun rv => { rv with rules := rv.rules.map fun rl =>
            { rl with rhs := wrapRecArg aux (L (cst `GBi.Tr)) rl.rhs } })
          (← blockConsts after names)
        let given := familyBy (findIn cs) names
        pure (← leanReplayThen before names cs,
          recursorsEq (given.map (recTerms [])) (fam.map (recTerms []))) },
    -- by-design differences
    { id := "battery/level_complete_leq",
      summary := "A.{u} : Sort (max 1 (imax (u+1) u)) | mk : Sort u → A: the field's level is below the type's only by a complete comparison",
      refs := s!"IC:521-560 (check_constructors, the field universe test); {batteryRefs}",
      closes := "none (level comparison)",
      lean := .reject "universe level", command := cAdd, gate := .ok,
      differs := some "IxCK's level comparison is complete; Lean 4.34.1's is not and rejects (Lean 4.38.0 accepts, lean4#15198)",
      run := do
        let d := indDecl [`u] 0 [ity `GBj.A (.sort (.max (.succ .zero) (.imax (.succ u) u)))
          [(`GBj.A.mk, pi (.sort u) (cst `GBj.A [u]))]]
        pure (.ofExcept (← leanAdd d), .ok) },
    { id := "battery/nested_aux_clash",
      summary := "def _nested.List_1.cons, then T | mk : List T → T: a constant named as Lean's auxiliary constructor",
      refs := s!"IC:467, IC:514 (check_name on the auxiliary declarations); {batteryRefs}",
      closes := "none (auxiliary names)",
      lean := .reject "already been declared", command := cAdd, gate := .ok,
      differs := some "the installer keys the auxiliary types structurally (gateAuxKey) and mints no `_nested` names, so nothing clashes with a constant of that name",
      run := do
        addDecl (defnD `_nested.List_1.cons (pi ty0 ty0) (lam ty0 (L (.bvar 0))))
        let d := indDecl [] 0 [ity `GBk.T ty0 [(`GBk.T.mk, pi (L (cst `GBk.T)) (cst `GBk.T))]]
        pure (.ofExcept (← leanAdd d), .ok) } ]

end GateInstall
