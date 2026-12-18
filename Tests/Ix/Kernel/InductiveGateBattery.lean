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

Every row hands Lean's `replay` and the installer the block with recursors (`.consts`), so
that through `checkDeclU` the recogniser reads the block and the row is refused by its check at
that check's call point, not declined by shape recognition. The recursors are Lean's, generated
for a control Lean accepts, the one block or the other a forger would start from:

- the G2 rows: the block with the member constant at the occurrence the row is about replaced
  by a placeholder axiom (`Hole`) of the same type and levels, the recursors renamed back
  (`batteryG2Row`): Lean's construction on the block's own constructor types, with that
  occurrence read as a non-recursive field;
- `corner_tshadow_aux_nonfield_bad`: the block itself, which Lean accepts, one recursor's rules
  then forged;
- `level_complete_leq`: the block at the equivalent sort `Sort (u+1)`;
- `nested_aux_clash`: the block itself, generated before the clashing constant is declared.

Measured against `kernel-0.5-k3`: Lean's replay rejects every row; the installer refuses the
G2 rows at G2 and the G6 row at G6, and accepts the two differences.
-/

namespace GateInstall

def batteryRefs : String := "con-leche e3f386afa tests/e2e; Tests/Fixtures/con-leche-e2e/ix-verdicts.tsv"

/-- `synthConsts d`, each constructor with its field count. -/
def batteryTypeCtors (d : Declaration) : Array ConstantInfo :=
  (synthConsts d).map fun
    | .ctorInfo c => .ctorInfo { c with numFields := pis c.type - c.numParams }
    | ci => ci
where pis : Expr → Nat
  | .forallE _ _ b _ => pis b + 1
  | _ => 0

/-- Lean's `replay` of `d`'s types and constructors with the recursors Lean generates for
`control`, renamed by `rename`, over the current environment. -/
def batteryReplay (d control : Declaration) (rename : Name → Option Name) : FixM LeanVerdict := do
  let before := (← getEnv).toKernelEnv
  let .ok cenv ← leanAdd control | throwError "Lean rejects the control"
  let fam := (leanFamily cenv (memberNames control)).map (renameRec rename)
  leanReplayThen before (memberNames d) (batteryTypeCtors d ++ fam.toArray.map .recInfo)

/-- A G2 row. `mk X` is the block with the occurrence the row is about headed by `X`: the
block is `mk T`, the control `mk Hole`, with `Hole : holeTy` at levels `holeLps` declared
after the containers `pre`. -/
def batteryG2Row (case summary : String) (pre : List Declaration) (T : Name)
    (holeLps : List Name) (holeTy : Expr) (mk : Name → Declaration) : Fixture :=
  { id := s!"battery/{case}", summary, refs := s!"{g2Refs}; {batteryRefs}", closes := "gate G, G2",
    lean := .reject "invalid occurrence of datatype", command := cReplay, gate := .reject,
    run := do
      let hole := T.getPrefix ++ `Hole
      for p in pre do addDecl p
      addDecl (.axiomDecl { name := hole, levelParams := holeLps, type := holeTy, isUnsafe := false })
      let d := mk T
      pure (← batteryReplay d (mk hole) fun n => if n == hole then some T else none, g2Gate d) }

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
  let tt := pi ty0 ty0
  [ batteryG2Row "uh_root_beta_param"
      "T (α) | mk : (fun y => T y) α → T α: the member at a bound variable, uniform only after β"
      [] `GBa.T [] tt fun X => unary `GBa.T [(`GBa.T.mk, pi ty0 (pi
        (.app (lam ty0 (.app (cst X) (.bvar 0))) (.bvar 0)) (.app (cst `GBa.T) (.bvar 1))))],
    batteryG2Row "uh_nest_key_beta_param"
      "T (α) | mk : List ((fun y => T y) α) → T α: the same inside a container argument"
      [] `GBb.T [] tt fun X => unary `GBb.T [(`GBb.T.mk, pi ty0 (pi
        (L (.app (lam ty0 (.app (cst X) (.bvar 0))) (.bvar 0))) (.app (cst `GBb.T) (.bvar 1))))],
    batteryG2Row "uh_param_domain"
      "T (α : (fun _ => Type) (T Nat)) | mk : T α: the member in a constructor's parameter domain"
      [] `GBc.T [] tt fun X => unary `GBc.T [(`GBc.T.mk,
        pi (.app (lam ty0 ty0) (.app (cst X) nat)) (.app (cst `GBc.T) (.bvar 0)))],
    batteryG2Row "restrict_a28_m2prime_phantom"
      "T.{u} : Type | mk : P T.{0} → T.{u}, P phantom: the member at other levels in an unused container argument"
      [phantom `GBd.P] `GBd.T [`u] ty0 fun X => indDecl [`u] 0 [ity `GBd.T ty0
        [(`GBd.T.mk, pi (.app (cst `GBd.P) (cst X [.zero])) (cst `GBd.T [u]))]],
    batteryG2Row "restrict_a29_m3_phantom_unapplied"
      "T (α) | mk : Wrap T → T α, Wrap phantom: the member unapplied in an unused container argument"
      [wrap `GBe.Wrap] `GBe.T [] tt fun X => unary `GBe.T [(`GBe.T.mk, pi ty0 (pi
        (.app (cst `GBe.Wrap) (cst X)) (.app (cst `GBe.T) (.bvar 1))))],
    batteryG2Row "complete_m3_proj_unapplied"
      "T (α) | mk : List ((T, α).1 α) → T α: the member unapplied under a projection"
      [] `GBf.T [] tt fun X => unary `GBf.T [(`GBf.T.mk, pi ty0 (pi
        (L (.app (.proj ``Prod 0 (pairTy tt ty0 (cst X) (.bvar 0))) (.bvar 0)))
        (.app (cst `GBf.T) (.bvar 1))))],
    batteryG2Row "complete_m3_proj_phantom"
      "T (α) | mk : List ((T Nat, α).2) → T α: the member at a non-parameter under a projection that discards it"
      [] `GBg.T [] tt fun X => unary `GBg.T [(`GBg.T.mk, pi ty0 (pi
        (L (.proj ``Prod 1 (pairTy ty0 ty0 (.app (cst X) nat) (.bvar 0))))
        (.app (cst `GBg.T) (.bvar 1))))],
    batteryG2Row "restrict_m2_defeq_levels"
      "T.{u} : Type | mk : (fun _ => Nat) T.{max u u} → T.{u}: the member at an equivalent level spelling"
      [] `GBh.T [`u] ty0 fun X => indDecl [`u] 0 [ity `GBh.T ty0
        [(`GBh.T.mk, pi (.app (lam ty0 nat) (cst X [.max u u])) (cst `GBh.T [u]))]],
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
      lean := .reject "universe level", command := cReplay, gate := .ok,
      differs := some "IxCK's level comparison is complete; Lean 4.34.1's is not and rejects (Lean 4.38.0 accepts, lean4#15198)",
      run := do
        -- the control: the same block at the equivalent sort `Sort (u+1)`, which Lean accepts
        let block := fun (s : Level) =>
          indDecl [`u] 0 [ity `GBj.A (.sort s) [(`GBj.A.mk, pi (.sort u) (cst `GBj.A [u]))]]
        pure (← batteryReplay (block (.max (.succ .zero) (.imax (.succ u) u))) (block (.succ u))
          fun _ => none, .ok) },
    { id := "battery/nested_aux_clash",
      summary := "def _nested.List_1.cons, then T | mk : List T → T: a constant named as Lean's auxiliary constructor",
      refs := s!"IC:467, IC:514 (check_name on the auxiliary declarations); {batteryRefs}",
      closes := "none (auxiliary names)",
      lean := .reject "already been declared", command := cReplay, gate := .ok,
      differs := some "the installer keys the auxiliary types structurally (gateAuxKey) and mints no `_nested` names, so nothing clashes with a constant of that name",
      run := do
        -- the control: the same block, generated before the clashing constant is declared
        let d := indDecl [] 0 [ity `GBk.T ty0 [(`GBk.T.mk, pi (L (cst `GBk.T)) (cst `GBk.T))]]
        let .ok cenv ← leanAdd d | throwError "Lean rejects the control"
        let fam := leanFamily cenv (memberNames d)
        addDecl (defnD `_nested.List_1.cons (pi ty0 ty0) (lam ty0 (L (.bvar 0))))
        pure (← leanReplayThen (← getEnv).toKernelEnv (memberNames d)
          ((← typeCtorConsts cenv (memberNames d)) ++ fam.toArray.map .recInfo), .ok) } ]

end GateInstall
