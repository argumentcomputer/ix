import Ix.Meta
import Tests.Ix.IxVM.Harness
import Tests.Ix.IxVM.ModeledProjDefs

/-! # Modeled structure projections: positive coverage and negative controls

Tests certified `.proj` support on 1-constructor, 0-index, never-zero-sort members of
mutual/nested inductive blocks under `IX_AIUR_CIRCUIT_VERDICT=1`:

* **Positive fixtures**:
  - Nested-recursive 1-constructor structures (`NestedDoc`, `MyTree`, `NatTree`, `DepNested`,
    `SortPolyParam`), including `nP = 0` and `nP > 0`, `Prop` fields, `Sort u` fields,
    dependent fields, and definitional ι-reduction theorems (`rfl`).
  - Mutual-recursive 1-constructor structures (`GuardedExp` / `GuardedExprs`), both
    projection functions and nested definitional ι-reduction theorems (`rfl`).
  - Live Lean 4 core projections on nested structures (`Lean.Doc.Part.{title,content,subParts}`,
    `Lean.Language.SnapshotTree.{element,children}`, `Lean.Lsp.Ipc.CallHierarchy.{item,children}`,
    `Lean.Lsp.Ipc.ModuleHierarchy.{item,children}`).
  - A sort-polymorphic field whose type is an earlier field (`SortPolyField.elem`, which Lean
    accepts): the checked route installs it with the block's projection table, guarded by the
    field's sort.
* **No model advice**: neither IxVM-A nor IxVM-C reads model advice (there is no model channel),
  so every case runs on the bare environment.
* **Disallowed `.proj` targets on mutual/nested blocks (must reject)**:
  - 2-constructor mutual inductive (`TwoCtorMutA`).
  - 0-constructor mutual inductive (`ZeroCtorMutA`).
  - Indexed nested 1-constructor inductive (`IndexedNested`).
  - `Prop` mutual 1-constructor inductive (`PropMutA`).
  - Universe-polymorphic (`Sort u`, maybe-zero) mutual 1-constructor inductive.
  - Out-of-bounds field index (`idx = 3`) on `NestedDoc`. -/

namespace Tests.Ix.IxVM.ModeledProj

open IxVM.ClaimHarness

private abbrev E := Ixon.Expr

private def defs (s : String) : Lean.Name :=
  s.splitOn "." |>.foldl (init := `Tests.Ix.IxVM.ModeledProjDefs) Lean.Name.mkStr

private def put (env : Ixon.Env) (c : Ixon.Constant)
    (hint : Lean.ReducibilityHints := .regular 0) : Ixon.Env × Address :=
  let a := Address.blake3 (Ixon.serConstant c)
  let env := env.storeConst a c
  let env := match c.info with
    | .defn _ | .dPrj _ => { env with anonHints := env.anonHints.insert a hint }
    | _ => env
  (env, a)

private def positiveDefs : Array String := #[
  "NestedDoc.title", "NestedDoc.rank", "NestedDoc.subParts",
  "nestedDocTitleIota", "nestedDocRankIota", "nestedDocSubPartsIota",
  "MyTree.left", "MyTree.right", "MyTree.kids",
  "myTreeLeftIota", "myTreeRightIota",
  "NatTree.left", "NatTree.right", "natTreeLeftIota",
  "DepNested.idx", "DepNested.fin", "DepNested.proof", "DepNested.val", "DepNested.kids",
  "depNestedFinIota", "depNestedProofIota", "depNestedValIota",
  "SortPolyParam.elem", "SortPolyParam.kids",
  "sortPolyParamTypeIota", "sortPolyParamPropIota",
  "GuardedExp.guard", "GuardedExp.body", "GuardedExprs.binds", "GuardedExprs.gdes",
  "guardedExpGuardIota", "guardedExprsBindsIota", "guardedExpNestedProjIota"
]

private def negativeBaseDefs : Array String := #[
  "TwoCtorMutA", "ZeroCtorMutA", "IndexedNested", "PropMutA"
]

/-- A projection Lean accepts at a field whose sort is the type of an earlier field: a positive
case on the checked route, which installs it with the block's projection table. -/
private def sortPolyDepDefs : Array String := #["SortPolyField.elem"]

private def liveLeanCoreProjs : Array Lean.Name := #[
  `Lean.Doc.Part.title,
  `Lean.Doc.Part.content,
  `Lean.Doc.Part.subParts,
  `Lean.Language.SnapshotTree.element,
  `Lean.Language.SnapshotTree.children,
  `Lean.Lsp.Ipc.CallHierarchy.item,
  `Lean.Lsp.Ipc.CallHierarchy.children,
  `Lean.Lsp.Ipc.ModuleHierarchy.item,
  `Lean.Lsp.Ipc.ModuleHierarchy.children
]

/-- Construct a hand-built definition `fun (x : ty) => x.<fieldIdx>` projecting out of `typeA`. -/
private def mkProjFn (env : Ixon.Env) (typeA retA : Address) (fieldIdx : UInt64)
    (extraRefs : Array Address := #[]) (typeArgs : Array E := #[]) : Ixon.Env × Address :=
  let dom : E := typeArgs.foldl Ixon.Expr.app (.ref 0 #[])
  let c : Ixon.Constant := ⟨.defn ⟨.defn, .safe, {}, 0,
    .all dom (.ref 1 #[]),
    .lam dom (.prj 0 fieldIdx (.var 0))⟩,
    #[], #[typeA, retA] ++ extraRefs, #[],
    #[⟨false, 0, 0, #[.never {}]⟩, ⟨false, 1, 0, #[.never {}]⟩]⟩
  put env c

/-- Construct a hand-built 1-constructor `Sort u` (maybe-zero sort) mutual inductive pair
and a projection on its first member. -/
private def sortPolyMutProjCase : Except String Case := do
  let env ← withRoleTable {} (← Ix.Kernel.Reader.defaultTableBytes)
  let table ← Ix.Kernel.Reader.defaultTable
  let some natA := table.addressOf? .nat | throw "default table lacks Nat"
  let ctor0 (typ : E) : Ixon.Constructor :=
    { isUnsafe := false, lvls := 1, cidx := 0, params := 0, fields := 1, typ }
  -- SortPolyA.{u} : Sort u | mk : SortPolyB.{u} → SortPolyA.{u}
  -- SortPolyB.{u} : Sort u | mk : SortPolyA.{u} → SortPolyB.{u}
  let block : Ixon.Constant := ⟨.muts #[
      .indc ⟨false, 1, 0, 0, .sort 0, #[ctor0 (.all (.recur 1 #[0]) (.recur 0 #[0]))]⟩,
      .indc ⟨false, 1, 0, 0, .sort 0, #[ctor0 (.all (.recur 0 #[0]) (.recur 1 #[0]))]⟩],
    #[], #[], #[.var 0],
    #[⟨false, 1, 0, #[.ifAllZero #[0] {}]⟩, ⟨false, 3, 0, #[.ifAllZero #[0] {}]⟩]⟩
  let (env, b) := put env block
  let (env, aA) := put env ⟨.iPrj ⟨0, b⟩, #[], #[], #[], #[]⟩
  let (env, bA) := put env ⟨.iPrj ⟨1, b⟩, #[], #[], #[], #[]⟩
  let (env, _) := put env ⟨.cPrj ⟨0, 0, b⟩, #[], #[], #[], #[]⟩
  let (env, _) := put env ⟨.cPrj ⟨1, 0, b⟩, #[], #[], #[], #[]⟩
  -- f.{u} : SortPolyA.{u} → SortPolyB.{u} := fun x => x.1
  let (env, fnA) := put env ⟨.defn ⟨.defn, .safe, {}, 1,
    .all (.ref 0 #[0]) (.ref 1 #[0]),
    .lam (.ref 0 #[0]) (.prj 0 0 (.var 0))⟩,
    #[], #[aA, bA], #[.var 0],
    #[⟨false, 0, 0, #[.ifAllZero #[0] {}]⟩, ⟨false, 1, 0, #[.ifAllZero #[0] {}]⟩]⟩
  let _ := natA
  let ctx ← Ix.ClaimContext.ofEnv env true
  Case.ofClaim "modeled-proj negative: Sort u (maybe-zero) mutual 1-ctor inductive"
    env (.check ctx fnA none) (accept := false)

def run (leanEnv : Lean.Environment) : IO UInt32 := do
  let localNames : Array Lean.Name :=
    (positiveDefs ++ negativeBaseDefs ++ sortPolyDepDefs).map defs ++ #[``Nat, ``Nat.zero]
  let missing := localNames.filter (!leanEnv.constants.contains ·)
  unless missing.isEmpty do
    IO.eprintln s!"[ixvm-modeled-proj] missing fixture constants: {missing}"
    return 1
  let livePresent := liveLeanCoreProjs.filter (leanEnv.constants.contains ·)
  if livePresent.isEmpty then
    IO.eprintln "[ixvm-modeled-proj] expected live Lean core projections in environment"
    return 1
  let env ← loadSharedIxonEnv (localNames ++ livePresent) leanEnv
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv env true)
  let mut cases : Array Builder := #[]

  -- 1. Positive fixture cases (nested, mutual, parameterized, Prop/Sort-u/dependent fields, ι)
  for s in positiveDefs ++ sortPolyDepDefs do
    let a ← lookupAddr env (defs s)
    cases := cases.push fun _ =>
      Case.ofClaim s!"modeled-proj positive: {s}" env (.check ctx a none) (accept := true)

  -- 2. Live real-world Lean 4 core projections
  for nm in livePresent do
    let a ← lookupAddr env nm
    cases := cases.push fun _ =>
      Case.ofClaim s!"modeled-proj live core: {nm}" env (.check ctx a none) (accept := true)

  -- 3. Disallowed `.proj` targets on mutual/nested blocks (all must reject)
  let natA ← lookupAddr env ``Nat
  let natZeroA ← lookupAddr env ``Nat.zero
  let twoCtorA ← lookupAddr env (defs "TwoCtorMutA")
  let zeroCtorA ← lookupAddr env (defs "ZeroCtorMutA")
  let idxNestedA ← lookupAddr env (defs "IndexedNested")
  let propMutA ← lookupAddr env (defs "PropMutA")
  let nestedDocA ← lookupAddr env (defs "NestedDoc")

  let (env2, proj2A) := mkProjFn env twoCtorA natA 0
  cases := cases.push fun _ =>
    Case.ofClaim "modeled-proj negative: 2-ctor mutual inductive"
      env2 (.check ctx proj2A none) (accept := false)

  let (env0c, proj0A) := mkProjFn env zeroCtorA natA 0
  cases := cases.push fun _ =>
    Case.ofClaim "modeled-proj negative: 0-ctor mutual inductive"
      env0c (.check ctx proj0A none) (accept := false)

  let (envIdx, projIdxA) := mkProjFn env idxNestedA natA 0 #[natZeroA] #[.ref 2 #[]]
  cases := cases.push fun _ =>
    Case.ofClaim "modeled-proj negative: indexed nested 1-ctor inductive"
      envIdx (.check ctx projIdxA none) (accept := false)

  let (envProp, projPropA) := mkProjFn env propMutA natA 0
  cases := cases.push fun _ =>
    Case.ofClaim "modeled-proj negative: Prop mutual 1-ctor inductive"
      envProp (.check ctx projPropA none) (accept := false)

  let (envOob, projOobA) := mkProjFn env nestedDocA natA 3
  cases := cases.push fun _ =>
    Case.ofClaim "modeled-proj negative: out-of-bounds field index on NestedDoc"
      envOob (.check ctx projOobA none) (accept := false)

  if ixvmC then
    let sortPolyDepA ← lookupAddr env (defs "SortPolyField.elem")
    cases := cases.push fun _ =>
      Case.ofClaim "modeled-proj negative: sort-polymorphic field depending on earlier field"
        env (.check ctx sortPolyDepA none) (accept := false)

  cases := cases.push fun _ => sortPolyMutProjCase

  runCases "ixvm-modeled-proj" cases (circuit := some true)

end Tests.Ix.IxVM.ModeledProj
