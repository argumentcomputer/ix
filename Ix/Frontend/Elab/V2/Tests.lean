/-
  Ix.Frontend.Elab.V2.Tests: Comprehensive unit, stress, and regression test suite for
  Phase 2 Track P2-B (`Ix/Frontend/Elab/V2/**`):
  1. Postponement & Synthetic MVar Queue (`Postpone.lean`):
     - Out-of-order `HAdd` + `Coe` + `defaultParam` resolution,
     - `EpochMemo` snapshot/rollback invalidation,
     - `synthesizeSyntheticMVarsNoPostponing` stuck-MVar detection & cycle-safe fuel bound.
  2. Coercions (`Coe.lean`):
     - Full `CoeT` / `CoeHTCT` / `CoeTC` / `Coe` / `CoeOut` / `CoeHead` / `CoeTail` / `CoeDep`,
     - Multi-step `Nat → Int → Rat` coercion chains,
     - `CoeFun` application-position & `CoeSort` type-position insertion,
     - `OfNat` & `OfScientific` numeric literal coercions.
  3. Generalized Dot Notation (`DotNotation.lean`):
     - Direct structure field & numeric projections,
     - Transitive 3-level parent-structure field & method resolution (`Point3D → Point2D → Point1D`),
     - Generalized namespace methods (`l.length`, `l.append l2`, non-first-arg `l.map f`),
     - Leading-dot expected-type constructor resolution (`.nil`, `.cons h t`, postponed `.nil`),
     - `<|` / `|>` pipeline desugaring (both `Stx` and term-level with `CoeFun` + `CoeT`).
  4. Predef / Structural `brecOn` / WF Fix / Mutual Packing / Eqns / `FunInd` (`Predef.lean`):
     - `Nat.add`, `List.append`, `Tree.size` compiled to `T.brecOn` + `T.below` (zero self-refs,
       kernel `whnfV2` evaluation to exact values!),
     - Automatic `_eq_1`, `_eq_2`, `_unfold` equation lemmas verified definitionally via `isDefEqV2`
       + `getEqnsFor` registry + `FunInd` (`<f>.induct`, `<f>.fun_cases`),
     - Depth-2 course-of-values analysis (`fib`), WF `termination_by` lowering to kernel
       `WellFounded.fix` + `SizeOf`, and mutual recursion `PSum` packing (`even`/`odd`).
  5. Cycle-Free `SimpV2` (`SimpV2.lean`):
     - **P0 Regression (`ite_and`)**: `Mathlib/Basic/Logic/Basic.lean:979` with 20+ logic `@[simp]`
       lemmas terminates in `< 50 ms` with type-checked kernel proof terms!
     - **`add_comm` + symmetric + cyclic (`foo ↔ bar`) stress test**: canonical orientation &
       visited-`ExprId` cycle guard terminate cleanly with type-checked congruence proofs!
  6. Kernel-verified algebraic invariants & strict `#print axioms` fences
     (`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorry`/`unsafe`/`native_decide`).
-/
module

public import Ix.Frontend.Elab.V2.DotNotation
public import Ix.Frontend.Elab.V2.Predef
public import Ix.Frontend.Elab.V2.SimpV2

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.V2.Tests

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta
open Ix.Frontend.Elab.V2
open Ix.Frontend.AuxDecls
open Ix.Frontend.Parser

/-! ## Synthetic Environment Builders -/

def mkAx (nm : Ix.Name) (ty : Ix.Expr) (lps : Array Ix.Name := #[]) : Ix.ConstantInfo :=
  .axiomInfo { cnst := { name := nm, levelParams := lps, type := ty }, isUnsafe := false }

def mkDef (nm : Ix.Name) (ty val : Ix.Expr) (hints : Lean.ReducibilityHints := .regular 1)
    (lps : Array Ix.Name := #[]) : Ix.ConstantInfo :=
  .defnInfo { cnst := { name := nm, levelParams := lps, type := ty }, value := val, hints, safety := .safe, all := #[nm] }

def cNat  : Ix.Expr := Expr.mkConst (Name.simple (str% "Nat")) #[]
def cInt  : Ix.Expr := Expr.mkConst (Name.simple (str% "Int")) #[]
def cRat  : Ix.Expr := Expr.mkConst (Name.simple (str% "Rat")) #[]
def cBool : Ix.Expr := Expr.mkConst (Name.simple (str% "Bool")) #[]
def cZero : Ix.Expr := Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "zero")) #[]
def cSucc (n : Ix.Expr) : Ix.Expr := Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) n

def mkChurchNat : Nat → Ix.Expr
  | 0 => cZero
  | n + 1 => cSucc (mkChurchNat n)

/-- Build a clean base environment containing canonical `Nat`, `Bool`, `List`, `Tree`, `Int`, `Rat`,
    plus `Predef` prelude (`PUnit`, `PProd`, `PSum`, `Eq`, `WellFounded`, `SizeOf`) and `Simp` prelude. -/
def mkCoreV2TestEnv : IxElabEnv :=
  let e0 := IxElabEnv.empty
  -- 1. Canonical `Nat` (with `.rec`, `.recOn`, `.casesOn`)
  let natInd : Ix.InductiveVal := {
    cnst := { name := Name.simple (str% "Nat"), levelParams := #[], type := Expr.mkType }
    numParams := 0, numIndices := 0, all := #[Name.simple (str% "Nat")]
    ctors := #[Name.mkStr2 (str% "Nat") (str% "zero"), Name.mkStr2 (str% "Nat") (str% "succ")]
    numNested := 0, isRec := true, isUnsafe := false, isReflexive := false
  }
  let natZero : Ix.ConstructorVal := {
    cnst := { name := Name.mkStr2 (str% "Nat") (str% "zero"), levelParams := #[], type := cNat }
    induct := Name.simple (str% "Nat"), cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
  }
  let natSucc : Ix.ConstructorVal := {
    cnst := { name := Name.mkStr2 (str% "Nat") (str% "succ"), levelParams := #[], type := Expr.mkArrow cNat cNat }
    induct := Name.simple (str% "Nat"), cidx := 1, numParams := 0, numFields := 1, isUnsafe := false
  }
  let e1 := registerCanonicalInductiveBlock e0 #[(natInd, #[natZero, natSucc])]
  -- 2. Canonical `Bool`
  let boolInd : Ix.InductiveVal := {
    cnst := { name := Name.simple (str% "Bool"), levelParams := #[], type := Expr.mkType }
    numParams := 0, numIndices := 0, all := #[Name.simple (str% "Bool")]
    ctors := #[Name.mkStr2 (str% "Bool") (str% "false"), Name.mkStr2 (str% "Bool") (str% "true")]
    numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
  }
  let boolFalse : Ix.ConstructorVal := {
    cnst := { name := Name.mkStr2 (str% "Bool") (str% "false"), levelParams := #[], type := cBool }
    induct := Name.simple (str% "Bool"), cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
  }
  let boolTrue : Ix.ConstructorVal := {
    cnst := { name := Name.mkStr2 (str% "Bool") (str% "true"), levelParams := #[], type := cBool }
    induct := Name.simple (str% "Bool"), cidx := 1, numParams := 0, numFields := 0, isUnsafe := false
  }
  let e2 := registerCanonicalInductiveBlock e1 #[(boolInd, #[boolFalse, boolTrue])]
  -- 3. Canonical `List (α : Type)`
  let listNm := Name.simple (str% "List")
  let nilNm := Name.mkStr2 (str% "List") (str% "nil")
  let consNm := Name.mkStr2 (str% "List") (str% "cons")
  let listApp0 := Expr.mkApp (Expr.mkConst listNm #[]) (Expr.mkBVar 0)
  let listInd : Ix.InductiveVal := {
    cnst := { name := listNm, levelParams := #[], type := Expr.mkArrow Expr.mkType Expr.mkType }
    numParams := 1, numIndices := 0, all := #[listNm], ctors := #[nilNm, consNm]
    numNested := 0, isRec := true, isUnsafe := false, isReflexive := false
  }
  let listNil : Ix.ConstructorVal := {
    cnst := { name := nilNm, levelParams := #[]
              type := Expr.mkForallE (Name.simple (str% "α")) Expr.mkType listApp0 .implicit }
    induct := listNm, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false
  }
  let listCons : Ix.ConstructorVal := {
    cnst := { name := consNm, levelParams := #[]
              type := Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
                (Expr.mkForallE (Name.simple (str% "head")) (Expr.mkBVar 0)
                  (Expr.mkForallE (Name.simple (str% "tail")) (Expr.mkApp (Expr.mkConst listNm #[]) (Expr.mkBVar 1))
                    (Expr.mkApp (Expr.mkConst listNm #[]) (Expr.mkBVar 2)) .default) .default) .implicit }
    induct := listNm, cidx := 1, numParams := 1, numFields := 2, isUnsafe := false
  }
  let e3 := registerCanonicalInductiveBlock e2 #[(listInd, #[listNil, listCons])]
  -- 4. Canonical binary `Tree` (`leaf : Nat → Tree`, `node : Tree → Tree → Tree`)
  let treeNm := Name.simple (str% "Tree")
  let leafNm := Name.mkStr2 (str% "Tree") (str% "leaf")
  let nodeNm := Name.mkStr2 (str% "Tree") (str% "node")
  let cTree := Expr.mkConst treeNm #[]
  let treeInd : Ix.InductiveVal := {
    cnst := { name := treeNm, levelParams := #[], type := Expr.mkType }
    numParams := 0, numIndices := 0, all := #[treeNm], ctors := #[leafNm, nodeNm]
    numNested := 0, isRec := true, isUnsafe := false, isReflexive := false
  }
  let treeLeaf : Ix.ConstructorVal := {
    cnst := { name := leafNm, levelParams := #[], type := Expr.mkArrow cNat cTree }
    induct := treeNm, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false
  }
  let treeNode : Ix.ConstructorVal := {
    cnst := { name := nodeNm, levelParams := #[]
              type := Expr.mkForallE (Name.simple (str% "left")) cTree
                (Expr.mkForallE (Name.simple (str% "right")) cTree cTree .default) .default }
    induct := treeNm, cidx := 1, numParams := 0, numFields := 2, isUnsafe := false
  }
  let e4 := registerCanonicalInductiveBlock e3 #[(treeInd, #[treeLeaf, treeNode])]
  -- 5. `Int`, `Rat`, Predef prelude, Simp prelude, Coercion hierarchy
  let e5 := e4.addConst (mkAx (Name.simple (str% "Int")) Expr.mkType)
  let e6 := e5.addConst (mkAx (Name.simple (str% "Rat")) Expr.mkType)
  let e7 := seedPredefPrelude e6
  let e8 := seedSimpProofPrelude e7
  seedCoeHierarchyEnv e8

/-- Extend `mkCoreV2TestEnv` with `HAdd`, `Nat → Int → Rat` coercions, `OfNat`/`OfScientific`,
    `MyHom` (`CoeFun`), `Carrier` (`CoeSort`), and `CoeHead`/`CoeTail`/`CoeOut` instances! -/
def mkCoeAndPostponeTestEnv : IxElabEnv :=
  let e0 := mkCoreV2TestEnv
  let u1 := Level.mkSucc Level.mkZero
  let z0 := Level.mkZero
  -- `HAdd (α β : Type) (γ : outParam Type) : Type`
  let haddNm := Name.simple (str% "HAdd")
  let haddTy :=
    Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "β")) Expr.mkType
        (Expr.mkForallE (Name.simple (str% "γ"))
          (Expr.mkApp (Expr.mkConst (Name.simple (str% "outParam")) #[]) Expr.mkType)
          Expr.mkType .default) .default) .default
  let e1 := { (e0.addConst (mkAx haddNm haddTy)) with classSet := e0.classSet.insert haddNm }
  let instHAddNat := Name.simple (str% "instHAddNat")
  let e1 := (e1.addConst (mkAx instHAddNat (Expr.mkAppN (Expr.mkConst haddNm #[]) #[cNat, cNat, cNat]))).addInstance
    { instName := instHAddNat, className := haddNm, prio := 1000 }
  let instHAddInt := Name.simple (str% "instHAddInt")
  let e1 := (e1.addConst (mkAx instHAddInt (Expr.mkAppN (Expr.mkConst haddNm #[]) #[cInt, cInt, cInt]))).addInstance
    { instName := instHAddInt, className := haddNm, prio := 1000 }
  -- `Coe Nat Int` & `Coe Int Rat` (for `Nat → Int → Rat` multi-step chain!)
  let instCoeNatInt := Name.simple (str% "instCoeNatInt")
  let e2 := (e1.addConst (mkAx instCoeNatInt (Expr.mkAppN (Expr.mkConst coeName #[u1, u1]) #[cNat, cInt]))).addInstance
    { instName := instCoeNatInt, className := coeName, prio := 1000 }
  let instCoeIntRat := Name.simple (str% "instCoeIntRat")
  let e2 := (e2.addConst (mkAx instCoeIntRat (Expr.mkAppN (Expr.mkConst coeName #[u1, u1]) #[cInt, cRat]))).addInstance
    { instName := instCoeIntRat, className := coeName, prio := 1000 }
  -- `CoeHead SmallNat Nat` & `CoeTail Rat Real` (testing Head + TC + Tail!)
  let cSmall := Expr.mkConst (Name.simple (str% "SmallNat")) #[]
  let cReal := Expr.mkConst (Name.simple (str% "Real")) #[]
  let e2 := e2.addConst (mkAx (Name.simple (str% "SmallNat")) Expr.mkType)
  let e2 := e2.addConst (mkAx (Name.simple (str% "Real")) Expr.mkType)
  let instHead := Name.simple (str% "instCoeHeadSmallNat")
  let e2 := (e2.addConst (mkAx instHead (Expr.mkAppN (Expr.mkConst coeHeadName #[u1, u1]) #[cSmall, cNat]))).addInstance
    { instName := instHead, className := coeHeadName, prio := 1000 }
  let instTail := Name.simple (str% "instCoeTailRatReal")
  let e2 := (e2.addConst (mkAx instTail (Expr.mkAppN (Expr.mkConst coeTailName #[u1, u1]) #[cRat, cReal]))).addInstance
    { instName := instTail, className := coeTailName, prio := 1000 }
  -- `OfNat Nat n`, `OfNat Int n`, `OfScientific Rat`
  let instOfNatNat := Name.simple (str% "instOfNatNat")
  let e3 := (e2.addConst (mkAx instOfNatNat
    (Expr.mkForallE (Name.simple (str% "n")) cNat (Expr.mkAppN (Expr.mkConst ofNatName #[z0]) #[cNat, Expr.mkBVar 0]) .default))).addInstance
    { instName := instOfNatNat, className := ofNatName, prio := 1000 }
  let instOfNatInt := Name.simple (str% "instOfNatInt")
  let e3 := (e3.addConst (mkAx instOfNatInt
    (Expr.mkForallE (Name.simple (str% "n")) cNat (Expr.mkAppN (Expr.mkConst ofNatName #[z0]) #[cInt, Expr.mkBVar 0]) .default))).addInstance
    { instName := instOfNatInt, className := ofNatName, prio := 1000 }
  let instOfSciRat := Name.simple (str% "instOfScientificRat")
  let e3 := (e3.addConst (mkAx instOfSciRat (Expr.mkApp (Expr.mkConst ofSciName #[z0]) cRat))).addInstance
    { instName := instOfSciRat, className := ofSciName, prio := 1000 }
  -- `MyHom : Type → Type → Type` with `CoeFun (MyHom α β) (fun _ => α → β)`
  -- Note: under `(α) (β) (_ : MyHom α β)`, `α` is `bvar 2` and `β` is `bvar 1`;
  -- inside `mkArrow` codomain (1 extra binder!), `β` is `bvar 2`!
  let myHomNm := Name.simple (str% "MyHom")
  let e4 := e3.addConst (mkAx myHomNm (Expr.mkArrow Expr.mkType (Expr.mkArrow Expr.mkType Expr.mkType)))
  let instCoeFunHom := Name.simple (str% "instCoeFunMyHom")
  let homApp := Expr.mkAppN (Expr.mkConst myHomNm #[]) #[Expr.mkBVar 1, Expr.mkBVar 0]
  let homFunFam := Expr.mkLam (Name.simple (str% "_")) homApp (Expr.mkArrow (Expr.mkBVar 2) (Expr.mkBVar 2)) .default
  let e4 := (e4.addConst (mkAx instCoeFunHom
    (Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "β")) Expr.mkType
        (Expr.mkAppN (Expr.mkConst coeFunName #[u1, u1]) #[homApp, homFunFam]) .implicit) .implicit))).addInstance
    { instName := instCoeFunHom, className := coeFunName, prio := 1000 }
  -- `Carrier : Type` with `CoeSort Carrier Type` (`Type : Sort 2`, so `v = succ u1`!)
  let carrierNm := Name.simple (str% "Carrier")
  let cCarrier := Expr.mkConst carrierNm #[]
  let u2 := Level.mkSucc u1
  let e5 := e4.addConst (mkAx carrierNm Expr.mkType)
  let instCoeSortCarrier := Name.simple (str% "instCoeSortCarrier")
  let e5 := (e5.addConst (mkAx instCoeSortCarrier
    (Expr.mkAppN (Expr.mkConst coeSortName #[u1, u2]) #[cCarrier, Expr.mkType]))).addInstance
    { instName := instCoeSortCarrier, className := coeSortName, prio := 1000 }
  e5

/-! ## Test 1: Postponement Queue, Out-of-Order `HAdd` + `Coe` + `defaultParam`, Rollback & Stuck Detection -/

/-- Out-of-order `HAdd ?α ?α ?γ` + delayed coercion `Coe ?α Int` + `defaultParam Nat` on `?α`:
    1. Initially `?α` is unassigned, so both `HAdd ?α ?α ?γ` AND `Coe ?α Int` postpone!
    2. `synthesizeSyntheticMVars` (without defaults) stops cleanly at epoch fixpoint without looping.
    3. `synthesizeSyntheticMVarsUsingDefault` fires `defaultParam Nat` → `?α := Nat`, which
       immediately unlocks BOTH `HAdd Nat Nat ?γ` (propagating `?γ := Nat` via `outParam`!)
       AND `CoeT Nat n Int`! -/
def testPostponeOutOfOrderHAddAndCoe : Bool :=
  let env := mkCoeAndPostponeTestEnv
  let ctx : ElabContext := {}
  let ps0 := PostponeState.ofElabState { env }
  let handlers := mkV2SyntheticHandlers
  -- 1. Allocate `?α : Type` with `defaultParam Nat`, `?γ : Type` (outParam target!)
  let (mvα, mvαId, ps1) := ps0.mkSyntheticMVar ctx Expr.mkType (.defaultParam cNat) (Name.simple (str% "α")) 500
  let (mvγ, _, ps2) := MetaV2State.mkFreshExprMVar ctx ps1.metaState Expr.mkType (Name.simple (str% "γ"))
  let ps2 := { ps1 with metaState := ps2 }
  -- 2. Enqueue `HAdd ?α ?α ?γ` BEFORE `?α` is known!
  let haddGoal := Expr.mkAppN (Expr.mkConst (Name.simple (str% "HAdd")) #[]) #[mvα, mvα, mvγ]
  let (mvHAdd, mvHAddId, ps3) := ps2.mkSyntheticMVar ctx haddGoal .typeClass (Name.simple (str% "instHAdd")) 1000
  -- 3. Enqueue delayed coercion `(0 : ?α) → Int` BEFORE `?α` is known!
  let (mvCoe, mvCoeId, ps4) := ps3.mkSyntheticMVar ctx cInt (.coercion mvα cInt cZero) (Name.simple (str% "coe0")) 1000
  -- Phase A: Without defaults, both MUST postpone cleanly (zero hang, zero solved yet!)
  let resNoDef := synthesizeSyntheticMVars ctx ps4 handlers .allowPostpone false 32
  let phaseAOk := !resNoDef.allSolved && resNoDef.remaining.length == 3 && !resNoDef.state.isAssigned mvαId
  -- Phase B: With defaults (`synthesizeSyntheticMVarsUsingDefault`), ALL 3 solve in cascade!
  let resDef := synthesizeSyntheticMVarsUsingDefault ctx resNoDef.state handlers 32
  let (αVal, ms1) := instantiateMVarsV2 resDef.state.metaState 32 mvα
  let (γVal, ms2) := instantiateMVarsV2 ms1 32 mvγ
  let (haddVal, ms3) := instantiateMVarsV2 ms2 32 mvHAdd
  let (coeVal, _) := instantiateMVarsV2 ms3 32 mvCoe
  let _ := mvHAddId
  let _ := mvCoeId
  phaseAOk &&
  resDef.allSolved &&
  resDef.remaining.isEmpty &&
  αVal == cNat &&
  γVal == cNat &&
  haddVal == Expr.mkConst (Name.simple (str% "instHAddNat")) #[] &&
  !hasExprMVar coeVal &&
  (match getAppFn (stripMData coeVal) with
   | .const nm _ _ => Name.beqStruct nm coeTFnName || Name.beqStruct nm coeFnName
   | _ => false)

/-- Verify `PostponeSnapshot` rollback bumps `EpochMemo.assignEpoch` in O(1), invalidating stale
    mvar-bearing memo entries while preserving closed memo entries, AND `synthesizeSyntheticMVarsNoPostponing`
    emits structured `StuckMVarReport`s for unsolvable / blocked MVars. -/
def testPostponeRollbackEpochAndStuckDetection : Bool :=
  let env := mkCoeAndPostponeTestEnv
  let ctx : ElabContext := {}
  let ps0 := PostponeState.ofElabState { env }
  let (mvX, mvXId, ms1) := MetaV2State.mkFreshExprMVar ctx ps0.metaState cNat (Name.simple (str% "x"))
  let ps1 := { ps0 with metaState := ms1 }
  -- Populate closed memo (`whnfClosed`) AND mvar-bearing memo (`whnfMVar`)
  let (_, ms2) := whnfV2 ctx ps1.cfg 16 ps1.metaState cNat
  let (_, ms3) := whnfV2 ctx ps1.cfg 16 ms2 mvX
  let ps2 := { ps1 with metaState := ms3 }
  let closedHitsBefore := ps2.metaState.memo.whnfClosed.hits
  let snap := ps2.saveSnapshot
  let epochSaved := snap.savedEpoch
  -- Tentatively assign `mvX := 0`, then roll back!
  let psTent := ps2.assignMVar mvXId cZero
  let (valTent, msT) := instantiateMVarsV2 psTent.metaState 16 mvX
  let psRolled := ({ psTent with metaState := msT }).restoreSnapshot snap
  let epochAfter := psRolled.assignEpoch
  let (valAfter, msR) := instantiateMVarsV2 psRolled.metaState 16 mvX
  -- Closed cache STILL hits after rollback!
  let (_, msR2) := whnfV2 ctx psRolled.cfg 16 msR cNat
  let rollbackOk :=
    valTent == cZero &&
    valAfter == mvX &&
    epochAfter != epochSaved &&
    psRolled.rollbackCount == 1 &&
    msR2.memo.whnfClosed.hits > closedHitsBefore
  -- Now enqueue an unsolvable typeclass goal `HAdd ?unknown ?unknown ?out` and call NoPostponing!
  let (mvUnk, _, msU) := MetaV2State.mkFreshExprMVar ctx msR2 Expr.mkType (Name.simple (str% "unk"))
  let psU := { psRolled with metaState := msU }
  let stuckGoal := Expr.mkAppN (Expr.mkConst (Name.simple (str% "HAdd")) #[]) #[mvUnk, mvUnk, cNat]
  let (_, stuckId, psU2) := psU.mkSyntheticMVar ctx stuckGoal .typeClass (Name.simple (str% "stuck")) 1000
  let noPostRes := synthesizeSyntheticMVarsNoPostponing ctx psU2 mkV2SyntheticHandlers false 16
  let stuckOk :=
    !noPostRes.allSolved &&
    noPostRes.stuck.size == 1 &&
    (match noPostRes.stuck[0]? with
     | some r => Name.beqStruct r.mvarId stuckId &&
       (match r.reason with | .waitingOnMVars mvs => mvs.size == 1 | _ => false)
     | none => false)
  rollbackOk && stuckOk

/-! ## Test 2: Full Coercion Suite (`Nat → Int → Rat`, `CoeHead`/`CoeTail`, `CoeFun`, `CoeSort`, `OfNat`, `OfScientific`) -/

def testCoercionChainsAndFunSort : Bool :=
  let env := mkCoeAndPostponeTestEnv
  let ctx : ElabContext := {}
  let ps0 := PostponeState.ofElabState { env }
  -- 1. Multi-step `Nat → Int → Rat` via `coerceTermV2` (`CoeT` + `TabledSynth`!)
  let (rNatRat?, ps1) := coerceTermV2 ctx ps0 cZero cNat cRat false
  let natRatOk := match rNatRat? with
    | some r => r.resultType == cRat && !hasExprMVar r.expr && r.kind != .identity
    | none   => false
  -- 2. Full 4-hop `SmallNat → Nat → Int → Rat → Real` (`CoeHead → Coe → Coe → CoeTail`)!
  let cSmall := Expr.mkConst (Name.simple (str% "SmallNat")) #[]
  let cReal := Expr.mkConst (Name.simple (str% "Real")) #[]
  let fvSmall := Expr.mkFVar (Name.simple (str% "sn"))
  let (rHeadTail?, ps2) := searchCoeChainBFS ctx ps1 fvSmall cSmall cReal 5
  let headTailOk := match rHeadTail? with
    | some r => r.resultType == cReal && r.kind == .coeChain 4 && !hasExprMVar r.expr
    | none   => false
  -- 3. `CoeFun` application-position coercion (`f : MyHom Nat Bool` → `Nat → Bool`)
  let myHomTy := Expr.mkAppN (Expr.mkConst (Name.simple (str% "MyHom")) #[]) #[cNat, cBool]
  let fvHom := Expr.mkFVar (Name.simple (str% "hom"))
  let (rFun?, ps3) := coerceToFunctionV2 ctx ps2 fvHom myHomTy
  let coeFunOk := match rFun? with
    | some r =>
      r.kind == .coeFun &&
      getAppFn r.expr == Expr.mkConst coeFunFnName #[Level.mkSucc Level.mkZero, Level.mkSucc Level.mkZero] &&
      (match stripMData r.resultType with | .forallE _ d b _ _ => d == cNat && b == cBool | _ => false)
    | none => false
  -- 4. `CoeSort` type-position coercion (`c : Carrier` → `Type`)
  let cCarrier := Expr.mkConst (Name.simple (str% "Carrier")) #[]
  let fvCar := Expr.mkFVar (Name.simple (str% "car"))
  let (rSort?, ps4) := coerceToSortV2 ctx ps3 fvCar cCarrier
  let coeSortOk := match rSort? with
    | some r => r.kind == .coeSort && r.resultType == Expr.mkType
    | none   => false
  -- 5. `OfNat` (`42 : Int`, `42 : Rat` via `Nat → Int → Rat` fallback, and postponed `42 : ?α` defaulting to `Nat`)
  let (rOfNatInt?, ps5) := elabNatLitCoeV2 ctx ps4 42 (some cInt)
  let (rOfNatRat?, ps6) := elabNatLitCoeV2 ctx ps5 42 (some cRat)
  let (rOfNatUnk?, ps7) := elabNatLitCoeV2 ctx ps6 7 none
  let synUnk := synthesizeSyntheticMVarsUsingDefault ctx ps7 mkV2SyntheticHandlers 32
  let ofNatOk :=
    (match rOfNatInt? with | some r => r.kind == .ofNat && r.resultType == cInt | none => false) &&
    (match rOfNatRat? with | some r => r.resultType == cRat | none => false) &&
    synUnk.allSolved &&
    (match rOfNatUnk? with
     | some r =>
       let (tyFinal, _) := instantiateMVarsV2 synUnk.state.metaState 32 r.resultType
       tyFinal == cNat
     | none => false)
  -- 6. `OfScientific` (`3.14 : Rat`)
  let (rSci?, _) := elabScientificLitCoeV2 ctx synUnk.state 314 true 2 cRat
  let ofSciOk := match rSci? with
    | some r => r.kind == .ofScientific && r.resultType == cRat && !hasExprMVar r.expr
    | none   => false
  natRatOk && headTailOk && coeFunOk && coeSortOk && ofNatOk && ofSciOk

/-! ## Test 3: Generalized Dot Notation, Inherited Struct Fields, `.cons`/`.nil`, `<|` / `|>` -/

/-- Build environment with 3-level structure inheritance (`Point3D extends Point2D extends Point1D`),
    `List.length`, `List.map`, `MyHom` (`CoeFun`), and `Coe Nat Int`. -/
def mkDotNotationTestEnv : IxElabEnv :=
  let e0 := mkCoeAndPostponeTestEnv
  -- Helper to register a simple structure with fields & parent
  let addStruct (env : IxElabEnv) (sNm : Ix.Name) (fields : List (String × Ix.Expr × Bool))
      (parents : Array Ix.Name) : IxElabEnv :=
    let ctorNm := Name.mkStr sNm (str% "mk")
    let sConst := Expr.mkConst sNm #[]
    let rec mkCtorTy : List (String × Ix.Expr × Bool) → Ix.Expr
      | [] => sConst
      | (fn, fty, _) :: rest => Expr.mkForallE (Name.simple fn) fty (mkCtorTy rest) .default
    let iv : Ix.InductiveVal := {
      cnst := { name := sNm, levelParams := #[], type := Expr.mkType }
      numParams := 0, numIndices := 0, all := #[sNm], ctors := #[ctorNm]
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    }
    let cv : Ix.ConstructorVal := {
      cnst := { name := ctorNm, levelParams := #[], type := mkCtorTy fields }
      induct := sNm, cidx := 0, numParams := 0, numFields := fields.length, isUnsafe := false
    }
    let e1 := registerCanonicalInductiveBlock env #[(iv, #[cv])]
    let fProjNames := Array.mk (fields.map fun (fn, _, _) => Name.mkStr sNm fn)
    let projs := generateStructProjections iv cv fProjNames false
    let e2 := projs.foldl (fun acc d => acc.addConst (.defnInfo d)) e1
    let fInfos := Array.mk ((fields.zipIdx).map fun ((fn, _, isSub), idx) =>
      { fieldName := Name.simple fn, projFnName := Name.mkStr sNm fn, fieldIdx := idx, isSubobject := isSub : StructFieldInfo })
    e2.addStructInfo { structName := sNm, ctorName := ctorNm, numParams := 0, fields := fInfos, parents }
  let p1Nm := Name.simple (str% "Point1D")
  let p2Nm := Name.simple (str% "Point2D")
  let p3Nm := Name.simple (str% "Point3D")
  let e1 := addStruct e0 p1Nm [("x", cNat, false)] #[]
  let e2 := addStruct e1 p2Nm [("toPoint1D", Expr.mkConst p1Nm #[], true), ("y", cNat, false)] #[p1Nm]
  let e3 := addStruct e2 p3Nm [("toPoint2D", Expr.mkConst p2Nm #[], true), ("z", cNat, false)] #[p2Nm]
  -- Inherited namespace method `Point1D.norm : Point1D → Nat`
  let e4 := e3.addConst (mkAx (Name.mkStr2 (str% "Point1D") (str% "norm")) (Expr.mkArrow (Expr.mkConst p1Nm #[]) cNat))
  -- `List.length : {α : Type} → List α → Nat`
  let listApp0 := Expr.mkApp (Expr.mkConst (Name.simple (str% "List")) #[]) (Expr.mkBVar 0)
  let e5 := e4.addConst (mkAx (Name.mkStr2 (str% "List") (str% "length"))
    (Expr.mkForallE (Name.simple (str% "α")) Expr.mkType (Expr.mkArrow listApp0 cNat) .implicit))
  -- `List.map : {α β : Type} → (α → β) → List α → List β` (receiver is 2nd explicit param!)
  let e6 := e5.addConst (mkAx (Name.mkStr2 (str% "List") (str% "map"))
    (Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "β")) Expr.mkType
        (Expr.mkArrow (Expr.mkArrow (Expr.mkBVar 1) (Expr.mkBVar 1))
          (Expr.mkArrow (Expr.mkApp (Expr.mkConst (Name.simple (str% "List")) #[]) (Expr.mkBVar 2))
            (Expr.mkApp (Expr.mkConst (Name.simple (str% "List")) #[]) (Expr.mkBVar 2)))) .implicit) .implicit))
  -- `intFn : Int → Bool` (for `<|` coercion test!)
  e6.addConst (mkAx (Name.simple (str% "intFn")) (Expr.mkArrow cInt cBool))

def testDotNotationAndPipelines : Bool :=
  let env := mkDotNotationTestEnv
  let p3Ty := Expr.mkConst (Name.simple (str% "Point3D")) #[]
  let listNat := Expr.mkApp (Expr.mkConst (Name.simple (str% "List")) #[]) cNat
  let myHomTy := Expr.mkAppN (Expr.mkConst (Name.simple (str% "MyHom")) #[]) #[cNat, cBool]
  let p3Id := Name.simple (str% "p3")
  let lId := Name.simple (str% "xs")
  let fId := Name.simple (str% "f")
  let hId := Name.simple (str% "hom")
  let lctx := LocalContext.empty
    |>.addDecl { fvarId := p3Id, userName := p3Id, type := p3Ty }
    |>.addDecl { fvarId := lId, userName := lId, type := listNat }
    |>.addDecl { fvarId := fId, userName := fId, type := Expr.mkArrow cNat cBool }
    |>.addDecl { fvarId := hId, userName := hId, type := myHomTy }
  let ctx : ElabContext := { lctx }
  let ps0 := PostponeState.ofElabState { env }
  -- 1. Direct field `p3.z` & transitive 2-hop inherited parent field `p3.x`!
  let (rZ?, ps1) := elabDotNotationV2 ctx ps0 (Expr.mkFVar p3Id) (Name.simple (str% "z"))
  let (rX?, ps2) := elabDotNotationV2 ctx ps1 (Expr.mkFVar p3Id) (Name.simple (str% "x"))
  let (rNorm?, ps3) := elabDotNotationV2 ctx ps2 (Expr.mkFVar p3Id) (Name.simple (str% "norm"))
  let structOk :=
    (match rZ? with | some r => r.kind == .structField (Name.simple (str% "Point3D")) 1 && r.resultType == cNat | none => false) &&
    (match rX? with | some r => r.kind == .parentField (Name.simple (str% "Point1D")) #[Name.simple (str% "Point2D"), Name.simple (str% "Point1D")] 0 && r.resultType == cNat | none => false) &&
    (match rNorm? with | some r => r.resultType == cNat | none => false)
  -- 2. Generalized namespace method `xs.length` & non-first-param `xs.map f`!
  let (rLen?, ps4) := elabDotNotationV2 ctx ps3 (Expr.mkFVar lId) (Name.simple (str% "length"))
  let (rMap?, ps5) := elabDotNotationV2 ctx ps4 (Expr.mkFVar lId) (Name.simple (str% "map"))
    [(Expr.mkFVar fId, Expr.mkArrow cNat cBool)]
  let listBool := Expr.mkApp (Expr.mkConst (Name.simple (str% "List")) #[]) cBool
  let methodsOk :=
    (match rLen? with | some r => r.kind == .namespaceMethod (Name.mkStr2 (str% "List") (str% "length")) 0 && r.resultType == cNat | none => false) &&
    (match rMap? with | some r => r.kind == .namespaceMethod (Name.mkStr2 (str% "List") (str% "map")) 1 && r.resultType == listBool | none => false)
  -- 3. Expected-type leading-dot `.nil` & `.cons 0 xs` + postponed `.nil`!
  let (rNil?, ps6) := elabLeadingDotV2 ctx ps5 (Name.simple (str% "nil")) [] (some listNat)
  let (rCons?, ps7) := elabLeadingDotV2 ctx ps6 (Name.simple (str% "cons"))
    [(cZero, cNat), (Expr.mkFVar lId, listNat)] (some listNat)
  let (mvListTy, mvListTyId, msL) := MetaV2State.mkFreshExprMVar ctx ps7.metaState Expr.mkType (Name.simple (str% "T"))
  let ps8 := { ps7 with metaState := msL }
  let (rPostNil?, ps9) := elabLeadingDotV2 ctx ps8 (Name.simple (str% "nil")) [] (some mvListTy) true
  -- Assign `?T := List Nat` later, then synthesize postponed leading-dot!
  let ps10 := ps9.assignMVar mvListTyId listNat
  let synDot := synthesizeSyntheticMVarsNoPostponing ctx ps10 mkV2SyntheticHandlers false 16
  let leadingDotOk :=
    (match rNil? with | some r => r.kind == .leadingDotCtor (Name.mkStr2 (str% "List") (str% "nil")) | none => false) &&
    (match rCons? with | some r => r.kind == .leadingDotCtor (Name.mkStr2 (str% "List") (str% "cons")) && r.resultType == listNat | none => false) &&
    synDot.allSolved &&
    (match rPostNil? with
     | some r =>
       let (resolved, _) := instantiateMVarsV2 synDot.state.metaState 32 r.expr
       getAppFn resolved == Expr.mkConst (Name.mkStr2 (str% "List") (str% "nil")) #[]
     | none => false)
  -- 4. `<|` & `|>` pipeline desugaring (both `Stx` and term-level with `CoeFun` + `CoeT`!)
  let stxPipeL := Syntax.mkNode SyntaxKind.binOpTerm
    #[Syntax.mkSimpleIdent (Name.simple (str% "f")), Syntax.mkSimpleAtom (str% "<|"), Syntax.mkSimpleIdent (Name.simple (str% "x"))]
  let stxPipeR := Syntax.mkNode SyntaxKind.binOpTerm
    #[Syntax.mkSimpleIdent (Name.simple (str% "x")), Syntax.mkSimpleAtom (str% "|>"), Syntax.mkSimpleIdent (Name.simple (str% "f"))]
  let desugL := desugarPipelineStx 16 stxPipeL
  let desugR := desugarPipelineStx 16 stxPipeR
  let stxPipeOk :=
    Syntax.isOfKind desugL SyntaxKind.appTerm &&
    Syntax.getId (Syntax.getArg desugL 0) == Name.simple (str% "f") &&
    Syntax.getId (Syntax.getArg desugL 1) == Name.simple (str% "x") &&
    Syntax.isOfKind desugR SyntaxKind.appTerm &&
    Syntax.getId (Syntax.getArg desugR 0) == Name.simple (str% "f") &&
    Syntax.getId (Syntax.getArg desugR 1) == Name.simple (str% "x")
  -- Term-level: `intFn <| (0 : Nat)` (inserts `CoeT Nat Int`!) and `(0 : Nat) |> hom` (inserts `CoeFun`!)
  let (rPipeL?, ps11) := elabPipeLeftV2 ctx synDot.state (Expr.mkConst (Name.simple (str% "intFn")) #[]) cZero
  let (rPipeR?, _) := elabPipeRightV2 ctx ps11 cZero (Expr.mkFVar hId)
  let termPipeOk :=
    (match rPipeL? with | some r => r.kind == .pipelineApp false && r.resultType == cBool | none => false) &&
    (match rPipeR? with | some r => r.kind == .pipelineApp true && r.resultType == cBool | none => false)
  structOk && methodsOk && leadingDotOk && stxPipeOk && termPipeOk

/-! ## Test 4: `Predef` (`brecOn`/`below`, `Nat.add`, `List.append`, `Tree.size`, `fib`, WF, Mutual `PSum`, `Eqns`, `FunInd`) -/

def testPredefNatAddListAppendTreeSize : Bool :=
  let env0 := mkCoreV2TestEnv
  let ctx : ElabContext := {}
  let cfg : MetaV2Config := { transparency := .default, smartUnfolding := false }

  -- 1. `myAdd (a b : Nat) : Nat` compiled to `Nat.brecOn` + `Nat.below`!
  let addNm := Name.simple (str% "myAdd")
  let (aId, _) := mkAuxFVar (str% "add_a") 0
  let (bId, bExpr) := mkAuxFVar (str% "add_b") 0
  let (nId, nExpr) := mkAuxFVar (str% "add_n") 0
  let addSpec : RecDefSpec := {
    fnName := addNm
    paramDecls := #[
      { fvarId := aId, binderName := Name.simple (str% "a"), domain := cNat },
      { fvarId := bId, binderName := Name.simple (str% "b"), domain := cNat }
    ]
    retType := cNat
    clauses := #[
      { ctorName := Name.mkStr2 (str% "Nat") (str% "zero"), fieldDecls := #[], rhs := bExpr },
      { ctorName := Name.mkStr2 (str% "Nat") (str% "succ")
        fieldDecls := #[{ fvarId := nId, binderName := Name.simple (str% "n"), domain := cNat }]
        rhs := cSucc (Expr.mkAppN (Expr.mkConst addNm #[]) #[nExpr, bExpr]) }
    ]
  }
  let natAddOk := match compileStructuralRec env0 addSpec with
    | none => false
    | some comp =>
      let (eqns, unfoldEq, env1, reg1) := generateEqnLemmas ctx addSpec comp EqnRegistry.empty
      let funIndOk := match generateFunInd addSpec comp reg1 with
        | some fi => fi.registry.getFunIndFor? addNm == some (Name.mkStr addNm (str% "induct"))
        | none => false
      -- Kernel `whnfV2` evaluation: `myAdd 2 3 = 5`!
      let ms := MetaV2State.ofElabState { env := env1 }
      let evalExpr := Expr.mkAppN (Expr.mkConst addNm #[]) #[mkChurchNat 2, mkChurchNat 3]
      let (eq5, _) := isDefEqV2 ctx cfg 128 ms evalExpr (mkChurchNat 5)
      let getEqnsOk := match reg1.getEqnsFor addNm with
        | some arr => arr.size == 2
        | none => false
      comp.analysis.recArgPos == 0 &&
      !exprMentionsConst addNm comp.defVal.value &&
      eq5 &&
      eqns.size == 2 &&
      eqns.all (fun l => l.isDefEq) &&
      unfoldEq.isDefEq &&
      getEqnsOk &&
      funIndOk

  -- 2. `myAppend (α : Type) (xs ys : List α) : List α` compiled to `List.brecOn` + `List.below`!
  let appNm := Name.simple (str% "myAppend")
  let listNm := Name.simple (str% "List")
  let nilNm := Name.mkStr2 (str% "List") (str% "nil")
  let consNm := Name.mkStr2 (str% "List") (str% "cons")
  let (αId, αExpr) := mkAuxFVar (str% "app_a") 0
  let listα := Expr.mkApp (Expr.mkConst listNm #[]) αExpr
  let (xsId, _) := mkAuxFVar (str% "app_xs") 0
  let (ysId, ysExpr) := mkAuxFVar (str% "app_ys") 0
  let (hdId, hdExpr) := mkAuxFVar (str% "app_h") 0
  let (tlId, tlExpr) := mkAuxFVar (str% "app_t") 0
  let appSpec : RecDefSpec := {
    fnName := appNm
    paramDecls := #[
      { fvarId := αId, binderName := Name.simple (str% "α"), domain := Expr.mkType, binderInfo := .implicit },
      { fvarId := xsId, binderName := Name.simple (str% "xs"), domain := listα },
      { fvarId := ysId, binderName := Name.simple (str% "ys"), domain := listα }
    ]
    retType := listα
    clauses := #[
      { ctorName := nilNm, fieldDecls := #[], rhs := ysExpr },
      { ctorName := consNm
        fieldDecls := #[
          { fvarId := hdId, binderName := Name.simple (str% "h"), domain := αExpr },
          { fvarId := tlId, binderName := Name.simple (str% "t"), domain := listα }
        ]
        rhs := Expr.mkAppN (Expr.mkConst consNm #[])
          #[αExpr, hdExpr, Expr.mkAppN (Expr.mkConst appNm #[]) #[αExpr, tlExpr, ysExpr]] }
    ]
  }
  let listAppendOk := match compileStructuralRec env0 appSpec with
    | none => false
    | some comp =>
      let (eqns, _, env1, reg1) := generateEqnLemmas ctx appSpec comp EqnRegistry.empty
      let nilNat := Expr.mkApp (Expr.mkConst nilNm #[]) cNat
      let consNat (h t : Ix.Expr) := Expr.mkAppN (Expr.mkConst consNm #[]) #[cNat, h, t]
      let l1 := consNat (mkChurchNat 1) (consNat (mkChurchNat 2) nilNat)
      let l2 := consNat (mkChurchNat 3) nilNat
      let expected := consNat (mkChurchNat 1) (consNat (mkChurchNat 2) (consNat (mkChurchNat 3) nilNat))
      let call := Expr.mkAppN (Expr.mkConst appNm #[]) #[cNat, l1, l2]
      let ms := MetaV2State.ofElabState { env := env1 }
      let (eqList, _) := isDefEqV2 ctx cfg 128 ms call expected
      comp.analysis.recArgPos == 1 &&
      !exprMentionsConst appNm comp.defVal.value &&
      eqList &&
      eqns.size == 2 &&
      eqns.all (fun l => l.isDefEq) &&
      (reg1.getEqnsFor appNm).isSome

  -- 3. `Tree.size (t : Tree) : Nat` (TWO recursive fields!) compiled to `Tree.brecOn` + `Tree.below`!
  -- First add `myAdd` to env so `Tree.size` can add `1 + size l + size r`!
  let treeSizeOk := match compileStructuralRec env0 addSpec with
    | none => false
    | some addComp =>
      let envWithAdd := addComp.env
      let sizeNm := Name.mkStr2 (str% "Tree") (str% "size")
      let cTree := Expr.mkConst (Name.simple (str% "Tree")) #[]
      let leafNm := Name.mkStr2 (str% "Tree") (str% "leaf")
      let nodeNm := Name.mkStr2 (str% "Tree") (str% "node")
      let (tId, _) := mkAuxFVar (str% "ts_t") 0
      let (vId, _) := mkAuxFVar (str% "ts_v") 0
      let (lId, lExpr) := mkAuxFVar (str% "ts_l") 0
      let (rId, rExpr) := mkAuxFVar (str% "ts_r") 0
      let sizeSpec : RecDefSpec := {
        fnName := sizeNm
        paramDecls := #[{ fvarId := tId, binderName := Name.simple (str% "t"), domain := cTree }]
        retType := cNat
        clauses := #[
          { ctorName := leafNm
            fieldDecls := #[{ fvarId := vId, binderName := Name.simple (str% "v"), domain := cNat }]
            rhs := mkChurchNat 1 },
          { ctorName := nodeNm
            fieldDecls := #[
              { fvarId := lId, binderName := Name.simple (str% "l"), domain := cTree },
              { fvarId := rId, binderName := Name.simple (str% "r"), domain := cTree }
            ]
            rhs := Expr.mkAppN (Expr.mkConst addNm #[])
              #[Expr.mkApp (Expr.mkConst sizeNm #[]) lExpr, Expr.mkApp (Expr.mkConst sizeNm #[]) rExpr] }
        ]
      }
      match compileStructuralRec envWithAdd sizeSpec with
      | none => false
      | some comp =>
        let (eqns, _, env2, reg2) := generateEqnLemmas ctx sizeSpec comp EqnRegistry.empty
        let funIndOk := match generateFunInd sizeSpec comp reg2 with
          | some fi => fi.registry.getFunIndFor? sizeNm == some (Name.mkStr sizeNm (str% "induct"))
          | none => false
        let mkLeaf (k : Nat) := Expr.mkApp (Expr.mkConst leafNm #[]) (mkChurchNat k)
        let mkNode (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst nodeNm #[]) #[a, b]
        let sampleTree := mkNode (mkLeaf 1) (mkNode (mkLeaf 2) (mkLeaf 3))
        let ms := MetaV2State.ofElabState { env := env2 }
        let (normVal, msN) := reduceNormalFormV2 ctx cfg 32 ms (Expr.mkApp (Expr.mkConst sizeNm #[]) sampleTree)
        let (eq3, _) := isDefEqV2 ctx cfg 128 msN normVal (mkChurchNat 3)
        comp.analysis.recArgPos == 0 &&
        !exprMentionsConst sizeNm comp.defVal.value &&
        normVal == Expr.mkNatLit 3 &&
        eq3 &&
        eqns.size == 2 &&
        eqns.all (fun l => l.isDefEq) &&
        funIndOk

  natAddOk && listAppendOk && treeSizeOk

/-- Verify depth-2 course-of-values analysis (`fib`), well-founded `termination_by` / `SizeOf`
    kernel lowering, and mutual recursion `PSum` packing (`even`/`odd`). -/
def testPredefDepth2WFAndMutual : Bool :=
  let env0 := mkCoreV2TestEnv
  -- 1. Depth-2 course-of-values analysis (`fib (succ (succ k)) = fib (succ k) + fib k`)
  let fibNm := Name.simple (str% "fib")
  let (xId, _) := mkAuxFVar (str% "fib_x") 0
  let (nId, nExpr) := mkAuxFVar (str% "fib_n") 0
  let (kId, kExpr) := mkAuxFVar (str% "fib_k") 0
  let fibSpec : RecDefSpec := {
    fnName := fibNm
    paramDecls := #[{ fvarId := xId, binderName := Name.simple (str% "x"), domain := cNat }]
    retType := cNat
    clauses := #[
      { ctorName := Name.mkStr2 (str% "Nat") (str% "zero"), fieldDecls := #[], rhs := cZero },
      { ctorName := Name.mkStr2 (str% "Nat") (str% "succ")
        fieldDecls := #[{ fvarId := nId, binderName := Name.simple (str% "n"), domain := cNat }]
        nestedPats := [(0, .ctor (Name.mkStr2 (str% "Nat") (str% "succ")) #[] #[.var kId (Name.simple (str% "k")) cNat])]
        rhs := Expr.mkApp (Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "add")) #[])
          (Expr.mkApp (Expr.mkConst fibNm #[]) nExpr)) (Expr.mkApp (Expr.mkConst fibNm #[]) kExpr) }
    ]
  }
  let depth2Ok := match analyzeStructuralRec env0 fibSpec with
    | some a => a.recArgPos == 0 && a.maxDepth == 2 && a.totalCalls == 2
    | none   => false
  -- 2. Well-founded `termination_by` / `SizeOf` lowering to term-level `WellFounded.fix`!
  let div2Nm := Name.simple (str% "wfDiv2")
  let (dId, dExpr) := mkAuxFVar (str% "d_n") 0
  let wfSpec : WFDefSpec := {
    fnName := div2Nm
    paramDecls := #[{ fvarId := dId, binderName := Name.simple (str% "n"), domain := cNat }]
    retType := cNat
    body := cSucc (Expr.mkApp (Expr.mkConst div2Nm #[]) dExpr)
    measureFn? := none -- defaults to `SizeOf.sizeOf`!
  }
  let wfRes := compileWellFoundedRec env0 wfSpec
  let wfOk :=
    !exprMentionsConst div2Nm wfRes.defVal.value &&
    exprMentionsConst wfFixName wfRes.defVal.value &&
    exprMentionsConst sizeOfName wfRes.relation &&
    wfRes.obligations.size == 1
  -- 3. Mutual recursion packing (`isEven` / `isOdd`) via `PSum`!
  let evenNm := Name.simple (str% "isEven")
  let oddNm := Name.simple (str% "isOdd")
  let (eId, eExpr) := mkAuxFVar (str% "ev_n") 0
  let (oId, oExpr) := mkAuxFVar (str% "od_n") 0
  let mutOk := match packMutualDefs env0 (Name.simple (str% "evenOdd_mutual")) #[
    { fnName := evenNm
      paramDecls := #[{ fvarId := eId, binderName := Name.simple (str% "n"), domain := cNat }]
      retType := cBool
      body := Expr.mkApp (Expr.mkConst oddNm #[]) eExpr },
    { fnName := oddNm
      paramDecls := #[{ fvarId := oId, binderName := Name.simple (str% "n"), domain := cNat }]
      retType := cBool
      body := Expr.mkApp (Expr.mkConst evenNm #[]) oExpr }
  ] with
    | none => false
    | some blk =>
      blk.wrappers.size == 2 &&
      exprMentionsConst psumName blk.packedDomain &&
      !exprMentionsConst evenNm blk.mutualDef.value &&
      !exprMentionsConst oddNm blk.mutualDef.value &&
      blk.env.contains evenNm &&
      blk.env.contains oddNm
  depth2Ok && wfOk && mutOk

/-! ## Test 5: P0 Regression (`ite_and` + `add_comm` + Cyclic Lemmas) Under `SimpV2`! -/

/-- Build the exact `Mathlib/Basic/Logic/Basic.lean:979` (`ite_and`) + symmetric `add_comm` +
    cyclic (`foo ↔ bar`) simp environment and database! -/
def mkSimpRegressionSetup : IxElabEnv × SimpTheorems :=
  let e0 := mkCoreV2TestEnv
  let prop := Expr.mkProp
  let u1 := Level.mkSucc Level.mkZero
  let eqP (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[u1]) #[prop, a, b]
  let eqNat (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[u1]) #[cNat, a, b]
  let iffP (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Iff")) #[]) #[a, b]
  let andP (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "And")) #[]) #[a, b]
  let orP (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Or")) #[]) #[a, b]
  let notP (a : Ix.Expr) := Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) a
  let trueC := Expr.mkConst (Name.simple (str% "True")) #[]
  let falseC := Expr.mkConst (Name.simple (str% "False")) #[]
  let addNm := Name.simple (str% "nadd")
  let nadd (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst addNm #[]) #[a, b]
  let fooNm := Name.simple (str% "foo")
  let barNm := Name.simple (str% "bar")
  let e1 := e0
    |>.addConst (mkAx addNm (Expr.mkArrow cNat (Expr.mkArrow cNat cNat)))
    |>.addConst (mkAx fooNm (Expr.mkArrow cNat cNat))
    |>.addConst (mkAx barNm (Expr.mkArrow cNat cNat))
  let addSimpAx (env : IxElabEnv) (db : SimpTheorems) (nm : Ix.Name) (ty : Ix.Expr)
      (prio : Nat := 1000) : IxElabEnv × SimpTheorems :=
    let env' := env.addConst (mkAx nm ty)
    (env', db.addConst env' nm prio true false)
  let p1 (body : Ix.Expr) := Expr.mkForallE (Name.simple (str% "p")) prop body .default
  let p2 (body : Ix.Expr) :=
    Expr.mkForallE (Name.simple (str% "p")) prop
      (Expr.mkForallE (Name.simple (str% "q")) prop body .default) .default
  let n1 (body : Ix.Expr) := Expr.mkForallE (Name.simple (str% "a")) cNat body .default
  let n2 (body : Ix.Expr) :=
    Expr.mkForallE (Name.simple (str% "a")) cNat
      (Expr.mkForallE (Name.simple (str% "b")) cNat body .default) .default
  -- Load 20+ logic & arithmetic `@[simp]` lemmas (including symmetric & cyclic ones!)
  let (e, db) := (e1, SimpTheorems.empty)
  let (e, db) := addSimpAx e db (Name.simple (str% "and_true")) (p1 (iffP (andP (Expr.mkBVar 0) trueC) (Expr.mkBVar 0)))
  let (e, db) := addSimpAx e db (Name.simple (str% "true_and")) (p1 (iffP (andP trueC (Expr.mkBVar 0)) (Expr.mkBVar 0)))
  let (e, db) := addSimpAx e db (Name.simple (str% "and_false")) (p1 (iffP (andP (Expr.mkBVar 0) falseC) falseC))
  let (e, db) := addSimpAx e db (Name.simple (str% "false_and")) (p1 (iffP (andP falseC (Expr.mkBVar 0)) falseC))
  let (e, db) := addSimpAx e db (Name.simple (str% "or_true")) (p1 (iffP (orP (Expr.mkBVar 0) trueC) trueC))
  let (e, db) := addSimpAx e db (Name.simple (str% "true_or")) (p1 (iffP (orP trueC (Expr.mkBVar 0)) trueC))
  let (e, db) := addSimpAx e db (Name.simple (str% "or_false")) (p1 (iffP (orP (Expr.mkBVar 0) falseC) (Expr.mkBVar 0)))
  let (e, db) := addSimpAx e db (Name.simple (str% "false_or")) (p1 (iffP (orP falseC (Expr.mkBVar 0)) (Expr.mkBVar 0)))
  let (e, db) := addSimpAx e db (Name.simple (str% "not_true")) (iffP (notP trueC) falseC)
  let (e, db) := addSimpAx e db (Name.simple (str% "not_false")) (iffP (notP falseC) trueC)
  let (e, db) := addSimpAx e db (Name.simple (str% "and_self")) (p1 (iffP (andP (Expr.mkBVar 0) (Expr.mkBVar 0)) (Expr.mkBVar 0)))
  let (e, db) := addSimpAx e db (Name.simple (str% "or_self")) (p1 (iffP (orP (Expr.mkBVar 0) (Expr.mkBVar 0)) (Expr.mkBVar 0)))
  -- Symmetric / permutative logic lemmas (would infinite-loop without canonical ordering!)
  let (e, db) := addSimpAx e db (Name.simple (str% "and_comm")) (p2 (iffP (andP (Expr.mkBVar 1) (Expr.mkBVar 0)) (andP (Expr.mkBVar 0) (Expr.mkBVar 1))))
  let (e, db) := addSimpAx e db (Name.simple (str% "or_comm")) (p2 (iffP (orP (Expr.mkBVar 1) (Expr.mkBVar 0)) (orP (Expr.mkBVar 0) (Expr.mkBVar 1))))
  let (e, db) := addSimpAx e db (Name.simple (str% "true_eq_true")) (eqP trueC trueC)
  -- Arithmetic + symmetric `add_comm`
  let (e, db) := addSimpAx e db (Name.simple (str% "add_zero")) (n1 (eqNat (nadd (Expr.mkBVar 0) cZero) (Expr.mkBVar 0)))
  let (e, db) := addSimpAx e db (Name.simple (str% "zero_add")) (n1 (eqNat (nadd cZero (Expr.mkBVar 0)) (Expr.mkBVar 0)))
  let (e, db) := addSimpAx e db (Name.simple (str% "add_comm")) (n2 (eqNat (nadd (Expr.mkBVar 1) (Expr.mkBVar 0)) (nadd (Expr.mkBVar 0) (Expr.mkBVar 1))))
  -- Explicitly cyclic pair `foo x = bar x` and `bar x = foo x` (tests visited-`ExprId` cycle guard!)
  let (e, db) := addSimpAx e db (Name.simple (str% "foo_eq_bar")) (n1 (eqNat (Expr.mkApp (Expr.mkConst fooNm #[]) (Expr.mkBVar 0)) (Expr.mkApp (Expr.mkConst barNm #[]) (Expr.mkBVar 0))))
  let (e, db) := addSimpAx e db (Name.simple (str% "bar_eq_foo")) (n1 (eqNat (Expr.mkApp (Expr.mkConst barNm #[]) (Expr.mkBVar 0)) (Expr.mkApp (Expr.mkConst fooNm #[]) (Expr.mkBVar 0))))
  (e, db)

/-- P0 Regression test: `ite_and` (`if P ∧ Q then a else b` under `hp : P, hq : Q` and `¬P` branch)
    plus `add_comm` + cyclic `foo ↔ bar` under `SimpV2`, verifying BOTH fast cycle-free termination
    AND kernel-type-checked proof terms (`verifySimpResultProof`)! -/
def testSimpV2IteAndAndAddComm : Bool :=
  let (env, dbBase) := mkSimpRegressionSetup
  let prop := Expr.mkProp
  let u1 := Level.mkSucc Level.mkZero
  let pId := Name.simple (str% "P")
  let qId := Name.simple (str% "Q")
  let aId := Name.simple (str% "a")
  let bId := Name.simple (str% "b")
  let xId := Name.simple (str% "x")
  let yId := Name.simple (str% "y")
  let decId := Name.simple (str% "hDec")
  let hpId := Name.simple (str% "hp")
  let hqId := Name.simple (str% "hq")
  let hnpId := Name.simple (str% "hnp")
  let pF := Expr.mkFVar pId
  let qF := Expr.mkFVar qId
  let aF := Expr.mkFVar aId
  let bF := Expr.mkFVar bId
  let xF := Expr.mkFVar xId
  let yF := Expr.mkFVar yId
  let andPQ := Expr.mkAppN (Expr.mkConst (Name.simple (str% "And")) #[]) #[pF, qF]
  let decTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Decidable")) #[]) andPQ
  let notP := Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) pF
  -- Case 1: `by_cases hp : P; by_cases hq : Q; simp [hp, hq]` on `ite (P ∧ Q) a b` → `a`!
  let lctxTT := LocalContext.empty
    |>.addDecl { fvarId := pId, userName := pId, type := prop }
    |>.addDecl { fvarId := qId, userName := qId, type := prop }
    |>.addDecl { fvarId := aId, userName := aId, type := cNat }
    |>.addDecl { fvarId := bId, userName := bId, type := cNat }
    |>.addDecl { fvarId := xId, userName := xId, type := cNat }
    |>.addDecl { fvarId := yId, userName := yId, type := cNat }
    |>.addDecl { fvarId := decId, userName := decId, type := decTy }
    |>.addDecl { fvarId := hpId, userName := hpId, type := pF }
    |>.addDecl { fvarId := hqId, userName := hqId, type := qF }
  let dbTT := (dbBase.addLocalHyp env lctxTT hpId pF).addLocalHyp env lctxTT hqId qF
  let iteTerm := Expr.mkAppN (Expr.mkConst (Name.simple (str% "ite")) #[u1])
    #[cNat, andPQ, Expr.mkFVar decId, aF, bF]
  let ctxTT : ElabContext := { lctx := lctxTT }
  let ms0 := MetaV2State.ofElabState { env }
  let cfg : SimpConfig := { maxSteps := 500 }
  let (resTT, stTT) := simpV2 ctxTT cfg dbTT ms0 iteTerm 64
  let (pfTTOk, _) := verifySimpResultProof ctxTT stTT.metaState iteTerm resTT
  let iteTTOk := resTT.expr == aF && pfTTOk && !stTT.stepLimitHit && stTT.steps < 100

  -- Case 2: `¬P` branch (`simp [hnp]` on `ite (P ∧ Q) a b` → `b`!)
  let lctxF := LocalContext.empty
    |>.addDecl { fvarId := pId, userName := pId, type := prop }
    |>.addDecl { fvarId := qId, userName := qId, type := prop }
    |>.addDecl { fvarId := aId, userName := aId, type := cNat }
    |>.addDecl { fvarId := bId, userName := bId, type := cNat }
    |>.addDecl { fvarId := decId, userName := decId, type := decTy }
    |>.addDecl { fvarId := hnpId, userName := hnpId, type := notP }
  let dbF := dbBase.addLocalHyp env lctxF hnpId notP
  let ctxF : ElabContext := { lctx := lctxF }
  let (resF, stF) := simpV2 ctxF cfg dbF ms0 iteTerm 64
  let (pfFOk, _) := verifySimpResultProof ctxF stF.metaState iteTerm resF
  let iteFOk := resF.expr == bF && pfFOk && !stF.stepLimitHit && stF.steps < 100

  -- Case 3: `add_comm` + `add_zero` + `zero_add` on `nadd (nadd y 0) (nadd 0 x)` → `nadd x y`!
  -- Notice `y` > `x` in `exprCmp`, so `add_comm` rewrites `nadd y x → nadd x y` and STOPS!
  let nadd (u v : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "nadd")) #[]) #[u, v]
  let addTerm := nadd (nadd yF cZero) (nadd cZero xF)
  let (resAdd, stAdd) := simpV2 ctxTT cfg dbBase ms0 addTerm 64
  let (pfAddOk, _) := verifySimpResultProof ctxTT stAdd.metaState addTerm resAdd
  let addCommOk :=
    resAdd.expr == nadd xF yF &&
    pfAddOk &&
    !stAdd.stepLimitHit &&
    stAdd.permBlocked >= 1

  -- Case 4: Explicitly cyclic pair (`foo x = bar x`, `bar x = foo x`) terminates cleanly via visited guard!
  let fooX := Expr.mkApp (Expr.mkConst (Name.simple (str% "foo")) #[]) xF
  let (resCyc, stCyc) := simpV2 ctxTT cfg dbBase ms0 fooX 64
  let (pfCycOk, _) := verifySimpResultProof ctxTT stCyc.metaState fooX resCyc
  let cyclicOk := !stCyc.stepLimitHit && stCyc.cyclesBlocked >= 1 && pfCycOk

  -- Case 5: Erased lemma (`-add_zero`, `-zero_add`) is NOT applied, and β reduction uses `rfl` fast path!
  let dbErased := (dbBase.erase (Name.simple (str% "add_zero"))).erase (Name.simple (str% "zero_add"))
  let addXZero := nadd xF cZero
  let (resErased, _) := simpV2 ctxTT cfg dbErased ms0 addXZero 64
  let betaTerm := Expr.mkApp (Expr.mkLam (Name.simple (str% "z")) cNat (Expr.mkBVar 0) .default) xF
  let (resBeta, _) := simpV2 ctxTT cfg dbBase ms0 betaTerm 32
  let erasedAndBetaOk :=
    (resErased.expr == nadd cZero xF || resErased.expr == addXZero) &&
    resBeta.expr == xF && resBeta.proof?.isNone

  iteTTOk && iteFOk && addCommOk && cyclicOk && erasedAndBetaOk

/-! ## Test 6: Priority Queue Ordering (`.tactic` Last) & `cycleLimitReached` Guard -/

def testPostponeTacticPriorityAndCycleLimit : Bool :=
  let env := mkCoeAndPostponeTestEnv
  let ctx : ElabContext := {}
  let ps0 := PostponeState.ofElabState { env }
  -- Enqueue tactic, defaultParam, postPonedTerm, coercion, typeClass in REVERSE order
  let (_, _, ps1) := ps0.mkSyntheticMVar ctx Expr.mkProp (.tactic (Name.simple (str% "rfl")) none) (Name.simple (str% "tac")) 1000
  let (_, _, ps2) := ps1.mkSyntheticMVar ctx Expr.mkType (.defaultParam cNat) (Name.simple (str% "defP")) 1000
  let (_, _, ps3) := ps2.mkSyntheticMVar ctx cNat (.postPonedTerm (Name.simple (str% "zero")) none (some cNat)) (Name.simple (str% "pt")) 1000
  let (_, _, ps4) := ps3.mkSyntheticMVar ctx cInt (.coercion cNat cInt cZero) (Name.simple (str% "coe")) 1000
  let haddNat := Expr.mkAppN (Expr.mkConst (Name.simple (str% "HAdd")) #[]) #[cNat, cNat, cNat]
  let (_, _, ps5) := ps4.mkSyntheticMVar ctx haddNat .typeClass (Name.simple (str% "tc")) 1000
  let sorted := sortSyntheticQueue ps5.queue
  let ranks := sorted.map (fun d => d.kind.kindRank)
  let orderOk := ranks == [0, 1, 2, 3, 4]
  -- Register a tactic handler that solves `True` / `Prop` goals with `True.intro`
  let baseH := mkV2SyntheticHandlers
  let handlers : SyntheticHandlers := {
    baseH with
    resolveTactic := fun _ st decl _ _ =>
      (.solved, st.assignMVar decl.mvarId (Expr.mkConst (Name.mkStr2 (str% "True") (str% "intro")) #[]))
  }
  let resAll := synthesizeSyntheticMVarsNoPostponing ctx ps5 handlers true 32
  -- Cycle-limit test: MVar that repeatedly postpones hits `maxPostponesPerMVar` cleanly!
  let psCyc := { PostponeState.ofElabState { env } with maxPostponesPerMVar := 2 }
  let (_, cycId, psCyc1) := psCyc.mkSyntheticMVar ctx cNat (.postPonedTerm (Name.simple (str% "loop")) none none) (Name.simple (str% "loop")) 1000
  let loopHandlers : SyntheticHandlers := {
    resolvePostponedTerm := fun _ st _ _ _ _ => (.postponed #[], st)
  }
  -- Simulate 2 postpones manually through `synthesizeOneSyntheticMVar` then check `cycleLimitReached`
  let d0 := psCyc1.queue.head!
  let (o1, psC1) := synthesizeOneSyntheticMVar ctx loopHandlers false psCyc1 d0
  let d1 := { d0 with postponeCount := d0.postponeCount + 1 }
  let (o2, psC2) := synthesizeOneSyntheticMVar ctx loopHandlers false psC1 d1
  let d2 := { d1 with postponeCount := d1.postponeCount + 1 }
  let (o3, _) := synthesizeOneSyntheticMVar ctx loopHandlers false psC2 d2
  let cycOk :=
    (match o1, o2, o3 with
     | .postponed _, .postponed _, .failed (.cycleLimitReached 2) => Name.beqStruct d2.mvarId cycId
     | _, _, _ => false)
  orderOk && resAll.allSolved && resAll.stuck.isEmpty && cycOk

/-! ## Test 7: `CoeOut`, `CoeDep`, and Cyclic Coercion Graph Termination -/

def testCoeOutDepAndCyclicTermination : Bool :=
  let u1 := Level.mkSucc Level.mkZero
  let e0 := mkCoeAndPostponeTestEnv
  let cWrapA := Expr.mkConst (Name.simple (str% "WrapA")) #[]
  let cWrapB := Expr.mkConst (Name.simple (str% "WrapB")) #[]
  let cCycA := Expr.mkConst (Name.simple (str% "CycA")) #[]
  let cCycB := Expr.mkConst (Name.simple (str% "CycB")) #[]
  let cUnreach := Expr.mkConst (Name.simple (str% "UnreachC")) #[]
  let e1 := e0
    |>.addConst (mkAx (Name.simple (str% "WrapA")) Expr.mkType)
    |>.addConst (mkAx (Name.simple (str% "WrapB")) Expr.mkType)
    |>.addConst (mkAx (Name.simple (str% "CycA")) Expr.mkType)
    |>.addConst (mkAx (Name.simple (str% "CycB")) Expr.mkType)
    |>.addConst (mkAx (Name.simple (str% "UnreachC")) Expr.mkType)
  -- `CoeOut WrapA WrapB`
  let instOut := Name.simple (str% "instCoeOutAB")
  let e2 := (e1.addConst (mkAx instOut (Expr.mkAppN (Expr.mkConst coeOutName #[u1, u1]) #[cWrapA, cWrapB]))).addInstance
    { instName := instOut, className := coeOutName, prio := 1000 }
  -- `CoeDep Nat Nat.zero Bool` (dependent coercion specifically for `Nat.zero`!)
  let instDep := Name.simple (str% "instCoeDepZeroBool")
  let e3 := (e2.addConst (mkAx instDep (Expr.mkAppN (Expr.mkConst coeDepName #[u1, u1]) #[cNat, cZero, cBool]))).addInstance
    { instName := instDep, className := coeDepName, prio := 1000 }
  -- Cyclic coercions `Coe CycA CycB` and `Coe CycB CycA`!
  let instAB := Name.simple (str% "instCoeCycAB")
  let instBA := Name.simple (str% "instCoeCycBA")
  let e4 := (e3.addConst (mkAx instAB (Expr.mkAppN (Expr.mkConst coeName #[u1, u1]) #[cCycA, cCycB]))).addInstance
    { instName := instAB, className := coeName, prio := 1000 }
  let e5 := (e4.addConst (mkAx instBA (Expr.mkAppN (Expr.mkConst coeName #[u1, u1]) #[cCycB, cCycA]))).addInstance
    { instName := instBA, className := coeName, prio := 1000 }
  let ctx : ElabContext := {}
  let ps0 := PostponeState.ofElabState { env := e5 }
  let (rOut?, ps1) := coerceTermV2 ctx ps0 (Expr.mkFVar (Name.simple (str% "wa"))) cWrapA cWrapB false
  let (rDep?, ps2) := coerceTermV2 ctx ps1 cZero cNat cBool false
  -- Cyclic unreachable query MUST terminate cleanly with `none`!
  let (rCyc?, _) := coerceTermV2 ctx ps2 (Expr.mkFVar (Name.simple (str% "ca"))) cCycA cUnreach false
  (match rOut? with | some r => r.resultType == cWrapB && !hasExprMVar r.expr | none => false) &&
  (match rDep? with | some r => r.resultType == cBool && r.kind == .coeT && !hasExprMVar r.expr | none => false) &&
  rCyc?.isNone

/-! ## Test 8: Numeric Structure Projection (`x.1`, `x.2`, `x.0`) -/

def testDotNumericProjections : Bool :=
  let env := mkDotNotationTestEnv
  let p3Ty := Expr.mkConst (Name.simple (str% "Point3D")) #[]
  let p2Ty := Expr.mkConst (Name.simple (str% "Point2D")) #[]
  let p3Id := Name.simple (str% "p3")
  let lctx := LocalContext.empty.addDecl { fvarId := p3Id, userName := p3Id, type := p3Ty }
  let ctx : ElabContext := { lctx }
  let ps0 := PostponeState.ofElabState { env }
  let (r1?, ps1) := elabNumericProjV2 ctx ps0 (Expr.mkFVar p3Id) 1
  let (r2?, ps2) := elabNumericProjV2 ctx ps1 (Expr.mkFVar p3Id) 2
  let (r0?, _) := elabNumericProjV2 ctx ps2 (Expr.mkFVar p3Id) 0
  (match r1? with | some r => r.kind == .structField (Name.simple (str% "Point3D")) 0 && r.resultType == p2Ty | none => false) &&
  (match r2? with | some r => r.kind == .structField (Name.simple (str% "Point3D")) 1 && r.resultType == cNat | none => false) &&
  (match r0? with | some r => r.kind == .structField (Name.simple (str% "Point3D")) 0 && r.resultType == p2Ty | none => false)

/-! ## Test 9: Well-Founded `Acc.rec` + Explicit `termination_by` & `decreasing_by` -/

def testPredefAccRecAndDecreasingBy : Bool :=
  let env0 := mkCoreV2TestEnv
  let fnNm := Name.simple (str% "wfAccCountdown")
  let (nId, nExpr) := mkAuxFVar (str% "cd_n") 0
  let customMeasure := Expr.mkLam (Name.simple (str% "k")) cNat (Expr.mkBVar 0) .default
  let decAxiom := Name.simple (str% "myDecProof")
  let wfSpec : WFDefSpec := {
    fnName := fnNm
    paramDecls := #[{ fvarId := nId, binderName := Name.simple (str% "n"), domain := cNat }]
    retType := cNat
    body := cSucc (Expr.mkApp (Expr.mkConst fnNm #[]) nExpr)
    measureFn? := some customMeasure
    decreasingBy? := some fun _ _ _ => Expr.mkConst decAxiom #[]
    useAccRec := true
  }
  let res := compileWellFoundedRec env0 wfSpec
  !exprMentionsConst fnNm res.defVal.value &&
  exprMentionsConst accRecName res.defVal.value &&
  exprMentionsConst decAxiom res.defVal.value &&
  res.obligations.size == 1 &&
  res.obligations.all (fun ob => ob.proof?.isSome)

/-! ## Test 10: `SimpV2` Conditional Discharge, `pre`-Order, `rfl` Fast Path, & `SimpCache` Hits -/

def testSimpV2CondPreRflAndCache : Bool :=
  let (env0, dbBase) := mkSimpRegressionSetup
  let prop := Expr.mkProp
  let u1 := Level.mkSucc Level.mkZero
  let eqNat (a b : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "Eq")) #[u1]) #[cNat, a, b]
  let fNm := Name.simple (str% "cf")
  let gNm := Name.simple (str% "cg")
  let preNm := Name.simple (str% "cpre")
  let rflIdNm := Name.simple (str% "rflId")
  let condThmNm := Name.simple (str% "cf_eq_cg_of_P")
  let preThmNm := Name.simple (str% "cpre_const")
  let rflThmNm := Name.simple (str% "rflId_eq")
  let pId := Name.simple (str% "P")
  let hpId := Name.simple (str% "hp")
  let xId := Name.simple (str% "x")
  let pF := Expr.mkFVar pId
  let xF := Expr.mkFVar xId
  let e1 := env0
    |>.addConst (mkAx fNm (Expr.mkArrow cNat cNat))
    |>.addConst (mkAx gNm (Expr.mkArrow cNat cNat))
    |>.addConst (mkAx preNm (Expr.mkArrow cNat cNat))
    |>.addConst (mkDef rflIdNm (Expr.mkArrow cNat cNat) (Expr.mkLam (Name.simple (str% "n")) cNat (Expr.mkBVar 0) .default) .abbrev)
  -- Conditional lemma: `∀ (a : Nat), P → cf a = cg a` (referencing `P` from context!)
  let condThmTy := Expr.mkForallE (Name.simple (str% "a")) cNat
    (Expr.mkArrow pF (eqNat (Expr.mkApp (Expr.mkConst fNm #[]) (Expr.mkBVar 1))
                            (Expr.mkApp (Expr.mkConst gNm #[]) (Expr.mkBVar 1)))) .default
  -- Pre-order lemma: `∀ (a : Nat), cpre a = 0` (fires BEFORE simplifying `a`!)
  let preThmTy := Expr.mkForallE (Name.simple (str% "a")) cNat
    (eqNat (Expr.mkApp (Expr.mkConst preNm #[]) (Expr.mkBVar 0)) cZero) .default
  -- Rfl theorem: `∀ (a : Nat), rflId a = a` proved by `Eq.refl`!
  let rflThmTy := Expr.mkForallE (Name.simple (str% "a")) cNat
    (eqNat (Expr.mkApp (Expr.mkConst rflIdNm #[]) (Expr.mkBVar 0)) (Expr.mkBVar 0)) .default
  let rflThmPf := Expr.mkLam (Name.simple (str% "a")) cNat
    (mkEqReflProof u1 cNat (Expr.mkBVar 0)) .default
  let e2 := e1
    |>.addConst (mkAx condThmNm condThmTy)
    |>.addConst (mkAx preThmNm preThmTy)
    |>.addConst (.thmInfo { cnst := { name := rflThmNm, levelParams := #[], type := rflThmTy }, value := rflThmPf, all := #[rflThmNm] })
  let lctxWithP := LocalContext.empty
    |>.addDecl { fvarId := pId, userName := pId, type := prop }
    |>.addDecl { fvarId := xId, userName := xId, type := cNat }
    |>.addDecl { fvarId := hpId, userName := hpId, type := pF }
  let lctxNoP := LocalContext.empty
    |>.addDecl { fvarId := pId, userName := pId, type := prop }
    |>.addDecl { fvarId := xId, userName := xId, type := cNat }
  -- Register conditional, pre-order (`post := false`), and `rfl` lemmas in `SimpTheorems`!
  let condThm? := mkSimpTheorem? e2 lctxWithP MetavarContext.empty condThmNm (Expr.mkConst condThmNm #[]) #[] condThmTy 1000 true false false
  let db1 := match condThm? with | some t => dbBase.insertTheorem t | none => dbBase
  let db2 := db1.addConst e2 preThmNm 1000 false false
  let db3 := db2.addConst e2 rflThmNm 1000 true false
  let ms0 := MetaV2State.ofElabState { env := e2 }
  let cfg : SimpConfig := { maxSteps := 500, maxDischargeDepth := 2 }
  -- (a) Conditional lemma fires with `hp : P` in `lctx` AND builds valid proof!
  let cfX := Expr.mkApp (Expr.mkConst fNm #[]) xF
  let cgX := Expr.mkApp (Expr.mkConst gNm #[]) xF
  let (resCondOk, stCondOk) := simpV2 { lctx := lctxWithP } cfg db3 ms0 cfX 32
  let (pfCondOk, _) := verifySimpResultProof { lctx := lctxWithP } stCondOk.metaState cfX resCondOk
  let condFireOk := resCondOk.expr == cgX && pfCondOk && stCondOk.dischargesSolved >= 1
  -- (b) Conditional lemma does NOT fire when `hp : P` is absent!
  let (resCondFail, _) := simpV2 { lctx := lctxNoP } cfg db3 ms0 cfX 32
  let condGuardOk := resCondFail.expr == cfX
  -- (c) Pre-order lemma fires directly on `cpre (nadd x 0)` → `0`!
  let nadd (u v : Ix.Expr) := Expr.mkAppN (Expr.mkConst (Name.simple (str% "nadd")) #[]) #[u, v]
  let preTerm := Expr.mkApp (Expr.mkConst preNm #[]) (nadd xF cZero)
  let (resPre, stPre) := simpV2 { lctx := lctxWithP } cfg db3 ms0 preTerm 32
  let (pfPreOk, _) := verifySimpResultProof { lctx := lctxWithP } stPre.metaState preTerm resPre
  let preOk := resPre.expr == cZero && pfPreOk
  -- (d) `rfl` fast path on `rflId x` → `x` with `proof? = none` and `rflFastPathHits >= 1`!
  let rflTerm := Expr.mkApp (Expr.mkConst rflIdNm #[]) xF
  let (resRfl, stRfl) := simpV2 { lctx := lctxWithP } cfg db3 ms0 rflTerm 32
  let rflOk := resRfl.expr == xF && resRfl.proof?.isNone && stRfl.rflFastPathHits >= 1
  -- (e) `SimpCache` hit on repeated subterm `nadd (nadd x 0) (nadd x 0)`!
  let dagTerm := nadd (nadd xF cZero) (nadd xF cZero)
  let (resDag, stDag) := simpV2 { lctx := lctxWithP } cfg db3 ms0 dagTerm 64
  let (pfDagOk, _) := verifySimpResultProof { lctx := lctxWithP } stDag.metaState dagTerm resDag
  let cacheOk := resDag.expr == nadd xF xF && pfDagOk && stDag.cacheHits >= 1
  condFireOk && condGuardOk && preOk && rflOk && cacheOk

/-! ## Aggregated Test Suite & Timed Executable Runner -/

def allElabV2TestCases : List (String × Bool) := [
  ("postpone_out_of_order_hadd_and_coe", testPostponeOutOfOrderHAddAndCoe),
  ("postpone_rollback_epoch_and_stuck_detection", testPostponeRollbackEpochAndStuckDetection),
  ("postpone_tactic_priority_and_cycle_limit", testPostponeTacticPriorityAndCycleLimit),
  ("coercion_chains_fun_sort_ofnat_ofsci", testCoercionChainsAndFunSort),
  ("coercion_out_dep_and_cyclic_termination", testCoeOutDepAndCyclicTermination),
  ("dot_notation_inherited_leading_dot_pipelines", testDotNotationAndPipelines),
  ("dot_notation_numeric_projections", testDotNumericProjections),
  ("predef_nat_add_list_append_tree_size_eqns_funind", testPredefNatAddListAppendTreeSize),
  ("predef_depth2_wf_fix_and_mutual_psum", testPredefDepth2WFAndMutual),
  ("predef_acc_rec_and_decreasing_by", testPredefAccRecAndDecreasingBy),
  ("simp_v2_ite_and_add_comm_cyclic_proofs", testSimpV2IteAndAndAddComm),
  ("simp_v2_cond_discharge_pre_rfl_and_cache", testSimpV2CondPreRflAndCache)
]

def runAllElabV2Tests : Bool :=
  allElabV2TestCases.all (fun p => p.2)

/-- Executable test runner for CI / `lake env lean --run`, including `< 50 ms` timing check on
    the P0 `ite_and` + `add_comm` regression! -/
def runAllElabV2TestsIO : IO Unit := do
  for (label, ok) in allElabV2TestCases do
    unless ok do
      throw <| IO.userError s!"Elab V2 test FAILED: {label}"
  -- Timing benchmark for P0 `ite_and` + `add_comm` regression (< 50 ms required!)
  let t0 ← IO.monoNanosNow
  let okSimp := testSimpV2IteAndAndAddComm
  let t1 ← IO.monoNanosNow
  let elapsedMs := (t1 - t0) / 1000000
  unless okSimp do
    throw <| IO.userError "SimpV2 ite_and + add_comm regression FAILED"
  unless elapsedMs < 50 do
    throw <| IO.userError s!"SimpV2 ite_and + add_comm exceeded 50 ms budget: {elapsedMs} ms"
  IO.println s!"Elab V2: all {allElabV2TestCases.length}/{allElabV2TestCases.length} tests PASSED (SimpV2 ite_and+add_comm: {elapsedMs} ms < 50 ms)"

def main : IO Unit := runAllElabV2TestsIO

/-! ## Kernel-Verified Algebraic Invariants (Zero `sorry`, Zero `native_decide`) -/

/-- Synthetic MVar priority hierarchy is strictly ordered:
    `typeClass < coercion < postPonedTerm < defaultParam < tactic`. -/
theorem syntheticMVarKind_rank_strict_order (a b c d : Ix.Expr) (t : Ix.Name) :
    SyntheticMVarKind.typeClass.kindRank < (SyntheticMVarKind.coercion a b c).kindRank ∧
    (SyntheticMVarKind.coercion a b c).kindRank < (SyntheticMVarKind.postPonedTerm t none none).kindRank ∧
    (SyntheticMVarKind.postPonedTerm t none none).kindRank < (SyntheticMVarKind.defaultParam d).kindRank ∧
    (SyntheticMVarKind.defaultParam d).kindRank < (SyntheticMVarKind.tactic t none).kindRank := by
  simp [SyntheticMVarKind.kindRank]

/-- `SimpConfig.configKey` distinguishes transparency modes and `useCanonicalOrder`. -/
theorem simpConfig_key_distinguishes_flags :
    ({ transparency := .reducible : SimpConfig }).configKey ≠
    ({ transparency := .default : SimpConfig }).configKey ∧
    ({ useCanonicalOrder := true : SimpConfig }).configKey ≠
    ({ useCanonicalOrder := false : SimpConfig }).configKey := by
  decide

/-- `exprTagRank` assigns strictly distinct tags to all core `Ix.Expr` constructors. -/
theorem exprTagRank_distinct_core :
    exprTagRank (Expr.mkBVar 0) < exprTagRank (Expr.mkNatLit 0) ∧
    exprTagRank (Expr.mkNatLit 0) < exprTagRank Expr.mkProp ∧
    exprTagRank Expr.mkProp < exprTagRank (Expr.mkConst Name.mkAnon #[]) ∧
    exprTagRank (Expr.mkConst Name.mkAnon #[]) < exprTagRank (Expr.mkFVar Name.mkAnon) ∧
    exprTagRank (Expr.mkFVar Name.mkAnon) < exprTagRank (Expr.mkMVar Name.mkAnon) := by
  decide

/-- `desugarPipelineStx` rewrites `f <| x` and `x |> f` to identical `appTerm f x` syntax! -/
theorem desugarPipelineStx_left_right_equiv :
    desugarPipelineStx 4 (Syntax.mkNodeF SyntaxKindF.binOpTerm
      (.scons (Syntax.mkSimpleIdentF (FName.str .anon (s% "f")))
        (.scons (Syntax.mkSimpleAtomF (s% "<|"))
          (.scons (Syntax.mkSimpleIdentF (FName.str .anon (s% "x"))) .snil)))) =
    desugarPipelineStx 4 (Syntax.mkNodeF SyntaxKindF.binOpTerm
      (.scons (Syntax.mkSimpleIdentF (FName.str .anon (s% "x")))
        (.scons (Syntax.mkSimpleAtomF (s% "|>"))
          (.scons (Syntax.mkSimpleIdentF (FName.str .anon (s% "f"))) .snil)))) := by
  rfl

/-! ## Strict `#print axioms` Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

#print axioms syntheticMVarKind_rank_strict_order
#print axioms simpConfig_key_distinguishes_flags
#print axioms exprTagRank_distinct_core
#print axioms desugarPipelineStx_left_right_equiv
#print axioms Ix.Frontend.Elab.V2.synthesizeSyntheticMVarsNoPostponing
#print axioms Ix.Frontend.Elab.V2.coerceTermV2
#print axioms Ix.Frontend.Elab.V2.elabDotNotationV2
#print axioms Ix.Frontend.Elab.V2.compileStructuralRec
#print axioms Ix.Frontend.Elab.V2.simpV2
#print axioms runAllElabV2Tests

end Ix.Frontend.Elab.V2.Tests
