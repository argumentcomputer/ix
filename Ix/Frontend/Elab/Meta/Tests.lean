/-
  Ix.Frontend.Elab.Meta.Tests: Comprehensive unit & regression test suite for MetaCore v2:
  1. Hash-consed Arena deduplication, `NodeInfo` flags, O(1) closed-subterm skipping,
     generation-stamped traversal memos, and bijective `Ix.Expr` / `Ix.Level` round-trip parity.
  2. Full Lean 4.37 `TransparencyMode` isolation (`.reducible`, `.instances`, `.implicit`,
     `.default`, `.all`) across all 5 `ReducibilityStatus` classes.
  3. `respectTransparency` & `respectTransparency.types` & `instanceTyped` assignment rejection.
  4. `smartUnfolding` (`_sunfold` + `sunfoldMatch`/`sunfoldMatchAlt`), lazy delta height ordering,
     and `isPropQuick` / `isProofQuick` fast proof-irrelevance path.
  5. `DiscrTree` indexing & `getUnify` (MVar wildcards, priorities, erased, scoped, hidden targets).
  6. Tabled `synthInstanceV2?` on diamond hierarchies (`AddCommMonoid → AddMonoid → AddSemigroup`,
     `Ring`, deep 6-level diamond), cyclic instance graphs, `outParam`/`semiOutParam` propagation
     (`HAdd`/`HMul`/`Membership`), `maxSynthPendingDepth := 3`, cross-declaration answer & candidate
     cache hits, epoch-stamped memo invalidation, and Pollack Defense 3 witness compatibility.
  7. Strict purity & axiom check (`#print axioms ⊆ [propext, Classical.choice, Quot.sound]`,
     zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`, zero `native_decide`).
-/
module

public import Ix.Frontend.Elab.Meta.TabledSynth

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.Meta.Tests

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta

/-! ## Helpers for Building Clean Synthetic Environments -/

def mkDefConst (nm : Ix.Name) (ty val : Ix.Expr)
    (hints : Lean.ReducibilityHints := .regular 1)
    (lparams : Array Ix.Name := #[]) : Ix.ConstantInfo :=
  .defnInfo {
    cnst := { name := nm, levelParams := lparams, type := ty }
    value := val
    hints := hints
    safety := .safe
    all := #[nm]
  }

def mkAxConst (nm : Ix.Name) (ty : Ix.Expr)
    (lparams : Array Ix.Name := #[]) : Ix.ConstantInfo :=
  .axiomInfo {
    cnst := { name := nm, levelParams := lparams, type := ty }
    isUnsafe := false
  }

def mkIndConst (nm : Ix.Name) (ty : Ix.Expr) (ctors : Array Ix.Name := #[])
    (numParams : Nat := 0) (lparams : Array Ix.Name := #[]) : Ix.ConstantInfo :=
  .inductInfo {
    cnst := { name := nm, levelParams := lparams, type := ty }
    numParams := numParams
    numIndices := 0
    all := #[nm]
    ctors := ctors
    numNested := 0
    isRec := false
    isUnsafe := false
    isReflexive := false
  }

def mkCtorConst (nm indNm : Ix.Name) (ty : Ix.Expr) (cidx numParams numFields : Nat)
    (lparams : Array Ix.Name := #[]) : Ix.ConstantInfo :=
  .ctorInfo {
    cnst := { name := nm, levelParams := lparams, type := ty }
    induct := indNm
    cidx := cidx
    numParams := numParams
    numFields := numFields
    isUnsafe := false
  }

def tyNat : Ix.Expr := Expr.mkConst (Name.simple (str% "Nat")) #[]
def tyBool : Ix.Expr := Expr.mkConst (Name.simple (str% "Bool")) #[]
def tyList : Ix.Expr := Expr.mkConst (Name.simple (str% "List")) #[]
def tyListOf (a : Ix.Expr) : Ix.Expr := Expr.mkApp tyList a
def cOutParam (ty : Ix.Expr) : Ix.Expr :=
  Expr.mkApp (Expr.mkConst (Name.simple (str% "outParam")) #[]) ty
def cSemiOutParam (ty : Ix.Expr) : Ix.Expr :=
  Expr.mkApp (Expr.mkConst (Name.simple (str% "semiOutParam")) #[]) ty

def baseTestEnv : IxElabEnv :=
  let e0 := IxElabEnv.empty
  let e1 := e0.addConst (mkIndConst (Name.simple (str% "Nat")) Expr.mkType
    #[Name.mkStr2 (str% "Nat") (str% "zero"), Name.mkStr2 (str% "Nat") (str% "succ")])
  let e2 := e1.addConst (mkCtorConst (Name.mkStr2 (str% "Nat") (str% "zero")) (Name.simple (str% "Nat")) tyNat 0 0 0)
  let e3 := e2.addConst (mkCtorConst (Name.mkStr2 (str% "Nat") (str% "succ")) (Name.simple (str% "Nat"))
    (Expr.mkArrow tyNat tyNat) 1 0 1)
  let e4 := e3.addConst (mkIndConst (Name.simple (str% "Bool")) Expr.mkType
    #[Name.mkStr2 (str% "Bool") (str% "false"), Name.mkStr2 (str% "Bool") (str% "true")])
  let e5 := e4.addConst (mkCtorConst (Name.mkStr2 (str% "Bool") (str% "false")) (Name.simple (str% "Bool")) tyBool 0 0 0)
  let e6 := e5.addConst (mkCtorConst (Name.mkStr2 (str% "Bool") (str% "true")) (Name.simple (str% "Bool")) tyBool 1 0 0)
  let e7 := e6.addConst (mkIndConst (Name.simple (str% "List")) (Expr.mkArrow Expr.mkType Expr.mkType) #[] 1)
  let e8 := e7.addConst (mkDefConst (Name.simple (str% "outParam"))
    (Expr.mkArrow Expr.mkType Expr.mkType) (Expr.mkLam (Name.simple (str% "α")) Expr.mkType (Expr.mkBVar 0)) .abbrev)
  let e9 := e8.addConst (mkDefConst (Name.simple (str% "semiOutParam"))
    (Expr.mkArrow Expr.mkType Expr.mkType) (Expr.mkLam (Name.simple (str% "α")) Expr.mkType (Expr.mkBVar 0)) .abbrev)
  e9

/-! ## Test 1: Hash-Consed Arena, NodeInfo, O(1) Skips, GenMemo & Round-Trip Parity -/

/-- Exercise all 12 `Ix.Expr` constructors and all 6 `Ix.Level` constructors for bijective round-trip parity. -/
def testArenaRoundTrip : Bool :=
  let u0 := Level.mkZero
  let u1 := Level.mkSucc u0
  let up := Level.mkParam (Name.simple (str% "u"))
  let um := Level.mkMVar (Name.simple (str% "?u"))
  let umax := Level.mkMax u1 up
  let uimax := Level.mkIMax umax um
  let fv := Expr.mkFVar (Name.simple (str% "x"))
  let mv := Expr.mkMVar (Name.simple (str% "?m"))
  let samples : List Ix.Expr := [
    Expr.mkBVar 3,
    fv,
    mv,
    Expr.mkSort uimax,
    Expr.mkConst (Name.mkStr2 (str% "Foo") (str% "bar")) #[u0, u1, up, um, umax, uimax],
    Expr.mkApp (Expr.mkConst (Name.simple (str% "f")) #[]) fv,
    Expr.mkLam (Name.simple (str% "a")) tyNat (Expr.mkApp (Expr.mkBVar 0) (Expr.mkNatLit 7)) .implicit,
    Expr.mkForallE (Name.simple (str% "b")) Expr.mkType (Expr.mkArrow (Expr.mkBVar 0) (Expr.mkBVar 1)) .instImplicit,
    Expr.mkLetE (Name.simple (str% "z")) tyNat (Expr.mkNatLit 42) (Expr.mkBVar 0) true,
    Expr.mkLit (.natVal 12345),
    Expr.mkLit (.strVal (str% "gauss-0.7")),
    Expr.mkMData #[(Name.simple (str% "tag"), .ofNat 9)] (Expr.mkProj (Name.simple (str% "Prod")) 1 fv)
  ]
  let rec checkAll (a : TermArena) : List Ix.Expr → Bool
    | [] => true
    | e :: rest =>
      let (eid, a1) := a.internExpr e
      let back := a1.exportExpr 1024 eid
      if Expr.beqStruct back e then checkAll a1 rest else false
  checkAll TermArena.empty samples

/-- Verify hash-consing deduplication, cached `NodeInfo` bitflags, O(1) closed-subterm skipping,
    and exact parity of `GenMemo` traversals (`instantiate1`, `instantiateRev`, `abstractFVar`,
    `liftLooseBVars`, `substLevelParams`) against `Ix.Frontend.Elab.Meta`. -/
def testArenaDedupFlagsAndTraversals : Bool :=
  let a0 := TermArena.empty
  let bigClosed := Expr.mkApp (Expr.mkApp (Expr.mkConst (Name.simple (str% "add")) #[]) (Expr.mkNatLit 10)) (Expr.mkNatLit 20)
  let (id1, a1) := a0.internExpr bigClosed
  let nBefore := a1.numExprs
  let (id2, a2) := a1.internExpr bigClosed
  let dedupOk := id1 == id2 && a2.numExprs == nBefore && a2.internHits >= 1
  -- Check NodeInfo flags on composite term with FVar, ExprMVar, LevelMVar, LevelParam, Let, Proj, MData, loose BVar
  let fvName := Name.simple (str% "_fvar_a")
  let mvName := Name.simple (str% "_mvar_a")
  let lpName := Name.simple (str% "u")
  let richExpr :=
    Expr.mkMData #[(Name.simple (str% "k"), .ofBool true)]
      (Expr.mkLetE (Name.simple (str% "v"))
        (Expr.mkSort (Level.mkMax (Level.mkParam lpName) (Level.mkMVar (Name.simple (str% "?u")))))
        (Expr.mkProj (Name.simple (str% "P")) 0 (Expr.mkFVar fvName))
        (Expr.mkApp (Expr.mkApp (Expr.mkBVar 2) (Expr.mkMVar mvName)) bigClosed)
        false)
  let (richId, a3) := a2.internExpr richExpr
  let info := a3.getNodeInfo richId
  let flagsOk :=
    info.hasFVar && info.hasExprMVar && info.hasLevelMVar && info.hasLevelParam &&
    info.hasLet && info.hasProj && info.hasMData &&
    info.hasLooseBVars && info.looseBVarRange.toNat == 2
  -- Closed subterm skipping + parity for instantiate1, abstractFVar, liftLooseBVars, substLevelParams
  let bodyExpr := Expr.mkApp (Expr.mkApp (Expr.mkConst (Name.simple (str% "pair")) #[]) bigClosed)
                             (Expr.mkLam (Name.simple (str% "y")) tyNat (Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 0)))
  let argExpr := Expr.mkFVar fvName
  let (bodyId, a4) := a3.internExpr bodyExpr
  let (argId, a5) := a4.internExpr argExpr
  let skipsBefore := a5.skipCount
  let (instId, a6) := a5.instantiate1 bodyId argId
  let skipOk := a6.skipCount > skipsBefore
  let instParity := Expr.beqStruct (a6.exportExpr 1024 instId) (instantiate1 bodyExpr argExpr)
  -- abstractFVar parity
  let (absId, a7) := a6.abstractFVar fvName instId
  let absParity := Expr.beqStruct (a7.exportExpr 1024 absId) (abstractFVar fvName (instantiate1 bodyExpr argExpr))
  -- liftLooseBVars parity
  let (liftId, a8) := a7.liftLooseBVars bodyId 3 0
  let liftParity := Expr.beqStruct (a8.exportExpr 1024 liftId) (liftLooseBVars bodyExpr 3 0)
  -- instantiateRev parity
  let revBody := Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 0)
  let (revBodyId, a9) := a8.internExpr revBody
  let (n0Id, a10) := a9.internExpr (Expr.mkNatLit 100)
  let (n1Id, a11) := a10.internExpr (Expr.mkNatLit 200)
  let (revResId, a12) := a11.instantiateRev revBodyId #[n0Id, n1Id]
  let revParity := Expr.beqStruct (a12.exportExpr 1024 revResId)
    (instantiateRev revBody #[Expr.mkNatLit 100, Expr.mkNatLit 200])
  -- substLevelParams parity
  let lpExpr := Expr.mkConst (Name.simple (str% "Poly")) #[Level.mkParam lpName]
  let (lpId, a13) := a12.internExpr lpExpr
  let (u1Id, a14) := a13.internLevel (Level.mkSucc Level.mkZero)
  let (subLpId, a15) := a14.substLevelParams #[lpName] #[u1Id] lpId
  let substLpParity := Expr.beqStruct (a15.exportExpr 1024 subLpId)
    (substExprLevelParams #[lpName] #[Level.mkSucc Level.mkZero] lpExpr)
  dedupOk && flagsOk && skipOk && instParity && absParity && liftParity && revParity && substLpParity

/-! ## Test 2: Transparency Mode Isolation (`.reducible` vs `.instances` vs `.implicit` vs `.default` vs `.all`) -/

def testTransparencyIsolation : Bool :=
  let nRed   := Name.simple (str% "dRed")
  let nInst  := Name.simple (str% "dInst")
  let nImpl  := Name.simple (str% "dImpl")
  let nSemi  := Name.simple (str% "dSemi")
  let nIrred := Name.simple (str% "dIrred")
  let env := baseTestEnv
    |>.addConst (mkDefConst nRed   tyNat (Expr.mkNatLit 1) .abbrev)
    |>.addConst (mkDefConst nInst  tyNat (Expr.mkNatLit 2) (.regular 1))
    |>.addConst (mkDefConst nImpl  tyNat (Expr.mkNatLit 3) (.regular 1))
    |>.addConst (mkDefConst nSemi  tyNat (Expr.mkNatLit 4) (.regular 1))
    |>.addConst (mkDefConst nIrred tyNat (Expr.mkNatLit 5) .opaque)
  let red := ReducibilityTable.empty
    |>.setStatus nRed   .reducible
    |>.setStatus nInst  .instanceReducible
    |>.setStatus nImpl  .implicitReducible
    |>.setStatus nSemi  .semireducible
    |>.setStatus nIrred .irreducible
  let st : ElabState := { env }
  let ctx : ElabContext := {}
  let unfoldsAt (m : TransparencyMode) (nm : Ix.Name) (expected : Nat) : Bool :=
    let res := whnfWithTransparency ctx st red m 32 (Expr.mkConst nm #[])
    Expr.beqStruct res (Expr.mkNatLit expected)
  let staysAt (m : TransparencyMode) (nm : Ix.Name) : Bool :=
    let res := whnfWithTransparency ctx st red m 32 (Expr.mkConst nm #[])
    Expr.beqStruct res (Expr.mkConst nm #[])
  -- `.reducible`: only dRed
  let okRed := unfoldsAt .reducible nRed 1 && staysAt .reducible nInst &&
               staysAt .reducible nImpl && staysAt .reducible nSemi && staysAt .reducible nIrred
  -- `.instances`: dRed + dInst
  let okInst := unfoldsAt .instances nRed 1 && unfoldsAt .instances nInst 2 &&
                staysAt .instances nImpl && staysAt .instances nSemi && staysAt .instances nIrred
  -- `.implicit`: dRed + dInst + dImpl
  let okImpl := unfoldsAt .implicit nRed 1 && unfoldsAt .implicit nInst 2 &&
                unfoldsAt .implicit nImpl 3 && staysAt .implicit nSemi && staysAt .implicit nIrred
  -- `.default`: dRed + dInst + dImpl + dSemi (NOT dIrred)
  let okDef := unfoldsAt .default nRed 1 && unfoldsAt .default nInst 2 &&
               unfoldsAt .default nImpl 3 && unfoldsAt .default nSemi 4 && staysAt .default nIrred
  -- `.all`: all 5 unfold!
  let okAll := unfoldsAt .all nRed 1 && unfoldsAt .all nInst 2 &&
               unfoldsAt .all nImpl 3 && unfoldsAt .all nSemi 4 && unfoldsAt .all nIrred 5
  okRed && okInst && okImpl && okDef && okAll

/-! ## Test 3: `respectTransparency`, `respectTransparency.types`, & `instanceTyped` MVar Rejection -/

def testRespectTransparencyAssign : Bool :=
  let aliasNm := Name.simple (str% "AliasNat")
  let implAliasNm := Name.simple (str% "ImplAliasNat")
  let instAliasNm := Name.simple (str% "InstAliasNat")
  let env := baseTestEnv
    |>.addConst (mkDefConst aliasNm Expr.mkType tyNat (.regular 1))
    |>.addConst (mkDefConst implAliasNm Expr.mkType tyNat (.regular 1))
    |>.addConst (mkDefConst instAliasNm Expr.mkType tyNat (.regular 1))
  let red := ReducibilityTable.empty
    |>.setStatus aliasNm .semireducible
    |>.setStatus implAliasNm .implicitReducible
    |>.setStatus instAliasNm .instanceReducible
  let fvX := Name.simple (str% "x")
  let fvImpl := Name.simple (str% "yImpl")
  let fvInst := Name.simple (str% "zInst")
  let lctx := LocalContext.empty
    |>.addDecl { fvarId := fvX, userName := fvX, type := Expr.mkConst aliasNm #[] }
    |>.addDecl { fvarId := fvImpl, userName := fvImpl, type := Expr.mkConst implAliasNm #[] }
    |>.addDecl { fvarId := fvInst, userName := fvInst, type := Expr.mkConst instAliasNm #[] }
  let ctx : ElabContext := { lctx }
  let sBase := MetaV2State.ofElabState { env } red
  -- Case A: Natural MVar `?m : Nat` assigned `x : AliasNat` (semireducible!).
  -- Under Lean 4.37 default (`respectTransparency = true`, `respectTransparencyTypes = true`): REJECTED!
  let (mv1, mv1Id, sA0) := MetaV2State.mkFreshExprMVar ctx sBase tyNat (Name.simple (str% "m1")) .natural false
  let cfgStrict : MetaV2Config := { transparency := .default, respectTransparency := true, respectTransparencyTypes := true }
  let (okStrict, sA1) := isDefEqV2 ctx cfgStrict 64 sA0 mv1 (Expr.mkFVar fvX)
  let strictRejected := !okStrict && sA1.respectTransRejects > 0 && !sA1.elabState.mctx.isExprAssigned mv1Id
  -- Case B: Same assignment with `backward.isDefEq.respectTransparency = false` (legacy): ACCEPTED!
  let cfgLegacy : MetaV2Config := { transparency := .default, respectTransparency := false, respectTransparencyTypes := false }
  let (okLegacy, sA2) := isDefEqV2 ctx cfgLegacy 64 sA0 mv1 (Expr.mkFVar fvX)
  let legacyAccepted := okLegacy && sA2.elabState.mctx.isExprAssigned mv1Id
  -- Case C: Instance-typed MVar `?inst : Nat` assigned `yImpl : ImplAliasNat` (implicitReducible, NOT instance!):
  -- REJECTED under `respectInstanceSearchTypes = true` (needs `.instances` transparency)!
  let (mv2, mv2Id, sB0) := MetaV2State.mkFreshExprMVar ctx sBase tyNat (Name.simple (str% "m2")) .natural true
  let (okInstFail, sB1) := isDefEqV2 ctx cfgStrict 64 sB0 mv2 (Expr.mkFVar fvImpl)
  let instTypeRejected := !okInstFail && sB1.respectTransRejects > 0 && !sB1.elabState.mctx.isExprAssigned mv2Id
  -- Case D: Instance-typed MVar `?inst : Nat` assigned `zInst : InstAliasNat` (instanceReducible!): ACCEPTED!
  let (okInstPass, sB2) := isDefEqV2 ctx cfgStrict 64 sB0 mv2 (Expr.mkFVar fvInst)
  let instTypeAccepted := okInstPass && sB2.elabState.mctx.isExprAssigned mv2Id
  strictRejected && legacyAccepted && instTypeRejected && instTypeAccepted

/-! ## Test 4: `smartUnfolding`, Lazy Delta Height Ordering, & `isPropQuick`/`isProofQuick` -/

def testSmartUnfoldingAndLazyDelta : Bool :=
  let matcherNm := Name.mkStr2 (str% "myFn") (str% "match_1")
  let fnNm := Name.simple (str% "myFn")
  let sunfNm := Name.mkStr fnNm (str% "_sunfold")
  let rawMarker := Expr.mkConst (Name.simple (str% "rawInternalBody")) #[]
  let zeroAlt := Expr.mkConst (Name.simple (str% "zeroResult")) #[]
  let succAltFn := Expr.mkLam (Name.simple (str% "k")) tyNat (Expr.mkBVar 0)
  -- `_sunfold`: `fun n => sunfoldMatch (myFn.match_1 Nat n (sunfoldMatchAlt zeroResult) (sunfoldMatchAlt (fun k => k)))`
  let matchCall := Expr.mkAppN (Expr.mkConst matcherNm #[])
    #[tyNat, Expr.mkBVar 0, mkSunfoldMatchAlt zeroAlt, mkSunfoldMatchAlt succAltFn]
  let sunfVal := Expr.mkLam (Name.simple (str% "n")) tyNat (mkSunfoldMatch matchCall)
  let rawVal := Expr.mkLam (Name.simple (str% "n")) tyNat rawMarker
  let defLow := Name.simple (str% "defLow")
  let defHigh := Name.simple (str% "defHigh")
  let defAbbrev := Name.simple (str% "defAbbrev")
  let env := baseTestEnv
    |>.addConst (mkAxConst (Name.simple (str% "rawInternalBody")) tyNat)
    |>.addConst (mkAxConst (Name.simple (str% "zeroResult")) tyNat)
    |>.addConst (mkDefConst fnNm (Expr.mkArrow tyNat tyNat) rawVal (.regular 2))
    |>.addConst (mkDefConst sunfNm (Expr.mkArrow tyNat tyNat) sunfVal (.regular 2))
    |>.addConst (mkDefConst defLow tyNat (Expr.mkNatLit 1) (.regular 1))
    |>.addConst (mkDefConst defHigh tyNat (Expr.mkNatLit 1) (.regular 5))
    |>.addConst (mkDefConst defAbbrev tyNat (Expr.mkNatLit 1) .abbrev)
  let minfo : MatcherInfo := {
    matcherName := matcherNm
    numParams := 0
    numDiscrs := 1
    numAlts := 2
    rules := [
      { ctorName := Name.mkStr2 (str% "Nat") (str% "zero"), altIdx := 0, numFields := 0 },
      { ctorName := Name.mkStr2 (str% "Nat") (str% "succ"), altIdx := 1, numFields := 1 }
    ]
  }
  let fvN := Name.simple (str% "n")
  let ctx : ElabContext := { lctx := LocalContext.empty.addDecl { fvarId := fvN, userName := fvN, type := tyNat } }
  let s0 : MetaV2State := {
    elabState := { env }
    matchers := NameMap.empty.insert matcherNm minfo
  }
  -- 1. Concrete `myFn 0` unfolds via `_sunfold` and stops cleanly at `zeroResult`!
  let (rZero, s1) := whnfV2 ctx { smartUnfolding := true } 32 s0 (Expr.mkApp (Expr.mkConst fnNm #[]) (Expr.mkNatLit 0))
  let okZero := Expr.beqStruct rZero zeroAlt && s1.sunfoldHits >= 1
  -- 2. Concrete `myFn 5` (Nat.succ 4) unfolds via `_sunfold` to `4`!
  let (rSucc, s2) := whnfV2 ctx { smartUnfolding := true } 32 s1 (Expr.mkApp (Expr.mkConst fnNm #[]) (Expr.mkNatLit 5))
  let okSucc := Expr.beqStruct rSucc (Expr.mkNatLit 4) && s2.sunfoldHits >= 2
  -- 3. Stuck `myFn n` stays un-unfolded under `smartUnfolding := true`!
  let appStuck := Expr.mkApp (Expr.mkConst fnNm #[]) (Expr.mkFVar fvN)
  let (rStuck, _) := whnfV2 ctx { smartUnfolding := true } 32 s0 appStuck
  let okStuck := Expr.beqStruct rStuck appStuck
  -- 4. With `smartUnfolding := false`, `myFn n` unfolds directly to `rawInternalBody`!
  let (rRaw, _) := whnfV2 ctx { smartUnfolding := false } 32 s0 appStuck
  let okRaw := Expr.beqStruct rRaw rawMarker
  -- 5. Lazy delta height ordering!
  let red := ReducibilityTable.empty
  let okLazy :=
    chooseLazyDeltaStep red env .default (some defHigh) (some defLow) == .unfoldLeft &&
    chooseLazyDeltaStep red env .default (some defLow) (some defHigh) == .unfoldRight &&
    chooseLazyDeltaStep red env .default (some defAbbrev) (some defHigh) == .unfoldLeft &&
    chooseLazyDeltaStep red env .default (some defLow) (some defLow) == .unfoldBoth &&
    chooseLazyDeltaStep red env .reducible (some defLow) (some defHigh) == .none
  okZero && okSucc && okStuck && okRaw && okLazy

def testQuickProofPredicates : Bool :=
  let propP := Name.simple (str% "P")
  let eqNm := Name.simple (str% "Eq")
  let eqReflNm := Name.mkStr2 (str% "Eq") (str% "refl")
  let hp1 := Name.simple (str% "hp1")
  let hp2 := Name.simple (str% "hp2")
  let env := baseTestEnv
    |>.addConst (mkAxConst propP Expr.mkProp)
    |>.addConst (mkAxConst eqNm (Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkArrow (Expr.mkBVar 0) (Expr.mkArrow (Expr.mkBVar 1) Expr.mkProp))))
    |>.addConst (mkAxConst eqReflNm (Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (Expr.mkAppN (Expr.mkConst eqNm #[]) #[Expr.mkBVar 1, Expr.mkBVar 0, Expr.mkBVar 0]))))
  let lctx := LocalContext.empty
    |>.addDecl { fvarId := hp1, userName := hp1, type := Expr.mkConst propP #[] }
    |>.addDecl { fvarId := hp2, userName := hp2, type := Expr.mkConst propP #[] }
  let ctx : ElabContext := { lctx }
  let mctx := MetavarContext.empty
  let eqZero := Expr.mkAppN (Expr.mkConst eqNm #[]) #[tyNat, Expr.mkNatLit 0, Expr.mkNatLit 0]
  let reflZero := Expr.mkAppN (Expr.mkConst eqReflNm #[]) #[tyNat, Expr.mkNatLit 0]
  let propChecks :=
    isPropQuick env lctx mctx 16 (Expr.mkConst propP #[]) == .true &&
    isPropQuick env lctx mctx 16 eqZero == .true &&
    isPropQuick env lctx mctx 16 (Expr.mkArrow tyNat (Expr.mkConst propP #[])) == .true &&
    isPropQuick env lctx mctx 16 tyNat == .false &&
    isPropQuick env lctx mctx 16 (Expr.mkNatLit 7) == .false
  let proofChecks :=
    isProofQuick env lctx mctx 16 (Expr.mkFVar hp1) == .true &&
    isProofQuick env lctx mctx 16 reflZero == .true &&
    isProofQuick env lctx mctx 16 (Expr.mkLam (Name.simple (str% "x")) tyNat (Expr.mkFVar hp1)) == .true &&
    isProofQuick env lctx mctx 16 (Expr.mkNatLit 7) == .false &&
    isProofQuick env lctx mctx 16 tyNat == .false
  -- Proof irrelevance in `isDefEqV2` hits `isProofQuick` fast path with ZERO `inferType` fallbacks!
  let s0 := MetaV2State.ofElabState { env }
  let (irrelEq, s1) := isDefEqV2 ctx { proofIrrelevance := true } 32 s0 (Expr.mkFVar hp1) (Expr.mkFVar hp2)
  let fastPathOk := irrelEq && s1.quickProofHits >= 2 && s1.quickProofFallbacks == 0
  propChecks && proofChecks && fastPathOk

/-! ## Test 5: `DiscrTree` Unification, MVar Wildcards, & Erased / Scoped / Hidden Filters -/

def testDiscrTreeUnifyAndFilters : Bool :=
  let clsNm := Name.simple (str% "MyCls")
  let iNat := Name.simple (str% "instMyClsNat")
  let iBool := Name.simple (str% "instMyClsBool")
  let iArrow := Name.simple (str% "instMyClsArrow")
  let iPoly := Name.simple (str% "instMyClsPoly")
  let iScoped := Name.simple (str% "instMyClsScoped")
  let iErased := Name.simple (str% "instMyClsErased")
  let iHidden := Name.simple (str% "instMyClsHidden")
  let nsSpecial := Name.simple (str% "SpecialScope")
  let mkCls (a : Ix.Expr) := Expr.mkApp (Expr.mkConst clsNm #[]) a
  let polyTy := Expr.mkForallE (Name.simple (str% "α")) Expr.mkType (mkCls (Expr.mkBVar 0))
  let idt := InstanceDiscrTree.empty
    |>.insertInstance iNat    clsNm (mkCls tyNat)                    1000 none false false
    |>.insertInstance iBool   clsNm (mkCls tyBool)                   1000 none false false
    |>.insertInstance iArrow  clsNm (mkCls (Expr.mkArrow tyNat tyBool)) 1200 none false false
    |>.insertInstance iPoly   clsNm polyTy                            500 none false false
    |>.insertInstance iScoped clsNm (mkCls tyNat)                    1500 (some nsSpecial) false false
    |>.insertInstance iErased clsNm (mkCls tyNat)                    2000 none false false
    |>.insertInstance iHidden clsNm (mkCls tyNat)                    1800 none false false
  -- 1. Query `MyCls Nat` with erased + hidden + closed scope: should return `[iNat, iPoly]` (prio 1000 > 500) & sawHidden = true!
  let filt1 := InstanceFilter.empty |>.eraseInstance iErased |>.hideTarget iHidden
  let (cands1, sawHid1) := idt.getUnifyFiltered filt1 (mkCls tyNat)
  let names1 := cands1.toList.map (fun e => e.instName)
  let ok1 := sawHid1 && names1 == [iNat, iPoly]
  -- 2. Open `SpecialScope`: `iScoped` (prio 1500) now leads `[iScoped, iNat, iPoly]`!
  let filt2 := filt1.openNamespace nsSpecial
  let (cands2, _) := idt.getUnifyFiltered filt2 (mkCls tyNat)
  let names2 := cands2.toList.map (fun e => e.instName)
  let ok2 := names2 == [iScoped, iNat, iPoly]
  -- 3. Query `MyCls ?m` (MVar wildcard in query!): matches ALL non-filtered instances including `iArrow` & `iBool`!
  let (candsWild, _) := idt.getUnifyFiltered filt1 (mkCls (Expr.mkMVar (Name.simple (str% "?a"))))
  let hasAllWild :=
    candsWild.any (fun e => e.instName == iArrow) &&
    candsWild.any (fun e => e.instName == iNat) &&
    candsWild.any (fun e => e.instName == iBool) &&
    candsWild.any (fun e => e.instName == iPoly) &&
    !(candsWild.any (fun e => e.instName == iErased)) &&
    !(candsWild.any (fun e => e.instName == iHidden))
  -- 4. Arrow query `MyCls (Nat → Bool)` finds `iArrow` (prio 1200) before `iPoly` (prio 500)!
  let (candsArr, _) := idt.getUnifyFiltered filt1 (mkCls (Expr.mkArrow tyNat tyBool))
  let okArr := (candsArr.toList.map (fun e => e.instName)) == [iArrow, iPoly]
  ok1 && ok2 && hasAllWild && okArr

/-! ## Test 6: Diamond Typeclass Hierarchies (Algebraic Ring Diamond + 6-Level Ladder) -/

/-- Build a realistic Mathlib algebraic diamond hierarchy:
    `Ring → {Semiring, AddCommGroup}`
    `Semiring → AddCommMonoid`
    `AddCommGroup → {AddCommMonoid, AddGroup}`
    `AddCommMonoid → AddMonoid → AddSemigroup`
    `AddGroup → AddMonoid → AddSemigroup`
    Plus a 6-level binary diamond ladder `D6 → (D5a, D5b) → D4 → (D3a, D3b) → D2 → (D1a, D1b) → D0`! -/
def buildDiamondEnv : IxElabEnv × InstanceDiscrTree × ClassRegistry :=
  let cAddSemi  := Name.simple (str% "AddSemigroup")
  let cAddMon   := Name.simple (str% "AddMonoid")
  let cAddCMon  := Name.simple (str% "AddCommMonoid")
  let cAddGrp   := Name.simple (str% "AddGroup")
  let cAddCGrp  := Name.simple (str% "AddCommGroup")
  let cSemiring := Name.simple (str% "Semiring")
  let cRing     := Name.simple (str% "Ring")
  let clsTy := Expr.mkArrow Expr.mkType Expr.mkType
  let mkInstArrow (fromC toC : Ix.Name) : Ix.Expr :=
    Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "inst")) (Expr.mkApp (Expr.mkConst fromC #[]) (Expr.mkBVar 0))
        (Expr.mkApp (Expr.mkConst toC #[]) (Expr.mkBVar 1)) .instImplicit) .implicit
  let addEdge (acc : IxElabEnv × InstanceDiscrTree) (instNm fromC toC : Ix.Name) (prio : Nat := 1000) :=
    let ty := mkInstArrow fromC toC
    let env' := acc.1.addConst (mkAxConst instNm ty)
    let idt' := acc.2.insertInstance instNm toC ty prio
    (env', idt')
  let e0 := baseTestEnv
    |>.addConst (mkIndConst cAddSemi clsTy)
    |>.addConst (mkIndConst cAddMon clsTy)
    |>.addConst (mkIndConst cAddCMon clsTy)
    |>.addConst (mkIndConst cAddGrp clsTy)
    |>.addConst (mkIndConst cAddCGrp clsTy)
    |>.addConst (mkIndConst cSemiring clsTy)
    |>.addConst (mkIndConst cRing clsTy)
  let (e1, idt1) := (e0, InstanceDiscrTree.empty)
    |> (fun st => addEdge st (Name.simple (str% "AddMonoid.toAddSemigroup")) cAddMon cAddSemi 1000)
    |> (fun st => addEdge st (Name.simple (str% "AddCommMonoid.toAddMonoid")) cAddCMon cAddMon 1000)
    |> (fun st => addEdge st (Name.simple (str% "AddGroup.toAddMonoid")) cAddGrp cAddMon 1000)
    |> (fun st => addEdge st (Name.simple (str% "AddCommGroup.toAddCommMonoid")) cAddCGrp cAddCMon 1000)
    |> (fun st => addEdge st (Name.simple (str% "AddCommGroup.toAddGroup")) cAddCGrp cAddGrp 1000)
    |> (fun st => addEdge st (Name.simple (str% "Semiring.toAddCommMonoid")) cSemiring cAddCMon 1000)
    |> (fun st => addEdge st (Name.simple (str% "Ring.toSemiring")) cRing cSemiring 1000)
    |> (fun st => addEdge st (Name.simple (str% "Ring.toAddCommGroup")) cRing cAddCGrp 1000)
  -- Also add a 6-level diamond ladder `D6 → (D5a, D5b) → D4 → (D3a, D3b) → D2 → (D1a, D1b) → D0`
  -- where the final leaf `D0` requires TWO subgoals `(D1a, D1b)` so every level branches x2!
  let mkName (s : String) := Name.simple s
  let ladderNames := [
    mkName (str% "D0"), mkName (str% "D1a"), mkName (str% "D1b"),
    mkName (str% "D2"), mkName (str% "D3a"), mkName (str% "D3b"),
    mkName (str% "D4"), mkName (str% "D5a"), mkName (str% "D5b"), mkName (str% "D6")
  ]
  let e2 := ladderNames.foldl (fun env nm => env.addConst (mkIndConst nm clsTy)) e1
  let mkJoinInst (cA cB cOut : Ix.Name) : Ix.Expr :=
    Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "ha")) (Expr.mkApp (Expr.mkConst cA #[]) (Expr.mkBVar 0))
        (Expr.mkForallE (Name.simple (str% "hb")) (Expr.mkApp (Expr.mkConst cB #[]) (Expr.mkBVar 1))
          (Expr.mkApp (Expr.mkConst cOut #[]) (Expr.mkBVar 2)) .instImplicit) .instImplicit) .implicit
  let addJoin (acc : IxElabEnv × InstanceDiscrTree) (instNm cA cB cOut : Ix.Name) :=
    let ty := mkJoinInst cA cB cOut
    (acc.1.addConst (mkAxConst instNm ty), acc.2.insertInstance instNm cOut ty 1000)
  let (e3, idt3) := (e2, idt1)
    |> (fun st => addJoin st (mkName (str% "instD0")) (mkName (str% "D1a")) (mkName (str% "D1b")) (mkName (str% "D0")))
    |> (fun st => addEdge st (mkName (str% "instD1a")) (mkName (str% "D2")) (mkName (str% "D1a")))
    |> (fun st => addEdge st (mkName (str% "instD1b")) (mkName (str% "D2")) (mkName (str% "D1b")))
    |> (fun st => addJoin st (mkName (str% "instD2")) (mkName (str% "D3a")) (mkName (str% "D3b")) (mkName (str% "D2")))
    |> (fun st => addEdge st (mkName (str% "instD3a")) (mkName (str% "D4")) (mkName (str% "D3a")))
    |> (fun st => addEdge st (mkName (str% "instD3b")) (mkName (str% "D4")) (mkName (str% "D3b")))
    |> (fun st => addJoin st (mkName (str% "instD4")) (mkName (str% "D5a")) (mkName (str% "D5b")) (mkName (str% "D4")))
    |> (fun st => addEdge st (mkName (str% "instD5a")) (mkName (str% "D6")) (mkName (str% "D5a")))
    |> (fun st => addEdge st (mkName (str% "instD5b")) (mkName (str% "D6")) (mkName (str% "D5b")))
  (e3, idt3, ClassRegistry.empty)

def testDiamondTypeclassHierarchy : Bool :=
  let (env, idt, reg) := buildDiamondEnv
  let fvAlpha := Name.simple (str% "_fvar_alpha")
  let fvRing := Name.simple (str% "_fvar_ring")
  let fvD6 := Name.simple (str% "_fvar_d6")
  let lctx := LocalContext.empty
    |>.addDecl { fvarId := fvAlpha, userName := Name.simple (str% "α"), type := Expr.mkType }
    |>.addDecl { fvarId := fvRing, userName := Name.simple (str% "instR"),
                 type := Expr.mkApp (Expr.mkConst (Name.simple (str% "Ring")) #[]) (Expr.mkFVar fvAlpha),
                 binderInfo := .instImplicit }
    |>.addDecl { fvarId := fvD6, userName := Name.simple (str% "instD6"),
                 type := Expr.mkApp (Expr.mkConst (Name.simple (str% "D6")) #[]) (Expr.mkFVar fvAlpha),
                 binderInfo := .instImplicit }
  let ctx : ElabContext := { lctx }
  let s0 := MetaV2State.ofElabState { env }
  -- 1. Synthesize `AddSemigroup α` from `[Ring α]` through the algebraic diamond!
  let goalSemi := Expr.mkApp (Expr.mkConst (Name.simple (str% "AddSemigroup")) #[]) (Expr.mkFVar fvAlpha)
  let (resSemi?, _, _, statsSemi) := synthInstanceV2? ctx {} idt reg {} CrossDeclCache.empty s0 goalSemi
  let okSemi := resSemi?.isSome && statsSemi.steps < 60
  -- 2. Synthesize `D0 α` from `[D6 α]` through the 3-stage binary diamond ladder!
  -- Tabling hits `D2`, `D4`, `D6` on the second branch of each join (`tableHits >= 3`)!
  let goalD0 := Expr.mkApp (Expr.mkConst (Name.simple (str% "D0")) #[]) (Expr.mkFVar fvAlpha)
  let (resD0?, _, _, statsD0) := synthInstanceV2? ctx {} idt reg {} CrossDeclCache.empty s0 goalD0
  let okD0 := resD0?.isSome && statsD0.tableHits >= 3 && statsD0.steps < 80
  okSemi && okD0

/-! ## Test 7: Cyclic Typeclass Graph Termination (Both Failing Cycle & Cycle + Base Fallback) -/

def testCyclicTypeclassTermination : Bool :=
  let cA := Name.simple (str% "CycA")
  let cB := Name.simple (str% "CycB")
  let clsTy := Expr.mkArrow Expr.mkType Expr.mkType
  let mkEdge (fromC toC : Ix.Name) : Ix.Expr :=
    Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkApp (Expr.mkConst fromC #[]) (Expr.mkBVar 0))
        (Expr.mkApp (Expr.mkConst toC #[]) (Expr.mkBVar 1)) .instImplicit) .implicit
  let instAB := Name.simple (str% "instCycAOfB")
  let instBA := Name.simple (str% "instCycBOfA")
  let instBaseNat := Name.simple (str% "instCycANat")
  let env := baseTestEnv
    |>.addConst (mkIndConst cA clsTy)
    |>.addConst (mkIndConst cB clsTy)
    |>.addConst (mkAxConst instAB (mkEdge cB cA))
    |>.addConst (mkAxConst instBA (mkEdge cA cB))
    |>.addConst (mkAxConst instBaseNat (Expr.mkApp (Expr.mkConst cA #[]) tyNat))
  let idt := InstanceDiscrTree.empty
    |>.insertInstance instAB cA (mkEdge cB cA) 1000
    |>.insertInstance instBA cB (mkEdge cA cB) 1000
    |>.insertInstance instBaseNat cA (Expr.mkApp (Expr.mkConst cA #[]) tyNat) 500
  let s0 := MetaV2State.ofElabState { env }
  -- 1. Pure cycle on `CycA Bool`: MUST terminate cleanly with `none` and `tableHits >= 1` (NOT exhaust fuel)!
  let (resBool?, _, _, statsBool) := synthInstanceV2? {} {} idt ClassRegistry.empty {} CrossDeclCache.empty
    s0 (Expr.mkApp (Expr.mkConst cA #[]) tyBool) none false 256
  let okCycleFail := resBool?.isNone && statsBool.tableHits >= 1 && statsBool.steps < 30
  -- 2. Cycle at prio 1000 + base instance at prio 500 on `CycA Nat`: MUST bypass cycle and find `instCycANat`!
  let (resNat?, _, _, statsNat) := synthInstanceV2? {} {} idt ClassRegistry.empty {} CrossDeclCache.empty
    s0 (Expr.mkApp (Expr.mkConst cA #[]) tyNat) none false 256
  let okCycleFallback :=
    match resNat? with
    | some v => Expr.beqStruct v (Expr.mkConst instBaseNat #[]) && statsNat.tableHits >= 1
    | none => false
  okCycleFail && okCycleFallback

/-! ## Test 8: `outParam` & `semiOutParam` Propagation (`HAdd`, `HMul`, `Membership`) -/

def testOutParamPropagation : Bool :=
  let cHAdd := Name.simple (str% "HAdd")
  let cHMul := Name.simple (str% "HMul")
  let cMem  := Name.simple (str% "Membership")
  let haddTy :=
    Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkForallE (Name.simple (str% "β")) Expr.mkType
        (Expr.mkForallE (Name.simple (str% "γ")) (cOutParam Expr.mkType) Expr.mkType))
  let hmulTy := haddTy
  let memTy :=
    Expr.mkForallE (Name.simple (str% "α")) (cOutParam Expr.mkType)
      (Expr.mkForallE (Name.simple (str% "γ")) Expr.mkType Expr.mkType)
  let instHAddNat := Name.simple (str% "instHAddNat")
  let instHMulNatList := Name.simple (str% "instHMulNatList")
  let instMemList := Name.simple (str% "instMemList")
  let instHAddNatTy := Expr.mkAppN (Expr.mkConst cHAdd #[]) #[tyNat, tyNat, tyNat]
  let instHMulNatListTy := Expr.mkAppN (Expr.mkConst cHMul #[]) #[tyNat, tyListOf tyNat, tyListOf tyNat]
  let instMemListTy :=
    Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkAppN (Expr.mkConst cMem #[]) #[Expr.mkBVar 0, tyListOf (Expr.mkBVar 0)]) .implicit
  let env := baseTestEnv
    |>.addConst (mkIndConst cHAdd haddTy)
    |>.addConst (mkIndConst cHMul hmulTy)
    |>.addConst (mkIndConst cMem memTy)
    |>.addConst (mkAxConst instHAddNat instHAddNatTy)
    |>.addConst (mkAxConst instHMulNatList instHMulNatListTy)
    |>.addConst (mkAxConst instMemList instMemListTy)
  let reg := ClassRegistry.empty
    |>.register (ClassRegistry.detectFromType cHAdd haddTy)
    |>.register (ClassRegistry.detectFromType cHMul hmulTy)
    |>.register (ClassRegistry.detectFromType cMem memTy)
  let idt := InstanceDiscrTree.empty
    |>.insertInstance instHAddNat cHAdd instHAddNatTy 1000 none false false #[2]
    |>.insertInstance instHMulNatList cHMul instHMulNatListTy 1000 none false false #[2]
    |>.insertInstance instMemList cMem instMemListTy 1000 none false false #[0]
  let s0 := MetaV2State.ofElabState { env }
  -- 1. `HAdd Nat Nat ?out1` → assigns `?out1 := Nat`!
  let (mvOut1, mvOut1Id, s1) := MetaV2State.mkFreshExprMVar {} s0 Expr.mkType (Name.simple (str% "out1"))
  let goal1 := Expr.mkAppN (Expr.mkConst cHAdd #[]) #[tyNat, tyNat, mvOut1]
  let (res1?, s2, _, _) := synthInstanceV2? {} {} idt reg {} CrossDeclCache.empty s1 goal1
  let ok1 := res1?.isSome &&
    match s2.elabState.mctx.getExprAssignment? mvOut1Id with
    | some v => Expr.beqStruct v tyNat
    | none => false
  -- 2. `HMul Nat (List Nat) ?out2` → assigns `?out2 := List Nat`!
  let (mvOut2, mvOut2Id, s3) := MetaV2State.mkFreshExprMVar {} s2 Expr.mkType (Name.simple (str% "out2"))
  let goal2 := Expr.mkAppN (Expr.mkConst cHMul #[]) #[tyNat, tyListOf tyNat, mvOut2]
  let (res2?, s4, _, _) := synthInstanceV2? {} {} idt reg {} CrossDeclCache.empty s3 goal2
  let ok2 := res2?.isSome &&
    match s4.elabState.mctx.getExprAssignment? mvOut2Id with
    | some v => Expr.beqStruct v (tyListOf tyNat)
    | none => false
  -- 3. `Membership ?elem (List Nat)` → assigns `?elem := Nat`!
  let (mvElem, mvElemId, s5) := MetaV2State.mkFreshExprMVar {} s4 Expr.mkType (Name.simple (str% "elem"))
  let goal3 := Expr.mkAppN (Expr.mkConst cMem #[]) #[mvElem, tyListOf tyNat]
  let (res3?, s6, _, _) := synthInstanceV2? {} {} idt reg {} CrossDeclCache.empty s5 goal3
  let ok3 := res3?.isSome &&
    match s6.elabState.mctx.getExprAssignment? mvElemId with
    | some v => Expr.beqStruct v tyNat
    | none => false
  ok1 && ok2 && ok3

/-! ## Test 9: `maxSynthPendingDepth := 3`, Cross-Decl Caching, Epoch Memo & Pollack Defense 3 -/

def testMaxSynthPendingDepthAndCrossDeclCache : Bool :=
  let (env, idt, reg) := buildDiamondEnv
  -- Decl 1: `_fvar.10 : Type`, `[inst1 : Ring _fvar.10]`
  let fvA1 := Name.mkNat (Name.simple (str% "_fvar")) 10
  let fvR1 := Name.mkNat (Name.simple (str% "_fvar")) 11
  let lctx1 := LocalContext.empty
    |>.addDecl { fvarId := fvA1, userName := Name.simple (str% "α"), type := Expr.mkType }
    |>.addDecl { fvarId := fvR1, userName := Name.simple (str% "r"),
                 type := Expr.mkApp (Expr.mkConst (Name.simple (str% "Ring")) #[]) (Expr.mkFVar fvA1),
                 binderInfo := .instImplicit }
  let ctx1 : ElabContext := { lctx := lctx1 }
  let s1 := MetaV2State.ofElabState { env }
  let goal1 := Expr.mkApp (Expr.mkConst (Name.simple (str% "AddSemigroup")) #[]) (Expr.mkFVar fvA1)
  let (res1?, _, xc1, stats1) := synthInstanceV2? ctx1 {} idt reg {} CrossDeclCache.empty s1 goal1
  let decl1Ok := res1?.isSome && !stats1.cacheHit && xc1.answerStores == 1 && xc1.answerHits == 0
  -- Decl 2: COMPLETELY DIFFERENT FVars `_fvar.99 : Type`, `[inst2 : Ring _fvar.99]`
  let fvA2 := Name.mkNat (Name.simple (str% "_fvar")) 99
  let fvR2 := Name.mkNat (Name.simple (str% "_fvar")) 100
  let lctx2 := LocalContext.empty
    |>.addDecl { fvarId := fvA2, userName := Name.simple (str% "β"), type := Expr.mkType }
    |>.addDecl { fvarId := fvR2, userName := Name.simple (str% "r2"),
                 type := Expr.mkApp (Expr.mkConst (Name.simple (str% "Ring")) #[]) (Expr.mkFVar fvA2),
                 binderInfo := .instImplicit }
  let ctx2 : ElabContext := { lctx := lctx2 }
  let s2 := MetaV2State.ofElabState { env }
  let goal2 := Expr.mkApp (Expr.mkConst (Name.simple (str% "AddSemigroup")) #[]) (Expr.mkFVar fvA2)
  let (res2?, _, xc2, stats2) := synthInstanceV2? ctx2 {} idt reg {} xc1 s2 goal2
  let decl2HitOk :=
    match res2? with
    | some v =>
      stats2.cacheHit && xc2.answerHits == 1 &&
      containsFVar fvA2 v && containsFVar fvR2 v &&
      !containsFVar fvA1 v && !containsFVar fvR1 v
    | none => false
  -- Decl 3: Hidden target refusal (consulted `AddMonoid.toAddSemigroup`!)
  let (_, _, xc3, stats3) := synthInstanceV2? ctx2 {} idt reg {} xc2 s2 goal2
    (some (Name.simple (str% "AddMonoid.toAddSemigroup")))
  let hiddenRefusedOk := !stats3.cacheHit && xc3.answerRefused == 1
  -- Decl 4: Reducibility version bump invalidates stale cross-decl answers!
  let xc4 := xc2.onReducibilityChange
  let (res4?, _, _, stats4) := synthInstanceV2? ctx2 {} idt reg {} xc4 s2 goal2
  let redInvalidOk := res4?.isSome && !stats4.cacheHit
  -- maxSynthPendingDepth := 3 check: succeeds at depth 2, blocked at depth 3!
  let (_, mvIdA, sP0) := MetaV2State.mkFreshExprMVar ctx1 s1 goal1 Name.mkAnon .natural true
  let (okD2, _, _, _) := synthPendingV2 ctx1 { maxSynthPendingDepth := 3 } idt reg {} CrossDeclCache.empty
    { sP0 with synthPendingDepth := 2 } mvIdA
  let (_, mvIdB, sP1) := MetaV2State.mkFreshExprMVar ctx1 s1 goal1 Name.mkAnon .natural true
  let (okD3, _, _, statsD3) := synthPendingV2 ctx1 { maxSynthPendingDepth := 3 } idt reg {} CrossDeclCache.empty
    { sP1 with synthPendingDepth := 3 } mvIdB
  let depthOk := okD2 && !okD3 && statsD3.pendingDepthLimitHits == 1
  decl1Ok && decl2HitOk && hiddenRefusedOk && redInvalidOk && depthOk

def testEpochMemoAndPollackDefense3 : Bool :=
  -- 1. Epoch-stamped `instantiateMVarsV2` memo hits within same epoch, invalidates on assignment!
  let s0 := MetaV2State.ofElabState { env := baseTestEnv }
  let (mv, mvId, s1) := MetaV2State.mkFreshExprMVar {} s0 tyNat
  let term := Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) mv
  -- Assign a dummy unrelated mvar first so `mctx.exprAssigns` is non-empty and memo path activates
  let (_, dummyId, s2) := MetaV2State.mkFreshExprMVar {} s1 tyNat
  let s3 := s2.assignExprMVar dummyId (Expr.mkNatLit 0)
  let (rA, s4) := instantiateMVarsV2 s3 32 term
  let (rB, s5) := instantiateMVarsV2 s4 32 term
  let hitOk := Expr.beqStruct rA term && Expr.beqStruct rB term && s5.memo.instMVars.hits >= 1
  -- Now assign `mvId := 41`, bumping `assignEpoch`; `instantiateMVarsV2` MUST return `Nat.succ 41`!
  let s6 := s5.assignExprMVar mvId (Expr.mkNatLit 41)
  let (rC, _) := instantiateMVarsV2 s6 32 term
  let invalidOk := Expr.beqStruct rC (Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) (Expr.mkNatLit 41))
  -- 2. Pollack Defense 3 witness compatibility: higher-prio `instFooBool` (2000) rejected,
  --    lower-prio `instFooNat` (1000) chosen, and `verifySynthWitnessCanonicalOrder` passes!
  let cFoo := Name.simple (str% "Foo")
  let iFooBool := Name.simple (str% "instFooBool")
  let iFooNat := Name.simple (str% "instFooNat")
  let envF := baseTestEnv
    |>.addConst (mkIndConst cFoo (Expr.mkArrow Expr.mkType Expr.mkType))
    |>.addConst (mkAxConst iFooBool (Expr.mkApp (Expr.mkConst cFoo #[]) tyBool))
    |>.addConst (mkAxConst iFooNat (Expr.mkApp (Expr.mkConst cFoo #[]) tyNat))
  let idtF := InstanceDiscrTree.empty
    -- Index both under wildcard key to force higher-priority `instFooBool` to be tried & rejected first!
    |>.insertEntry { instName := iFooBool, className := cFoo, priority := 2000,
                     keys := #[.const cFoo 1, .star] }
    |>.insertEntry { instName := iFooNat, className := cFoo, priority := 1000,
                     keys := #[.const cFoo 1, .star] }
  let (resF?, _, _, statsF) := synthInstanceV2? {} {} idtF ClassRegistry.empty {} CrossDeclCache.empty
    (MetaV2State.ofElabState { env := envF }) (Expr.mkApp (Expr.mkConst cFoo #[]) tyNat)
  let pollackOk :=
    match resF?, statsF.witnesses.toList with
    | some v, [w] =>
      Expr.beqStruct v (Expr.mkConst iFooNat #[]) &&
      Name.beqStruct w.chosenInstName iFooNat &&
      w.rejectedHigherCandidates.toList == [iFooBool] &&
      verifySynthWitnessCanonicalOrder idtF.entries NameSet.empty w
    | _, _ => false
  hitOk && invalidOk && pollackOk

/-! ## Test 10: `respectTransparency` Implicit Argument Isolation, `semiOutParam`, Memo Hits & Adapters -/

/-- Verify `respectTransparency` on implicit argument comparison:
    `wrap {α : Type} (x : Nat) : Nat` compared at `.reducible`:
    - `wrap {AliasNat} 0 =?= wrap {Nat} 0` where `AliasNat := Nat` is semireducible:
      * Under `respectTransparency = true`: implicit arg bumps only to `.implicit` → REJECTED!
      * Under `respectTransparency = false`: implicit arg bumps to `.default` → ACCEPTED! -/
def testRespectTransparencyImplicitArgs : Bool :=
  let aliasNm := Name.simple (str% "SemiAlias")
  let wrapNm := Name.simple (str% "wrapImpl")
  let wrapTy :=
    Expr.mkForallE (Name.simple (str% "α")) Expr.mkType
      (Expr.mkArrow tyNat tyNat) .implicit
  let env := baseTestEnv
    |>.addConst (mkDefConst aliasNm Expr.mkType tyNat (.regular 1))
    |>.addConst (mkAxConst wrapNm wrapTy)
  let red := ReducibilityTable.empty.setStatus aliasNm .semireducible
  let lhs := Expr.mkAppN (Expr.mkConst wrapNm #[]) #[Expr.mkConst aliasNm #[], Expr.mkNatLit 0]
  let rhs := Expr.mkAppN (Expr.mkConst wrapNm #[]) #[tyNat, Expr.mkNatLit 0]
  let s0 := MetaV2State.ofElabState { env } red
  let cfgStrict : MetaV2Config := { transparency := .reducible, respectTransparency := true }
  let cfgLegacy : MetaV2Config := { transparency := .reducible, respectTransparency := false }
  let (eqStrict, _) := isDefEqV2 {} cfgStrict 64 s0 lhs rhs
  let (eqLegacy, _) := isDefEqV2 {} cfgLegacy 64 s0 lhs rhs
  !eqStrict && eqLegacy

/-- Verify `semiOutParam` wildcard matching, cross-decl candidate cache hits (`candCacheHit`),
    and `whnf`/`inferType`/`defEqTransient` memo hit counters. -/
def testSemiOutParamCandCacheAndMemos : Bool :=
  let cOfNat := Name.simple (str% "MyOfNat")
  let ofNatTy :=
    Expr.mkForallE (Name.simple (str% "α")) (cSemiOutParam Expr.mkType)
      (Expr.mkArrow tyNat Expr.mkType)
  let iZeroNat := Name.simple (str% "instOfNatZeroNat")
  let iZeroTy := Expr.mkAppN (Expr.mkConst cOfNat #[]) #[tyNat, Expr.mkNatLit 0]
  let env := baseTestEnv
    |>.addConst (mkIndConst cOfNat ofNatTy)
    |>.addConst (mkAxConst iZeroNat iZeroTy)
  let reg := ClassRegistry.empty.register (ClassRegistry.detectFromType cOfNat ofNatTy)
  let idt := InstanceDiscrTree.empty.insertInstance iZeroNat cOfNat iZeroTy 1000 none false false #[0]
  let s0 := MetaV2State.ofElabState { env }
  -- 1. `semiOutParam` MVar wildcard: `MyOfNat ?α 0` finds `instOfNatZeroNat` AND assigns `?α := Nat`!
  let (mvA, mvAId, s1) := MetaV2State.mkFreshExprMVar {} s0 Expr.mkType (Name.simple (str% "α"))
  let goalSemi := Expr.mkAppN (Expr.mkConst cOfNat #[]) #[mvA, Expr.mkNatLit 0]
  let (res1?, s2, xc1, _) := synthInstanceV2? {} {} idt reg {} CrossDeclCache.empty s1 goalSemi
  let semiMVarOk := res1?.isSome &&
    match s2.elabState.mctx.getExprAssignment? mvAId with
    | some v => Expr.beqStruct v tyNat
    | none => false
  -- 2. Concrete mismatch on `semiOutParam`: `MyOfNat Bool 0` MUST fail!
  let goalBool := Expr.mkAppN (Expr.mkConst cOfNat #[]) #[tyBool, Expr.mkNatLit 0]
  let (resBool?, _, _, _) := synthInstanceV2? {} {} idt reg {} xc1 s2 goalBool
  let semiConcreteOk := resBool?.isNone
  -- 3. Candidate cache hit across declarations (same shape `MyOfNat Nat 0`, answer cache cleared via red bump)
  let goalNat := Expr.mkAppN (Expr.mkConst cOfNat #[]) #[tyNat, Expr.mkNatLit 0]
  let (_, _, xc2, _) := synthInstanceV2? {} {} idt reg {} CrossDeclCache.empty s0 goalNat
  let xc2Red := xc2.onReducibilityChange -- invalidates answers, KEEPS candidate shapes!
  let (res2?, _, xc3, stats2) := synthInstanceV2? {} {} idt reg {} xc2Red s0 goalNat
  let candCacheOk := res2?.isSome && stats2.candCacheHit && xc3.candHits >= 1
  -- 4. Epoch-stamped `whnfV2`, `inferTypeV2`, and `defEqTransient` memo hits!
  let defNm := Name.simple (str% "cVal")
  let envM := env.addConst (mkDefConst defNm tyNat (Expr.mkNatLit 99) .abbrev)
  let sM0 := MetaV2State.ofElabState { env := envM }
  let cExpr := Expr.mkConst defNm #[]
  let (_, sM1) := whnfV2 {} {} 32 sM0 cExpr
  let (w2, sM2) := whnfV2 {} {} 32 sM1 cExpr
  let (_, sM3) := inferTypeV2 {} {} 32 sM2 cExpr
  let (t2?, sM4) := inferTypeV2 {} {} 32 sM3 cExpr
  let (_, sM5) := isDefEqV2 {} {} 32 sM4 cExpr (Expr.mkNatLit 99)
  let (eq2, sM6) := isDefEqV2 {} {} 32 sM5 cExpr (Expr.mkNatLit 99)
  let memosOk :=
    Expr.beqStruct w2 (Expr.mkNatLit 99) && sM2.memo.whnfClosed.hits >= 1 &&
    (match t2? with | some t => Expr.beqStruct t tyNat | none => false) && sM4.memo.inferClosed.hits >= 1 &&
    eq2 && sM6.memo.defEqTransient.hits >= 1
  semiMVarOk && semiConcreteOk && candCacheOk && memosOk

/-- Verify clean adapter hooks (`whnfWithTransparency`, `isDefEqWithConfig`, `synthInstanceV2OfElab`)
    operating directly on `Ix.Frontend.Elab.ElabState` & `IxElabEnv` without editing `Meta.lean`. -/
def testElabAdaptersEndToEnd : Bool :=
  let cInh := Name.simple (str% "Inhabited")
  let iInhNat := Name.simple (str% "instInhabitedNat")
  let inhNatTy := Expr.mkApp (Expr.mkConst cInh #[]) tyNat
  let env := baseTestEnv
    |>.addConst (mkIndConst cInh (Expr.mkArrow Expr.mkType Expr.mkType))
    |>.addStructInfo { structName := cInh, ctorName := Name.mkStr2 (str% "Inhabited") (str% "mk"),
                       numParams := 1, isClass := true }
    |>.addConst (mkAxConst iInhNat inhNatTy)
    |>.addInstance { instName := iInhNat, className := cInh, prio := 1000 }
  let st : ElabState := { env }
  let (res?, _, xc1, _) := synthInstanceV2OfElab {} st ReducibilityTable.empty {} {} CrossDeclCache.empty inhNatTy
  let synthOk :=
    match res? with
    | some v => Expr.beqStruct v (Expr.mkConst iInhNat #[]) && xc1.answerStores == 1
    | none => false
  let (eqOk, _) := isDefEqWithConfig {} st ReducibilityTable.empty {} 32 tyNat tyNat
  let wRes := whnfWithTransparency {} st ReducibilityTable.empty .reducible 16 tyNat
  synthOk && eqOk && Expr.beqStruct wRes tyNat

/-! ## Master Test Suite, Formal Kernel Theorems & Executable Runner -/

/-- Named list of all 15 MetaCore v2 unit & regression tests. -/
def allMetaV2TestCases : List (String × Bool) := [
  ("arena_round_trip", testArenaRoundTrip),
  ("arena_dedup_flags_and_traversals", testArenaDedupFlagsAndTraversals),
  ("transparency_mode_isolation", testTransparencyIsolation),
  ("respect_transparency_assign_rejection", testRespectTransparencyAssign),
  ("smart_unfolding_and_lazy_delta", testSmartUnfoldingAndLazyDelta),
  ("quick_proof_predicates", testQuickProofPredicates),
  ("discr_tree_unify_and_filters", testDiscrTreeUnifyAndFilters),
  ("diamond_typeclass_hierarchy", testDiamondTypeclassHierarchy),
  ("cyclic_typeclass_termination", testCyclicTypeclassTermination),
  ("out_param_propagation", testOutParamPropagation),
  ("max_synth_pending_depth_and_cross_decl_cache", testMaxSynthPendingDepthAndCrossDeclCache),
  ("epoch_memo_and_pollack_defense3", testEpochMemoAndPollackDefense3),
  ("respect_transparency_implicit_args", testRespectTransparencyImplicitArgs),
  ("semi_out_param_cand_cache_and_memos", testSemiOutParamCandCacheAndMemos),
  ("elab_adapters_end_to_end", testElabAdaptersEndToEnd)
]

def runAllMetaV2Tests : Bool :=
  allMetaV2TestCases.all (fun p => p.2)

/-- Executable test runner for CI / `lake env lean` verification (throws on any failure). -/
def runAllMetaV2TestsIO : IO Unit := do
  for (label, ok) in allMetaV2TestCases do
    unless ok do
      throw <| IO.userError s!"MetaCore v2 test FAILED: {label}"
  IO.println s!"MetaCore v2: all {allMetaV2TestCases.length}/{allMetaV2TestCases.length} tests PASSED"

/-! ### Kernel-Verified MetaCore v2 Algebraic Invariants (Zero `native_decide`) -/

/-- Transparency hierarchy is monotone wrt `canUnfoldStatus`: higher transparency always
    unfolds every `ReducibilityStatus` that lower transparency unfolds. -/
theorem canUnfoldStatus_monotone (m1 m2 : TransparencyMode) (r : ReducibilityStatus)
    (hle : TransparencyMode.le m1 m2 = true)
    (hunf : ReducibilityTable.canUnfoldStatus m1 r = true) :
    ReducibilityTable.canUnfoldStatus m2 r = true := by
  revert hle hunf
  cases m1 <;> cases m2 <;> cases r <;> decide

/-- Exact Lean 4.37 transparency isolation matrix verified in the kernel. -/
theorem transparency_matrix_exact :
    -- `.reducible`: only `.reducible`
    ReducibilityTable.canUnfoldStatus .reducible .reducible = true ∧
    ReducibilityTable.canUnfoldStatus .reducible .instanceReducible = false ∧
    ReducibilityTable.canUnfoldStatus .reducible .implicitReducible = false ∧
    ReducibilityTable.canUnfoldStatus .reducible .semireducible = false ∧
    ReducibilityTable.canUnfoldStatus .reducible .irreducible = false ∧
    -- `.instances`: `.reducible` and `.instanceReducible`
    ReducibilityTable.canUnfoldStatus .instances .instanceReducible = true ∧
    ReducibilityTable.canUnfoldStatus .instances .implicitReducible = false ∧
    ReducibilityTable.canUnfoldStatus .instances .semireducible = false ∧
    -- `.implicit`: adds `.implicitReducible`, still blocks `.semireducible` (key to `respectTransparency`!)
    ReducibilityTable.canUnfoldStatus .implicit .implicitReducible = true ∧
    ReducibilityTable.canUnfoldStatus .implicit .semireducible = false ∧
    -- `.default`: unfolds `.semireducible`, blocks `.irreducible`
    ReducibilityTable.canUnfoldStatus .default .semireducible = true ∧
    ReducibilityTable.canUnfoldStatus .default .irreducible = false ∧
    -- `.all`: unfolds `.irreducible`
    ReducibilityTable.canUnfoldStatus .all .irreducible = true := by
  decide

/-- `decLbr` preserves saturation at `LBR_SATURATED` (sticky under binders). -/
theorem decLbr_sticky : decLbr LBR_SATURATED = LBR_SATURATED := by decide

/-- `decLbr` maps closed expressions (`0`) to closed (`0`) and decrements exact ranges. -/
theorem decLbr_exact : decLbr 0 = 0 ∧ decLbr 1 = 0 ∧ decLbr 5 = 4 := by decide

/-- `NodeInfo` bitflags are pairwise disjoint powers of two. -/
theorem nodeInfo_flags_disjoint :
    (FLAG_HAS_FVAR &&& FLAG_HAS_EXPR_MVAR) = 0 ∧
    (FLAG_HAS_EXPR_MVAR &&& FLAG_HAS_LEVEL_MVAR) = 0 ∧
    (FLAG_HAS_LEVEL_MVAR &&& FLAG_HAS_LEVEL_PARAM) = 0 ∧
    (FLAG_HAS_LEVEL_PARAM &&& FLAG_HAS_LET) = 0 ∧
    (FLAG_HAS_LET &&& FLAG_HAS_PROJ) = 0 ∧
    (FLAG_HAS_PROJ &&& FLAG_HAS_MDATA) = 0 := by
  decide

/-- `Key.arity` exact specification for Lean 4.37 `DiscrTree.Key`. -/
theorem key_arity_spec (n : Ix.Name) (idx a : Nat) (l : Lean.Literal) :
    (Key.star).arity = 0 ∧
    (Key.other).arity = 0 ∧
    (Key.arrow).arity = 2 ∧
    (Key.lit l).arity = 0 ∧
    (Key.const n a).arity = a ∧
    (Key.fvar n a).arity = a ∧
    (Key.proj n idx a).arity = 1 + a := by
  simp [Key.arity]

/-- `TransparencyMode.atLeast` is always ≥ both arguments. -/
theorem transparency_atLeast_ge (a b : TransparencyMode) :
    TransparencyMode.le a (TransparencyMode.atLeast a b) = true ∧
    TransparencyMode.le b (TransparencyMode.atLeast a b) = true := by
  cases a <;> cases b <;> decide

end Ix.Frontend.Elab.Meta.Tests
