import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Certificate
import IxCC.Own.Plain.Proof.Owned.DeepSimulation
import IxCC.Own.Plain.Proof.Certificate
import IxCC.Own.Plain.Proof.Auto
import IxCC.Own.Plain.Proof.NoRcEval
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Recheck.Rc.RawReplay
import IxCC.Recheck.OptReplayCore
import IxCC.Recheck.Proof.DefAssertsNoRc
import IxCCTests.GuardRunner

/-! # Ownership Contracts (O1), Deep Uniqueness & Semantic `@[no_rc]` Tests (O2, A1–A4)

Verifies:
1. Axiom fences for O1 (`checkContractOwnedFull_export_{refines,reclaims}`, `writtenHonoured_spec`,
   `admitContractHonoured_*`) and O2 (`DeepUniqVal.{alloc,reuse,reset_field_after_drop}`,
   `deepUniq_dropAll_pureFree`, `deepUniq_leaf_freeOne`, `checkSemanticNoRc_sound`).
2. **A1**: `@[no_rc]` linear state-machine loop (`step (@unique s) (@unique m) : @unique State`)
   certified by `checkDeepOwnedHonoured` + `checkSemanticNoRc` (0 `inc`, 0 dynamic `reset`/`reuse`,
   static deep drops, 100% heap reclamation under `Own.Plain.evalCall`).
3. **A2**: Written `@borrowed` and `@unique` contracts honoured by `Live` and admitted by
   `Certificate.admitContractHonoured` (including heap readers and in-place updaters).
4. **A3**: Recursive list reversal and recursive binary-tree update promoted from 0% static-unique
   (`liveMapFull`) to 100% static-unique `reset`/`reuse` (`liveMapDeep` + `checkDeepOwned` +
   `checkSemanticNoRc`) with 100% heap reclamation on drop.
5. **A4**: Mutation controls rejecting unhonoured written contracts (DO-25 diagnostics), non-`dun`
   drops under `@[no_rc]`, aliased `ctor` forging `dun`, dynamic `reset`/`inc` in `@[no_rc]`,
   double-free, use-after-free, and forged static `reset uniq=true`. -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.ContractTests

open IxCC IxCC.Own.Plain

/-! ## Axiom fences (O1 + O2) -/

/-- info: 'IxCC.Own.Plain.checkContractOwnedFull_export_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkContractOwnedFull_export_refines

/-- info: 'IxCC.Own.Plain.checkContractOwnedFull_export_reclaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkContractOwnedFull_export_reclaims

/-- info: 'IxCC.Own.Plain.writtenHonoured_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.writtenHonoured_spec

/-- info: 'IxCC.Own.Plain.checkContractOwnedHonoured_export_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkContractOwnedHonoured_export_refines

/-- info: 'IxCC.Own.Plain.checkContractOwnedHonoured_export_reclaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkContractOwnedHonoured_export_reclaims

/-- info: 'IxCC.Own.Plain.Certificate.admitContractHonoured_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admitContractHonoured_ok

/-- info: 'IxCC.Own.Plain.Certificate.admitContractHonoured_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.Certificate.admitContractHonoured_parts

/-- info: 'IxCC.Own.Plain.DeepUniqVal.alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.DeepUniqVal.alloc

/-- info: 'IxCC.Own.Plain.DeepUniqVal.reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.DeepUniqVal.reuse

/-- info: 'IxCC.Own.Plain.DeepUniqVal.reset_field_after_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.DeepUniqVal.reset_field_after_drop

/-- info: 'IxCC.Own.Plain.deepUniq_dropAll_pureFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.deepUniq_dropAll_pureFree

/-- info: 'IxCC.Own.Plain.deepUniq_leaf_freeOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.deepUniq_leaf_freeOne

/-- info: 'IxCC.Own.Plain.checkSemanticNoRc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkSemanticNoRc_sound

/-- info: 'IxCC.Own.Plain.checkDeepOwned_export_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkDeepOwned_export_refines

/-- info: 'IxCC.Own.Plain.checkDeepOwned_export_reclaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkDeepOwned_export_reclaims

/-- info: 'IxCC.Own.Plain.checkDeepOwnedHonoured_export_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkDeepOwnedHonoured_export_refines

/-- info: 'IxCC.Own.Plain.checkDeepOwnedHonoured_export_reclaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkDeepOwnedHonoured_export_reclaims

/-! ## Helpers for counting static vs dynamic resets/reuses and verifying reclamation -/

mutual
private def countResetStats : Code → Nat × Nat × Nat × Nat × Nat
  | .act (.inc _ _) k =>
    let (incs, rDyn, rU, uDyn, uU) := countResetStats k
    (incs + 1, rDyn, rU, uDyn, uU)
  | .act (.dec _) k | .bind _ _ k | .dropSlot _ k | .ensureUnique _ _ k => countResetStats k
  | .reset _ _ _ _ u k =>
    let (incs, rDyn, rU, uDyn, uU) := countResetStats k
    if u then (incs, rDyn, rU + 1, uDyn, uU) else (incs, rDyn + 1, rU, uDyn, uU)
  | .reuse _ _ _ _ u k =>
    let (incs, rDyn, rU, uDyn, uU) := countResetStats k
    if u then (incs, rDyn, rU, uDyn, uU + 1) else (incs, rDyn, rU, uDyn + 1, uU)
  | .jp _ _ _ _ b k =>
    let (i1, rd1, ru1, ud1, uu1) := countResetStats b
    let (i2, rd2, ru2, ud2, uu2) := countResetStats k
    (i1 + i2, rd1 + rd2, ru1 + ru2, ud1 + ud2, uu1 + uu2)
  | .case _ alts d =>
    let (i1, rd1, ru1, ud1, uu1) := countResetStatsAlts alts
    let (i2, rd2, ru2, ud2, uu2) := countResetStatsOpt d
    (i1 + i2, rd1 + rd2, ru1 + ru2, ud1 + ud2, uu1 + uu2)
  | .jmp .. | .ret .. | .tcall .. | .trap => (0, 0, 0, 0, 0)

private def countResetStatsAlts : List Alt → Nat × Nat × Nat × Nat × Nat
  | [] => (0, 0, 0, 0, 0)
  | .mk _ b :: rest =>
    let (i1, rd1, ru1, ud1, uu1) := countResetStats b
    let (i2, rd2, ru2, ud2, uu2) := countResetStatsAlts rest
    (i1 + i2, rd1 + rd2, ru1 + ru2, ud1 + ud2, uu1 + uu2)

private def countResetStatsOpt : Option Code → Nat × Nat × Nat × Nat × Nat
  | none => (0, 0, 0, 0, 0)
  | some c => countResetStats c
end

private def mapResetStats (m : Src.NatMap Code) : Nat × Nat × Nat × Nat × Nat :=
  m.toList.foldl (init := (0, 0, 0, 0, 0)) fun (i, rd, ru, ud, uu) (_, c) =>
    let (i1, rd1, ru1, ud1, uu1) := countResetStats c
    (i + i1, rd + rd1, ru + ru1, ud + ud1, uu + uu1)

private def allDead (H : Own.Heap) : Bool :=
  (List.range H.size).all fun l =>
    match H.cell? l with
    | some .dead => true
    | _ => false

private def boolFalseKey : Key.CtorKey := .src 910
private def boolTrueKey : Key.CtorKey := .src 911
private def nilKey : Key.CtorKey := .src 912
private def consKey : Key.CtorKey := .src 913
private def leafKey : Key.CtorKey := .src 914
private def nodeKey : Key.CtorKey := .src 915
private def stateKey : Key.CtorKey := .src 916
private def msgKey : Key.CtorKey := .src 917

private def nilInfo : Fir.CtorInfo :=
  { key := nilKey, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }
private def consInfo : Fir.CtorInfo :=
  { key := consKey, tag := 1, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }
private def leafInfo : Fir.CtorInfo :=
  { key := leafKey, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }
private def nodeInfo : Fir.CtorInfo :=
  { key := nodeKey, tag := 1, nobj := 3, nscalar := 0, fieldKinds := [.shared, .shared, .shared] }
private def stateInfo : Fir.CtorInfo :=
  { key := stateKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }
private def msgInfo : Fir.CtorInfo :=
  { key := msgKey, tag := 1, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def commonCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 },
    { key := nilKey, tag := 0, arity := 0 },
    { key := consKey, tag := 1, arity := 2 },
    { key := leafKey, tag := 0, arity := 0 },
    { key := nodeKey, tag := 1, arity := 3 },
    { key := stateKey, tag := 0, arity := 2 },
    { key := msgKey, tag := 1, arity := 2 } ]

private def commonKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

/-! ## A1: `@[no_rc]` State-Machine Loop (`step (@unique s) (@unique m) : @unique State`) -/

-- f1: step (@unique s) (@unique m) : @unique State
--   case s of stateKey => proj acc, tag; case m of msgKey => proj delta, _ => state(acc + delta, tag + 1)
private def stepFun : Fir.Fun :=
  { key := .const 921 []
    params := [(0, .tobj), (1, .tobj)]
    contracts := [.unique, .unique]
    result := .unique
    body :=
      .case 0
        [ .mk stateKey
            (.bind 2 (.proj 0 stateKey 0) <|
             .bind 3 (.proj 0 stateKey 1) <|
             .case 1
               [ .mk msgKey
                   (.bind 4 (.proj 1 msgKey 0) <|
                    .bind 5 (.prim .natAdd [.var 2, .var 4]) <|
                    .bind 6 (.prim .natAdd [.var 3, .lit (.nat 1)]) <|
                    .bind 7 (.ctor stateInfo [.var 5, .var 6]) <|
                    .ret (.var 7)) ]
               none) ]
        none }

-- f0 (exported): runLoop n => build State(0, 0), loop n times calling step(s, Msg(1, 0)), return s.0
private def loopEntryFun : Fir.Fun :=
  { key := .const 920 []
    params := [(0, .tobj)]
    contracts := [.many]
    result := .shared
    body :=
      .bind 1 (.ctor stateInfo [.lit (.nat 0), .lit (.nat 0)]) <|
      .jp 0 [2, 3] true
        (.bind 4 (.prim .natBlt [.var 2, .var 0]) <|
         .case 4
           [ .mk boolTrueKey
               (.bind 5 (.ctor msgInfo [.lit (.nat 1), .lit (.nat 0)]) <|
                .bind 6 (.call 1 [.var 3, .var 5]) <|
                .bind 7 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
                .jmp 0 [.var 7, .var 6]),
             .mk boolFalseKey
               (.case 3
                 [ .mk stateKey
                     (.bind 8 (.proj 3 stateKey 0) <|
                      .ret (.var 8)) ]
                 none) ]
           none)
        (.jmp 0 [.lit (.nat 0), .var 1]) }

private def a1Prog : Fir.Program :=
  { funs := Src.NatMap.ofDense [loopEntryFun, stepFun]
    size := 2, exports := [0], ctors := commonCtors, known := commonKnown }

private def a1Deep := Live.liveMapDeep a1Prog
private def a1NoRcSet : Src.NatSet := (Src.NatSet.insert .leaf 0).insert 1

-- A1.1: Written `@unique` contracts on `step` are honoured (`borrows = [false, false]`, `uniqs = ([true, true], true)`).
private def _guard_1 (_ : Unit) : Bool :=
  writtenHonoured a1Prog a1Deep.2.1 a1Deep.2.2.1 == true
private def _guard_2 (_ : Unit) : Bool :=
  a1Deep.2.1.getD 1 [] == [false, false]
private def _guard_3 (_ : Unit) : Bool :=
  a1Deep.2.2.1.getD 1 ([], false) == ([true, true], true)
private def _guard_4 (_ : Unit) : Bool :=
  a1Deep.2.2.2.1.getD 1 ([], false) == ([true, true], true)

-- A1.2: Deep-uniqueness + semantic `@[no_rc]` both ACCEPT the entire loop + step!
private def _guard_5 (_ : Unit) : Bool :=
  checkDeepOwnedHonoured a1Prog a1Deep.1 a1Deep.2.1 a1Deep.2.2.1 a1Deep.2.2.2.1 a1Deep.2.2.2.2.1 a1Deep.2.2.2.2.2 == true
private def _guard_6 (_ : Unit) : Bool :=
  checkSemanticNoRc a1Prog a1Deep.1 a1NoRcSet a1Deep.2.1 a1Deep.2.2.1 a1Deep.2.2.2.1 a1Deep.2.2.2.2.1 a1Deep.2.2.2.2.2 == true

-- A1.3: Zero `.inc`, zero dynamic `reset`/`reuse`, and static-unique `reset`/`reuse` fired on `step`!
private def a1Stats := mapResetStats a1Deep.1
private def _guard_7 (_ : Unit) : Bool :=
  a1Stats.1 == 0           -- 0 inc
private def _guard_8 (_ : Unit) : Bool :=
  a1Stats.2.1 == 0         -- 0 dynamic reset
private def _guard_9 (_ : Unit) : Bool :=
  a1Stats.2.2.1 ≥ 1        -- ≥ 1 static-unique reset
private def _guard_10 (_ : Unit) : Bool :=
  a1Stats.2.2.2.1 == 0     -- 0 dynamic reuse
private def _guard_11 (_ : Unit) : Bool :=
  a1Stats.2.2.2.2 ≥ 1      -- ≥ 1 static-unique reuse

-- A1.4: Operational execution on n = 10 returns 10 and reclaims 100% of cells!
private def a1EvalOk : Bool :=
  let P : Own.Plain.Program :=
    { source := a1Prog, bodies := a1Deep.1, borrows := a1Deep.2.1, uniqs := a1Deep.2.2.1 }
  match evalCall P 200 0 [.lit (.nat 10)] {} with
  | .ok (.lit (.nat 10), H') => allDead H'
  | _ => false
private def _guard_12 (_ : Unit) : Bool :=
  a1EvalOk == true

/-! ## A2: Written `@borrowed` and `@unique` Contracts Honoured & Admitted (`admitContractHonoured`) -/

-- f1: readState (@borrowed s) : Nat := s.0 + s.1
private def readStateFun : Fir.Fun :=
  { key := .const 931 []
    params := [(0, .tobj)]
    contracts := [.borrowed]
    result := .shared
    body :=
      .case 0
        [ .mk stateKey
            (.bind 1 (.proj 0 stateKey 0) <|
             .bind 2 (.proj 0 stateKey 1) <|
             .bind 3 (.prim .natAdd [.var 1, .var 2]) <|
             .ret (.var 3)) ]
        none }

-- f2: bumpState (@unique s) : @unique State := state(s.0 + 1, s.1)
private def bumpStateFun : Fir.Fun :=
  { key := .const 932 []
    params := [(0, .tobj)]
    contracts := [.unique]
    result := .unique
    body :=
      .case 0
        [ .mk stateKey
            (.bind 1 (.proj 0 stateKey 0) <|
             .bind 2 (.proj 0 stateKey 1) <|
             .bind 3 (.prim .natAdd [.var 1, .lit (.nat 1)]) <|
             .bind 4 (.ctor stateInfo [.var 3, .var 2]) <|
             .ret (.var 4)) ]
        none }

-- f0 (exported): builds state(n, 5), bumps it (@unique), reads it (@borrowed), drops it!
private def a2EntryFun : Fir.Fun :=
  { key := .const 930 []
    params := [(0, .tobj)]
    contracts := [.many]
    result := .shared
    body :=
      .bind 1 (.ctor stateInfo [.var 0, .lit (.nat 5)]) <|
      .bind 2 (.call 2 [.var 1]) <|
      .bind 3 (.call 1 [.var 2]) <|
      .ret (.var 3) }

private def a2Prog : Fir.Program :=
  { funs := Src.NatMap.ofDense [a2EntryFun, readStateFun, bumpStateFun]
    size := 3, exports := [0], ctors := commonCtors, known := commonKnown }

private def a2Full := Live.liveMapFull a2Prog
private def a2Proposal := Certificate.proposalFull a2Prog a2Full.1 a2Full.2.1 a2Full.2.2

-- Plain `admit` refuses annotated program, while `admitContractHonoured` ADMITS it!
private def _guard_13 (_ : Unit) : Bool :=
  (Certificate.admit a2Prog a2Proposal).isOk == false
private def _guard_14 (_ : Unit) : Bool :=
  (Certificate.admitContractHonoured a2Prog a2Proposal).isOk == true
private def _guard_15 (_ : Unit) : Bool :=
  writtenHonoured a2Prog a2Full.2.1 a2Full.2.2 == true
private def _guard_16 (_ : Unit) : Bool :=
  a2Full.2.1.getD 1 [] == [true]
private def _guard_17 (_ : Unit) : Bool :=
  a2Full.2.1.getD 2 [] == [false]
private def _guard_18 (_ : Unit) : Bool :=
  a2Full.2.2.getD 2 ([], false) == ([true], true)

/-! ## A3: Recursive List Reversal & Recursive Binary Tree — Static-Unique Promotion via `dun` -/

-- Recursive list reverse: mkList (f1), revAcc (f2), entry (f0)
private def mkListFun : Fir.Fun :=
  { key := .const 941 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 1
        [ .mk boolTrueKey (.bind 2 (.ctor nilInfo []) <| .ret (.var 2)),
          .mk boolFalseKey
            (.bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
             .bind 4 (.call 1 [.var 3]) <|
             .bind 5 (.ctor consInfo [.var 0, .var 4]) <|
             .ret (.var 5)) ]
        none }

private def revAccFun : Fir.Fun :=
  { key := .const 942 []
    params := [(0, .tobj), (1, .tobj)]
    contracts := [.unique, .unique]
    result := .unique
    body :=
      .case 0
        [ .mk nilKey (.ret (.var 1)),
          .mk consKey
            (.bind 2 (.proj 0 consKey 0) <|
             .bind 3 (.proj 0 consKey 1) <|
             .bind 4 (.ctor consInfo [.var 2, .var 1]) <|
             .tcall 2 [.var 3, .var 4]) ]
        none }

private def listEntryFun : Fir.Fun :=
  { key := .const 940 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.call 1 [.var 0]) <|
      .bind 2 (.ctor nilInfo []) <|
      .bind 3 (.call 2 [.var 1, .var 2]) <|
      .case 3
        [ .mk nilKey (.ret (.lit (.nat 0))),
          .mk consKey (.bind 4 (.proj 3 consKey 0) <| .ret (.var 4)) ]
        none }

private def listRevProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [listEntryFun, mkListFun, revAccFun]
    size := 3, exports := [0], ctors := commonCtors, known := commonKnown }

private def listRevShallow := Live.liveMapFull listRevProg
private def listRevDeep := Live.liveMapDeep listRevProg
private def listRevNoRc : Src.NatSet := ((Src.NatSet.insert .leaf 0).insert 1).insert 2

-- Shallow `liveMapFull` loses uniqueness at `reset` -> 0 static-unique resets in `revAcc`!
private def _guard_19 (_ : Unit) : Bool :=
  (mapResetStats listRevShallow.1).2.1 ≥ 1
private def _guard_20 (_ : Unit) : Bool :=
  (mapResetStats listRevShallow.1).2.2.1 == 0

-- Deep `liveMapDeep` promotes `tl` (`v3`) as `dun` -> 100% static-unique `reset`/`reuse` + `@[no_rc]`!
private def _guard_21 (_ : Unit) : Bool :=
  (mapResetStats listRevDeep.1).1 == 0
private def _guard_22 (_ : Unit) : Bool :=
  (mapResetStats listRevDeep.1).2.1 == 0
private def _guard_23 (_ : Unit) : Bool :=
  (mapResetStats listRevDeep.1).2.2.1 ≥ 1
private def _guard_24 (_ : Unit) : Bool :=
  (mapResetStats listRevDeep.1).2.2.2.1 == 0
private def _guard_25 (_ : Unit) : Bool :=
  (mapResetStats listRevDeep.1).2.2.2.2 ≥ 1
private def _guard_26 (_ : Unit) : Bool :=
  checkDeepOwnedHonoured listRevProg listRevDeep.1 listRevDeep.2.1 listRevDeep.2.2.1
      listRevDeep.2.2.2.1 listRevDeep.2.2.2.2.1 listRevDeep.2.2.2.2.2 == true
private def _guard_27 (_ : Unit) : Bool :=
  checkSemanticNoRc listRevProg listRevDeep.1 listRevNoRc listRevDeep.2.1 listRevDeep.2.2.1
      listRevDeep.2.2.2.1 listRevDeep.2.2.2.2.1 listRevDeep.2.2.2.2.2 == true

-- Operational check: build, reverse, inspect head, and drop 10-node list -> returns 1 and 100% dead!
private def listRevEvalOk : Bool :=
  let P : Own.Plain.Program :=
    { source := listRevProg, bodies := listRevDeep.1, borrows := listRevDeep.2.1, uniqs := listRevDeep.2.2.1 }
  match evalCall P 200 0 [.lit (.nat 10)] {} with
  | .ok (.lit (.nat 1), H') => allDead H'
  | _ => false
private def _guard_28 (_ : Unit) : Bool :=
  listRevEvalOk == true

-- Recursive binary tree in-place increment (models recursive tree FBIP update)
private def mkTreeFun : Fir.Fun :=
  { key := .const 951 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 1
        [ .mk boolTrueKey (.bind 2 (.ctor leafInfo []) <| .ret (.var 2)),
          .mk boolFalseKey
            (.bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
             .bind 4 (.call 1 [.var 3]) <|
             .bind 5 (.call 1 [.var 3]) <|
             .bind 6 (.ctor nodeInfo [.var 4, .var 0, .var 5]) <|
             .ret (.var 6)) ]
        none }

private def incTreeFun : Fir.Fun :=
  { key := .const 952 []
    params := [(0, .tobj)]
    contracts := [.unique]
    result := .unique
    body :=
      .case 0
        [ .mk leafKey (.bind 1 (.ctor leafInfo []) <| .ret (.var 1)),
          .mk nodeKey
            (.bind 2 (.proj 0 nodeKey 0) <|
             .bind 3 (.proj 0 nodeKey 1) <|
             .bind 4 (.proj 0 nodeKey 2) <|
             .bind 5 (.call 2 [.var 2]) <|
             .bind 6 (.call 2 [.var 4]) <|
             .bind 7 (.prim .natAdd [.var 3, .lit (.nat 1)]) <|
             .bind 8 (.ctor nodeInfo [.var 5, .var 7, .var 6]) <|
             .ret (.var 8)) ]
        none }

private def treeEntryFun : Fir.Fun :=
  { key := .const 950 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.call 1 [.var 0]) <|
      .bind 2 (.call 2 [.var 1]) <|
      .case 2
        [ .mk leafKey (.ret (.lit (.nat 0))),
          .mk nodeKey (.bind 3 (.proj 2 nodeKey 1) <| .ret (.var 3)) ]
        none }

private def treeProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [treeEntryFun, mkTreeFun, incTreeFun]
    size := 3, exports := [0], ctors := commonCtors, known := commonKnown }

private def treeShallow := Live.liveMapFull treeProg
private def treeDeep := Live.liveMapDeep treeProg
private def treeNoRc : Src.NatSet := ((Src.NatSet.insert .leaf 0).insert 1).insert 2

-- Shallow `liveMapFull` gets 0 static-unique resets on `incTree`, while `liveMapDeep` gets 100%!
private def _guard_29 (_ : Unit) : Bool :=
  (mapResetStats treeShallow.1).2.2.1 == 0
private def _guard_30 (_ : Unit) : Bool :=
  (mapResetStats treeDeep.1).1 == 0
private def _guard_31 (_ : Unit) : Bool :=
  (mapResetStats treeDeep.1).2.1 == 0
private def _guard_32 (_ : Unit) : Bool :=
  (mapResetStats treeDeep.1).2.2.1 ≥ 1
private def _guard_33 (_ : Unit) : Bool :=
  (mapResetStats treeDeep.1).2.2.2.1 == 0
private def _guard_34 (_ : Unit) : Bool :=
  (mapResetStats treeDeep.1).2.2.2.2 ≥ 1
private def _guard_35 (_ : Unit) : Bool :=
  checkDeepOwnedHonoured treeProg treeDeep.1 treeDeep.2.1 treeDeep.2.2.1
      treeDeep.2.2.2.1 treeDeep.2.2.2.2.1 treeDeep.2.2.2.2.2 == true
private def _guard_36 (_ : Unit) : Bool :=
  checkSemanticNoRc treeProg treeDeep.1 treeNoRc treeDeep.2.1 treeDeep.2.2.1
      treeDeep.2.2.2.1 treeDeep.2.2.2.2.1 treeDeep.2.2.2.2.2 == true

/-! ## A4: Mutation Controls (all negative cases MUST be rejected!) -/

-- M1: Unhonoured written `@borrowed` contract rejected with DO-25 named diagnostic.
private def _guard_37 (_ : Unit) : Bool :=
  match writtenHonouredE a2Prog .leaf a2Full.2.2 with
    | .error msg => (msg.splitOn "@[borrowed] not honoured").length > 1
    | .ok () => false

-- M2: Unhonoured written `@unique` parameter contract rejected with DO-25 named diagnostic.
private def _guard_38 (_ : Unit) : Bool :=
  match writtenHonouredE a2Prog a2Full.2.1 .leaf with
    | .error msg => (msg.splitOn "@[unique] not honoured").length > 1
    | .ok () => false

-- M3: Unhonoured written `@unique` result contract rejected with DO-25 named diagnostic.
private def badRetUniqSigs : UniqSigs := Src.NatMap.insert .leaf 2 ([true], false)
private def _guard_39 (_ : Unit) : Bool :=
  match writtenHonouredE a2Prog a2Full.2.1 badRetUniqSigs with
    | .error msg => (msg.splitOn "result: @[unique] not honoured").length > 1
    | .ok () => false

-- M4: `dec` of a shared (non-`dun`) value rejected by `checkNoRcCode`!
private def sharedDropBody : Code :=
  .bind 1 (.ctor stateInfo [.lit (.nat 1), .lit (.nat 2)]) <|
  .act (.inc 1 1) <|
  .act (.dec 1) <|
  .act (.dec 1) <|
  .ret (.lit (.nat 0))
private def _guard_40 (_ : Unit) : Bool :=
  (checkNoRcCode (Src.NatSet.insert .leaf 0) .leaf (DeepCtx.entryWith [0] [] [] [])
    sharedDropBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- M5: `dec` of an un-annotated exported (non-`dun`) parameter rejected by `checkNoRcCode`!
private def dropNonDunBody : Code :=
  .act (.dec 0) (.ret (.lit (.nat 0)))
private def _guard_41 (_ : Unit) : Bool :=
  (checkNoRcCode (Src.NatSet.insert .leaf 0) .leaf (DeepCtx.entryWith [0] [false] [false] [false])
    dropNonDunBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- M6: Dynamic `reset` (`uniq = false`) rejected by `checkNoRcCode`!
private def dynResetBody : Code :=
  .case 0
    [ .mk stateKey
        (.bind 1 (.proj 0 stateKey 0) <|
         .reset 0 0 stateInfo [some 1, none] false <|
         .dropSlot 0 <|
         .ret (.var 1)) ]
    none
private def _guard_42 (_ : Unit) : Bool :=
  (checkNoRcCode (Src.NatSet.insert .leaf 0) .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    dynResetBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- M7: Double-free (`dec 0; dec 0`) rejected by `checkDeepCode`!
private def doubleFreeBody : Code :=
  .act (.dec 0) (.act (.dec 0) (.ret (.lit (.nat 0))))
private def _guard_43 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    doubleFreeBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- M8: Use-after-free (`dec 0; proj 0`) rejected by `checkDeepCode`!
private def useAfterFreeBody : Code :=
  .act (.dec 0) (.bind 1 (.proj 0 stateKey 0) (.ret (.var 1)))
private def _guard_44 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    useAfterFreeBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- M9: Forged static `reset uniq=true` on a non-`uniq` variable rejected by `checkDeepCode`!
private def forgedResetBody : Code :=
  .case 0
    [ .mk stateKey
        (.bind 1 (.proj 0 stateKey 0) <|
         .reset 0 0 stateInfo [some 1, none] true <|
         .dropSlot 0 <|
         .ret (.var 1)) ]
    none
private def _guard_45 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [false] [false])
    forgedResetBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- M10: Aliased `ctor [x, x]` cannot claim deep uniqueness on its return (`retDun = true`)!
private def aliasedCtorBody : Code :=
  .bind 1 (.ctor stateInfo [.lit (.nat 1), .lit (.nat 2)]) <|
  .act (.inc 1 1) <|
  .bind 2 (.ctor stateInfo [.var 1, .var 1]) <|
  .ret (.var 2)
private def _guard_46 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [] [] [] [])
    aliasedCtorBody .leaf .leaf .leaf true true commonCtors commonKnown .leaf .leaf).isOk == false

-- M11: `proj v1; proj v2; inc v2 1; reset x [some v1, none] true; reset v1 ... true` MUST be rejected!
-- (`inc v2 1` increments child `h` to `rc=2` and clears `x` from `dun`, preventing `v1` from being promoted as `uniq`/`dun`!)
private def projIncResetUafBody : Code :=
  .case 0
    [ .mk consKey
        (.bind 1 (.proj 0 consKey 0) <|
         .bind 2 (.proj 0 consKey 0) <|
         .act (.inc 2 1) <|
         .reset 0 0 consInfo [some 1, none] true <|
         .dropSlot 0 <|
         .case 1
           [ .mk consKey
               (.reset 1 1 consInfo [none, none] true <|
                .dropSlot 1 <|
                .act (.dec 2) <|
                .ret (.lit (.nat 0))) ]
           none) ]
    none
private def _guard_47 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    projIncResetUafBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- M12: `arr.get` on a `dun` array followed by `inc elem 1` clears `a` from `dun` (`retDun = true` rejected)!
private def arrGetIncDunBody : Code :=
  .bind 1 (.prim (.arr .get) [.var 0, .lit (.nat 0)]) <|
  .act (.inc 1 1) <|
  .act (.dec 1) <|
  .ret (.var 0)
private def _guard_48 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    arrGetIncDunBody .leaf .leaf .leaf true true commonCtors commonKnown .leaf .leaf).isOk == false

-- M13: Passing a projected child `v1` of `x ∈ dun` to a `@borrowed` callee clears `x` from `dun`!
private def projCallBrwDunBody : Code :=
  .case 0
    [ .mk consKey
        (.bind 1 (.proj 0 consKey 0) <|
         .bind 2 (.call 1 [.var 1]) <|
         .act (.dec 2) <|
         .ret (.var 0)) ]
    none
private def m13Borrows : BorrowSigs := Src.NatMap.insert .leaf 1 [true]
private def _guard_49 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    projCallBrwDunBody m13Borrows .leaf .leaf true true commonCtors commonKnown .leaf .leaf).isOk == false

-- M14: Read-sharing array op (`arr.extract`) on a `dun` array clears `a` from `dun`!
private def arrExtractDunBody : Code :=
  .bind 1 (.prim (.arr .extract) [.var 0, .lit (.nat 0), .lit (.nat 1)]) <|
  .act (.dec 1) <|
  .ret (.var 0)
private def _guard_50 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    arrExtractDunBody .leaf .leaf .leaf true true commonCtors commonKnown .leaf .leaf).isOk == false

/-! ## Phase 1B: End-to-End Live Wiring (`checkOwnedAuto`, `Certificate.admit`,
`Cfg.Rc.checkScopedProgramAuto`, `Cfg.Rc.Public.lowerUnifiedAuto`, `RcReplay.admitRaw`) -/

/-- info: 'IxCC.Own.Plain.checkOwnedAuto_export_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkOwnedAuto_export_refines

/-- info: 'IxCC.Own.Plain.checkOwnedAuto_export_reclaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkOwnedAuto_export_reclaims

/-- info: 'IxCC.Recheck.RcReplay.loaded_run_refines_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.loaded_run_refines_unified

/-- info: 'IxCC.Recheck.RcReplay.runFrontRaw_to_runFront' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runFrontRaw_to_runFront

/-- info: 'IxCC.Own.Plain.checkSemanticNoRc_eval_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkSemanticNoRc_eval_export

/-- info: 'IxCC.Own.Plain.checkSemanticNoRc_eval_export_refines_reclaims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.checkSemanticNoRc_eval_export_refines_reclaims

private def stripContracts (F : Fir.Program) : Fir.Program :=
  { F with
    funs := Src.NatMap.ofList <| F.funs.toList.map fun (id, fd) =>
      (id, { fd with contracts := [], result := .shared, vars := max fd.vars 32 }) }

private def listRevPlainProg : Fir.Program := stripContracts listRevProg
private def treePlainProg : Fir.Program := stripContracts treeProg

private def deepPipelineOk (F : Fir.Program) : Bool :=
  let (bodies, borrows, uniqs, _, _, _) := Live.liveMapDeep F
  let stats := mapResetStats bodies
  let json := Certificate.proposalFull F bodies borrows uniqs
  match Certificate.admit F json with
  | .error _ => false
  | .ok P =>
    match Cfg.Rc.generate F P.bodies with
    | none => false
    | some cand =>
      let scopedOk := Cfg.Rc.checkScopedProgramAuto F P.bodies cand P.borrows P.uniqs
      let loweredOk := (Cfg.Rc.Public.lowerUnifiedAuto { names := ["entry"] } F P.bodies cand P.borrows P.uniqs).isOk
      -- Strictly promoted by deep uniqueness: 0 dynamic resets, ≥ 1 static-unique reset/reuse,
      -- rejected by shallow `checkOwned` (proving the deep path actually fired!), accepted end-to-end.
      stats.1 == 0 && stats.2.1 == 0 && stats.2.2.1 ≥ 1 && stats.2.2.2.1 == 0 && stats.2.2.2.2 ≥ 1 &&
        !checkOwned F P.bodies P.borrows P.uniqs &&
        scopedOk && loweredOk

private def _guard_51 (_ : Unit) : Bool :=
  deepPipelineOk listRevPlainProg == true
private def _guard_52 (_ : Unit) : Bool :=
  deepPipelineOk treePlainProg == true

-- Negative control M15: Forged static `resetU` on a non-`dun` (shared/exported) parameter is
-- rejected by `checkOwnedAuto`, `Certificate.admit`, and `Cfg.Rc.checkScopedProgramAuto`!
private def forgedPlainFun : Fir.Fun :=
  { key := .const 960 []
    params := [(0, .tobj)]
    vars := 2
    body :=
      .case 0
        [ .mk stateKey (.bind 1 (.proj 0 stateKey 0) <| .ret (.var 1)) ]
        none }

private def forgedPlainProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [forgedPlainFun]
    size := 1, exports := [0], ctors := commonCtors, known := commonKnown }

private def forgedPlainBodies : Src.NatMap Code :=
  Src.NatMap.insert .leaf 0 forgedResetBody

private def _guard_53 (_ : Unit) : Bool :=
  checkOwnedAuto forgedPlainProg forgedPlainBodies .leaf .leaf == false
private def _guard_54 (_ : Unit) : Bool :=
  (Certificate.admit forgedPlainProg (Certificate.proposalFull forgedPlainProg forgedPlainBodies .leaf .leaf)).isOk == false

-- Negative control M16: On array-using programs (`hasArrPrim = true`), `checkOwnedAuto` never
-- falls back to `checkDeepOwned` (`checkOwnedAuto_arr_iff`).
private def arrStubFun : Fir.Fun :=
  { key := .const 961 []
    params := [(0, .tobj)]
    vars := 2
    body := .bind 1 (.prim (.arr .size) [.var 0]) (.ret (.var 1)) }

private def arrPlainProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [forgedPlainFun, arrStubFun]
    size := 2, exports := [0], ctors := commonCtors, known := commonKnown }

private def _guard_55 (_ : Unit) : Bool :=
  arrPlainProg.hasArrPrim == true
private def _guard_56 (_ : Unit) : Bool :=
  checkOwnedAuto arrPlainProg forgedPlainBodies .leaf .leaf ==
    checkOwnedJ arrPlainProg forgedPlainBodies .leaf .leaf false
      (ownSigs arrPlainProg forgedPlainBodies .leaf .leaf false)

-- Negative control M17: Semantic `@[no_rc]` rejects `.reset` on a shallow-unique (`uniq = true`,
-- `dun = false`) constructor holding a shared field (preventing dynamic shared-RC decrements on
-- dead fields in `evalResetMask` / `mkResetUWrapper`).
-- M17a: `Pair(shared_a, 0)` with dead fields `[none, none]` — accepted by `checkDeepCode` (shallow
-- unique), REJECTED by both `checkNoRcCode` and whole-program `checkSemanticNoRc`!
private def sharedPairResetBody : Code :=
  .bind 1 (.ctor stateInfo [.var 0, .lit (.nat 0)]) <|
  .case 1
    [ .mk stateKey
        (.reset 0 1 stateInfo [none, none] true <|
         .reuse 2 0 stateInfo [.lit (.nat 0), .lit (.nat 0)] true <|
         .ret (.var 2)) ]
    none

private def sharedPairResetFun : Fir.Fun :=
  { key := .const 962 []
    params := [(0, .tobj)]
    vars := 3
    body := eraseCode sharedPairResetBody }

private def sharedPairResetProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [sharedPairResetFun]
    size := 1, exports := [0], ctors := commonCtors, known := commonKnown }

private def sharedPairResetBodies : Src.NatMap Code :=
  Src.NatMap.insert .leaf 0 sharedPairResetBody

-- Shallow-unique `reset` is legal in general `checkDeepCode` (non-`@[no_rc]`)...
private def _guard_57 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [false] [false])
    sharedPairResetBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == true
-- ...but REJECTED under `@[no_rc]` (`checkNoRcCode` and `checkSemanticNoRc`)!
private def _guard_58 (_ : Unit) : Bool :=
  (checkNoRcCode (Src.NatSet.insert .leaf 0) .leaf (DeepCtx.entryWith [0] [false] [false] [false])
    sharedPairResetBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false
private def _guard_59 (_ : Unit) : Bool :=
  checkSemanticNoRc sharedPairResetProg sharedPairResetBodies (Src.NatSet.insert .leaf 0)
    .leaf .leaf .leaf .leaf .leaf == false

-- M17b: Mismatched-arity `.ctor` (`nobj = 3` holding a shared 3rd field under `stateKey`, whose
-- table arity is 2) with an all-`some` 2-field `.reset` mask `[some 2, some 3]` is ALSO rejected
-- under `@[no_rc]` (closing any hidden extra-field `deadFields` drop!).
private def stateInfo3 : Fir.CtorInfo :=
  { key := stateKey, tag := 0, nobj := 3, nscalar := 0, fieldKinds := [.shared, .shared, .shared] }

private def mismatchedArityResetBody : Code :=
  .bind 1 (.ctor stateInfo3 [.lit (.nat 0), .lit (.nat 0), .var 0]) <|
  .case 1
    [ .mk stateKey
        (.bind 2 (.proj 1 stateKey 0) <|
         .bind 3 (.proj 1 stateKey 1) <|
         .reset 0 1 stateInfo [some 2, some 3] true <|
         .reuse 4 0 stateInfo [.var 2, .var 3] true <|
         .ret (.var 4)) ]
    none

private def _guard_60 (_ : Unit) : Bool :=
  (checkDeepCode .leaf (DeepCtx.entryWith [0] [false] [false] [false])
    mismatchedArityResetBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == true
private def _guard_61 (_ : Unit) : Bool :=
  (checkNoRcCode (Src.NatSet.insert .leaf 0) .leaf (DeepCtx.entryWith [0] [false] [false] [false])
    mismatchedArityResetBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == false

-- Positive control M17c: When `v0` IS deeply unique (`dun = true`), `Pair(v0, 0)` is deeply unique
-- and `.reset` with dead fields `[none, none]` IS accepted by `checkNoRcCode` (`PureFreeDrop`).
private def _guard_62 (_ : Unit) : Bool :=
  (checkNoRcCode (Src.NatSet.insert .leaf 0) .leaf (DeepCtx.entryWith [0] [false] [true] [true])
    sharedPairResetBody .leaf .leaf .leaf false false commonCtors commonKnown .leaf .leaf).isOk == true

/-! ## Live CLI / `DefAsserts` / `--rc on --opt` Acceptance Gates (O1, O2, A1, A2, A4, `checkProposalFits`) -/

/-- info: 'IxCC.Own.Plain.FirOpt.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.FirOpt.run_sim

/-- info: 'IxCC.Recheck.RcReplay.runUnifiedHonoured_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runUnifiedHonoured_ok

/-- info: 'IxCC.Recheck.RcReplay.runRawHonoured_to_runUnifiedHonoured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runRawHonoured_to_runUnifiedHonoured

/-- info: 'IxCC.Recheck.DefAsserts.checkSemanticNoRcGate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkSemanticNoRcGate_sound

/-- info: 'IxCC.Recheck.DefAsserts.check_writtenHonoured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.check_writtenHonoured

/-- info: 'IxCC.Recheck.DefAsserts.checkFunAsserts_noRc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkFunAsserts_noRc_sound

/-- info: 'IxCC.Recheck.DefAsserts.checkFunAsserts_noAlloc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkFunAsserts_noAlloc_sound

/-- info: 'IxCC.Recheck.DefAsserts.checkSemanticNoRcGate_eval_export_refines_reclaims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkSemanticNoRcGate_eval_export_refines_reclaims

/-- info: 'IxCC.Recheck.DefAsserts.check_writtenHonoured_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.check_writtenHonoured_spec

/-- info: 'IxCC.Recheck.DefAsserts.check_writtenHonoured_zeroRc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.check_writtenHonoured_zeroRc

/-- info: 'IxCC.Recheck.DefAsserts.checkWithReading_writtenHonoured_zeroRc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkWithReading_writtenHonoured_zeroRc

/-- info: 'IxCC.Recheck.DefAsserts.check_writtenHonoured_zeroRc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.check_writtenHonoured_zeroRc_spec

/-- info: 'IxCC.Recheck.OptReplay.checkOptWithReading_writtenHonoured_zeroRc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.OptReplay.checkOptWithReading_writtenHonoured_zeroRc

/-- Helper: ensure every `Fir.Fun` has tight `vars` bound for `Cfg.Rc.programNames`, while
preserving all written `@unique`/`@borrowed` contracts (`contracts` and `result`). -/
private def withTightVars (F : Fir.Program) : Fir.Program :=
  { F with
    funs := Src.NatMap.ofList <| F.funs.toList.map fun (id, fd) =>
      (id, { fd with vars := max fd.vars 32 }) }

/-- Build a live plain-RC + `--rc on --opt` `DefAsserts.CheckCtx` pair directly from an
annotated `Fir.Program` via the exact production lowering chain:
`FirOpt.runRaw` / `plainLowerFir` -> `Live.liveMapDeep` -> `Certificate.admit` ->
`Cfg.Rc.generate` -> `Cfg.Rc.checkScopedProgramAuto` ->
`Cfg.Rc.Public.lowerUnifiedAuto` -> `Lir.Opt.run`. -/
private def buildLiveRcCtxs (F : Fir.Program) (useDeep : Bool := true) :
    Option (Recheck.DefAsserts.CheckCtx × Recheck.DefAsserts.CheckCtx) :=
  let Fraw := withTightVars F
  let Fnorm := plainLowerFir Fraw
  let (bodies, borrows, uniqs) :=
    if useDeep then
      let d := Live.liveMapDeep Fraw
      (d.1, d.2.1, d.2.2.1)
    else
      Live.liveMapFull Fraw
  match Certificate.admit Fnorm (Certificate.proposalFull Fnorm bodies borrows uniqs) with
  | .error _ => none
  | .ok P =>
    match Cfg.Rc.generate Fnorm P.bodies with
    | none => none
    | some cand =>
      if !Cfg.Rc.checkScopedProgramAuto Fnorm P.bodies cand P.borrows P.uniqs then none
      else
        match Cfg.Rc.Public.lowerUnifiedAuto { names := ["entry"] } Fnorm P.bodies cand P.borrows P.uniqs with
        | .error _ => none
        | .ok lowered =>
          let rcOwn : Recheck.DefAsserts.RcOwnCtx := { fir := Fraw, own := P }
          let rawInput : Recheck.DefAsserts.RawInput :=
            { fir := Fnorm, bodies := P.bodies, cfg := cand, borrows := P.borrows
              uniqs := P.uniqs, roots := lowered.runtime.roots }
          let preLir := lowered.runtime.program
          let postLir := Lir.Opt.run preLir
          let mkCtx (lir : Lir.Program) : Recheck.DefAsserts.CheckCtx :=
            { cfg := cand.base
              lir
              frames := []
              rawProg := some fun _ => rawInput.lower
              rcOwn := some rcOwn }
          some (mkCtx preLir, mkCtx postLir)

private def noRcAssert : _root_.Ixon.DefAsserts := { alloc := .noRc }
private def noAllocAssert : _root_.Ixon.DefAsserts := { alloc := .noAlloc }

-- A1 Live Gate (`--rc on` AND `--rc on --opt`):
-- `step (@unique s) (@unique m) : @unique State` + `runLoop` allocates, reuses, and statically
-- frees `dun` values; the raw gate alone (`checkRaw .noRc`) refuses it (its raw program reaches
-- the static release procedures), while `DefAsserts.check` ACCEPTS it through the semantic route
-- (`checkSemanticNoRcGate`) on BOTH `--rc on` and `--rc on --opt`!
private def a1AssertsAll : Src.NatMap _root_.Ixon.DefAsserts :=
  (Src.NatMap.insert .leaf 920 noRcAssert).insert 921 noRcAssert

private def a1LiveCheck : Bool :=
  match buildLiveRcCtxs a1Prog true with
  | none => false
  | some (preCtx, postCtx) =>
    let synPre := match preCtx.rawProg.map (· ()) with
      | some (.ok R) => (Recheck.DefAsserts.checkRaw R.layout R.ll R.program .noRc 0).isOk
      | _ => true
    let preOk := (Recheck.DefAsserts.check preCtx a1AssertsAll none).isOk
    let postOk := (Recheck.DefAsserts.check postCtx a1AssertsAll none).isOk
    !synPre && preOk && postOk

private def _guard_63 (_ : Unit) : Bool :=
  a1LiveCheck == true

-- A2 Live Gate (`--rc on` AND `--rc on --opt`):
-- Annotated `@unique` / `@borrowed` state updater (`a2Prog`), list reversal (`listRevProg`),
-- and binary tree update (`treeProg`) ALL lower through `plainLowerFir` + `Certificate.admit` +
-- `Cfg.Rc.Public.lowerUnifiedAuto` + `Lir.Opt.run` and pass `writtenHonoured` in `DefAsserts.check`!
private def a2LiveCheck (F : Fir.Program) (useDeep : Bool) : Bool :=
  match buildLiveRcCtxs F useDeep with
  | none => false
  | some (preCtx, postCtx) =>
    (Recheck.DefAsserts.check preCtx .leaf none).isOk &&
    (Recheck.DefAsserts.check postCtx .leaf none).isOk

private def _guard_64 (_ : Unit) : Bool :=
  a2LiveCheck a2Prog false == true
private def _guard_65 (_ : Unit) : Bool :=
  a2LiveCheck a2Prog true == true
private def _guard_66 (_ : Unit) : Bool :=
  a2LiveCheck listRevProg true == true
private def _guard_67 (_ : Unit) : Bool :=
  a2LiveCheck treeProg true == true

/-- The raw-gate census of fixture `F`: for every source function, each runtime procedure its
raw call graph reaches, with its role in the layout and whether `@[no_rc]` admits it directly
(`allow .noRc`) or on the semantic route (`allowStaticRelease`). -/
def rawGateCensusOf (name : String) (F : Fir.Program) (useDeep : Bool) : List String :=
  match buildLiveRcCtxs F useDeep with
  | none => [s!"{name}: lowering failed"]
  | some (ctx, _) =>
    match (ctx.rawProg.map (· ()) : Option (Except String Recheck.DefAsserts.RawProg)) with
    | some (.ok R) =>
      let direct := Cfg.Rc.RawGate.allow R.layout R.ll .noRc
      let semantic := Cfg.Rc.RawGate.allowStaticRelease R.layout R.ll
      (List.range R.layout.sourceCount).flatMap fun f =>
        match Recheck.DefAsserts.computeReach R.program f with
        | none => [s!"{name} f{f}: raw reachability failed"]
        | some reach =>
          (reach.filter (· ≥ R.layout.sourceCount)).map fun g =>
            s!"{name} f{f}: {g} ({Cfg.Rc.RawGate.procRole R.layout g}) \
              no_rc={direct.contains g} semantic={semantic.contains g}"
    | _ => [s!"{name}: raw program failed"]

/-- The raw-gate census of the positive `@[no_rc]` fixtures. -/
def rawGateCensus : List String :=
  rawGateCensusOf "a1" a1Prog true ++ rawGateCensusOf "a2" a2Prog false ++
    rawGateCensusOf "a2-deep" a2Prog true ++ rawGateCensusOf "listRev" listRevProg true ++
    rawGateCensusOf "tree" treeProg true

/-- Print `rawGateCensus`, one reached runtime procedure per line. -/
def printRawGateCensus : IO Unit :=
  for line in rawGateCensus do IO.println line

-- A2 + O2 combined: `listRevProg` and `treeProg` marked `@[no_rc]` pass `DefAsserts.check`
-- on BOTH `--rc on` and `--rc on --opt`!
private def listRevNoRcAsserts : Src.NatMap _root_.Ixon.DefAsserts :=
  ((Src.NatMap.insert .leaf 940 noRcAssert).insert 941 noRcAssert).insert 942 noRcAssert
private def treeNoRcAsserts : Src.NatMap _root_.Ixon.DefAsserts :=
  ((Src.NatMap.insert .leaf 950 noRcAssert).insert 951 noRcAssert).insert 952 noRcAssert

private def _guard_68 (_ : Unit) : Bool :=
  match buildLiveRcCtxs listRevProg true with
    | some (preCtx, postCtx) =>
      (Recheck.DefAsserts.check preCtx listRevNoRcAsserts none).isOk &&
      (Recheck.DefAsserts.check postCtx listRevNoRcAsserts none).isOk
    | none => false

private def _guard_69 (_ : Unit) : Bool :=
  match buildLiveRcCtxs treeProg true with
    | some (preCtx, postCtx) =>
      (Recheck.DefAsserts.check preCtx treeNoRcAsserts none).isOk &&
      (Recheck.DefAsserts.check postCtx treeNoRcAsserts none).isOk
    | none => false

-- A4 Live Hostile Mutation Controls (ALL MUST BE REFUSED FAIL-CLOSED!):

-- A4.1: `@[no_rc]` calling non-`@[no_rc]` helper (`runLoop` is `@[no_rc]`, `step` is `.unrestricted`)
-- MUST be refused with `assert.no_rc` on BOTH `--rc on` and `--rc on --opt`!
private def a1AssertsCallerOnly : Src.NatMap _root_.Ixon.DefAsserts :=
  Src.NatMap.insert .leaf 920 noRcAssert

private def _guard_70 (_ : Unit) : Bool :=
  match buildLiveRcCtxs a1Prog true with
    | some (preCtx, postCtx) =>
      match Recheck.DefAsserts.check preCtx a1AssertsCallerOnly none,
            Recheck.DefAsserts.check postCtx a1AssertsCallerOnly none with
      | .error e1, .error e2 => e1.code == "assert.no_rc" && e2.code == "assert.no_rc"
      | _, _ => false
    | none => false

-- A4.2: `@[no_alloc]` on `a1Prog` (which allocates AND frees `dun` values) MUST be refused
-- with `assert.no_alloc` (D-P1c: `@[no_alloc]` never takes the semantic `@[no_rc]` bypass)!
private def a1AssertsNoAlloc : Src.NatMap _root_.Ixon.DefAsserts :=
  (Src.NatMap.insert .leaf 920 noAllocAssert).insert 921 noAllocAssert

private def _guard_71 (_ : Unit) : Bool :=
  match buildLiveRcCtxs a1Prog true with
    | some (preCtx, postCtx) =>
      match Recheck.DefAsserts.check preCtx a1AssertsNoAlloc none,
            Recheck.DefAsserts.check postCtx a1AssertsNoAlloc none with
      | .error e1, .error e2 => e1.code == "assert.no_alloc" && e2.code == "assert.no_alloc"
      | _, _ => false
    | none => false

-- A4.3: DO-25 Unhonoured written `@borrowed` or `@unique` contract MUST be refused fail-closed
-- with `code == "assert.contract.written"` (preventing silent immortal fallback in `--rc auto`)!
private def _guard_72 (_ : Unit) : Bool :=
  match buildLiveRcCtxs a2Prog true with
    | some (preCtx, _) =>
      match preCtx.rcOwn with
      | some rcOwn =>
        let badBrwCtx := { preCtx with rcOwn := some { rcOwn with own := { rcOwn.own with borrows := .leaf } } }
        let badUniqCtx := { preCtx with rcOwn := some { rcOwn with own := { rcOwn.own with uniqs := .leaf } } }
        match Recheck.DefAsserts.check badBrwCtx .leaf none,
              Recheck.DefAsserts.check badUniqCtx .leaf none with
        | .error e1, .error e2 =>
          e1.code == "assert.contract.written" && (e1.message.splitOn "@[borrowed]").length > 1 &&
          e2.code == "assert.contract.written" && (e2.message.splitOn "@[unique]").length > 1
        | _, _ => false
      | none => false
    | none => false

-- A4.4: `@[no_rc]` function with `@shared` child drop (`sharedPairResetProg`, CId 962)
-- MUST be refused fail-closed by `DefAsserts.check` with `assert.no_rc`!
private def sharedPairResetAsserts : Src.NatMap _root_.Ixon.DefAsserts :=
  Src.NatMap.insert .leaf 962 noRcAssert

private def _guard_73 (_ : Unit) : Bool :=
  match buildLiveRcCtxs sharedPairResetProg true with
    | some (preCtx, postCtx) =>
      match Recheck.DefAsserts.check preCtx sharedPairResetAsserts none,
            Recheck.DefAsserts.check postCtx sharedPairResetAsserts none with
      | .error e1, .error e2 => e1.code == "assert.no_rc" && e2.code == "assert.no_rc"
      | _, _ => false
    | none => false

-- A4.5: Hostile mutation in `rcOwn.own.bodies` (`free`↔`dec` of non-`dun` value, double-free,
-- or dynamic `inc`) MUST be refused fail-closed by `DefAsserts.check` with `assert.no_rc`!
private def _guard_74 (_ : Unit) : Bool :=
  match buildLiveRcCtxs a1Prog true with
    | some (preCtx, _) =>
      match preCtx.rcOwn with
      | some rcOwn =>
        let dblFreeBodies := rcOwn.own.bodies.insert 0 doubleFreeBody
        let nonDunBodies := rcOwn.own.bodies.insert 0 dropNonDunBody
        let incBodies := rcOwn.own.bodies.insert 0 sharedDropBody
        let dynResetBodies := rcOwn.own.bodies.insert 0 dynResetBody
        let mkMut (bs : Src.NatMap Code) :=
          { preCtx with rcOwn := some { rcOwn with own := { rcOwn.own with bodies := bs } } }
        match Recheck.DefAsserts.check (mkMut dblFreeBodies) a1AssertsAll none,
              Recheck.DefAsserts.check (mkMut nonDunBodies) a1AssertsAll none,
              Recheck.DefAsserts.check (mkMut incBodies) a1AssertsAll none,
              Recheck.DefAsserts.check (mkMut dynResetBodies) a1AssertsAll none with
        | .error e1, .error e2, .error e3, .error e4 =>
          e1.code == "assert.no_rc" && e2.code == "assert.no_rc" &&
          e3.code == "assert.no_rc" && e4.code == "assert.no_rc"
        | _, _, _, _ => false
      | none => false
    | none => false

-- A4.6: Pure-free function (allocates nothing in its body, only frees a parameter) marked
-- `@[no_alloc]` MUST be refused by `DefAsserts.check` with `assert.no_alloc` (D-P1c)!
private def dropOnlyFun : Fir.Fun :=
  { key := .const 963 []
    params := [(0, .tobj)]
    vars := 2
    body := .ret (.lit (.nat 0)) }

private def dropOnlyProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [dropOnlyFun]
    size := 1, exports := [0], ctors := commonCtors, known := commonKnown }

private def _guard_75 (_ : Unit) : Bool :=
  match buildLiveRcCtxs dropOnlyProg true with
    | some (preCtx, postCtx) =>
      let a := Src.NatMap.insert .leaf 963 noAllocAssert
      match Recheck.DefAsserts.check preCtx a none,
            Recheck.DefAsserts.check postCtx a none with
      | .error e1, .error e2 => e1.code == "assert.no_alloc" && e2.code == "assert.no_alloc"
      | _, _ => false
    | none => false

-- `RcReplay.checkProposalFits` refuses a proposal nested past the codec's `maxDepth` at
-- `cert.parse`, before the backend runs, and passes one within it.
private def nestSkel : Nat → Certificate.Skel
  | 0 => .ret
  | n + 1 => .bind (nestSkel n)

private def nestProposal (n : Nat) : Certificate.Proposal :=
  { format := .v1, bodies := .node (some (nestSkel n)) .leaf .leaf }

private def _guard_76 (_ : Unit) : Bool :=
  (Recheck.RcReplay.checkProposalFits (nestProposal 10)).isOk == true
private def _guard_77 (_ : Unit) : Bool :=
  (Recheck.RcReplay.checkProposalFits (nestProposal (Certificate.maxDepth - 2))).isOk == true
private def _guard_78 (_ : Unit) : Bool :=
  match Recheck.RcReplay.checkProposalFits (nestProposal (Certificate.maxDepth + 1)) with
    | .error e => e.stage == .cert && e.code == "cert.parse"
    | .ok () => false

/-! ## Wave B: Single-Ctor `.proj` `resetU`/`reuseU`, Scalar-Proj Zero-`inc`, and `UnboxProd` Contract Guard -/

private def ringKey : Key.CtorKey := .src 991
private def ringInfo : Fir.CtorInfo :=
  { key := ringKey, tag := 0, nobj := 4, nscalar := 0,
    fieldKinds := [.shared, .shared, .shared, .shared] }
private def ringCtors : List Lam.CtorInfo :=
  commonCtors ++ [{ key := ringKey, tag := 0, arity := 4 }]

-- WB1: Single-ctor `structure` update compiled as `.proj`s + `.ctor` with NO enclosing `case`:
--   f1 (r) (v) := let f0 := r.0; f1 := r.1; f2 := r.2; Ring(f0, f1, f2, v)
--   f0 (n)     := let r := Ring(1, 2, 3, 4); let r' := f1 r n; let x := r'.3; natAdd x 1
-- Must keep `f1`'s `r` owned (`projCanReset`), emit ZERO `.inc`s, emit static-unique `resetU`/`reuseU`
-- directly after `.proj` (no `case`), pass `checkDeepOwned` + `checkSemanticNoRc`, AND pass live
-- `DefAsserts.check` under `@[no_rc]` on both `--rc on` and `--rc on --opt`!
private def structUpdFun : Fir.Fun :=
  { key := .const 971 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 10
    body :=
      .bind 2 (.proj 0 ringKey 0) <|
      .bind 3 (.proj 0 ringKey 1) <|
      .bind 4 (.proj 0 ringKey 2) <|
      .bind 5 (.ctor ringInfo [.var 2, .var 3, .var 4, .var 1]) <|
      .ret (.var 5) }

private def structEntryFun : Fir.Fun :=
  { key := .const 970 []
    params := [(0, .tobj)]
    vars := 10
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 0)]) <|
      .bind 2 (.ctor ringInfo [.lit (.nat 1), .lit (.nat 2), .lit (.nat 3), .lit (.nat 4)]) <|
      .bind 3 (.call 1 [.var 2, .var 1]) <|
      .bind 4 (.proj 3 ringKey 3) <|
      .bind 5 (.prim .natAdd [.var 4, .lit (.nat 1)]) <|
      .ret (.var 5) }

private def structUpdProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [structEntryFun, structUpdFun]
    size := 2, exports := [0], ctors := ringCtors, known := commonKnown }

private def _guard_79 (_ : Unit) : Bool :=
  let (bodies, borrows, uniqs, duns, jU, jD) := Live.liveMapDeep structUpdProg
  let f0Ok := match bodies.get? 0 with
    | some c0 => (countResetStats c0).1 == 0
    | none => false
  let f1Ok := match bodies.get? 1 with
    | some c1 =>
      let (incs, rDyn, rU, uDyn, uU) := countResetStats c1
      incs == 0 && rDyn == 0 && rU == 1 && uDyn == 0 && uU == 1
    | none => false
  let allNoRc := Src.NatSet.insert (Src.NatSet.insert .leaf 0) 1
  f0Ok && f1Ok &&
    borrows.getD 1 [] == [false, false] &&
    checkDeepOwned structUpdProg bodies borrows uniqs duns jU jD &&
    checkSemanticNoRc structUpdProg bodies allNoRc borrows uniqs duns jU jD

private def _guard_80 (_ : Unit) : Bool :=
  let asserts := (Src.NatMap.insert .leaf 970 noRcAssert).insert 971 noRcAssert
  match buildLiveRcCtxs structUpdProg true with
  | some (preCtx, postCtx) =>
    (Recheck.DefAsserts.check preCtx asserts none).isOk &&
    (Recheck.DefAsserts.check postCtx asserts none).isOk
  | none => false

-- WB2: Dead-parent scalar `.proj` (`x := s.0; y := natAdd x 1` where `s` dies at `x := s.0`
-- and there is NO matching ctor) emits ZERO `.inc` via delayed-drop `canBorrowProj` and passes
-- `checkOwned` + `checkDeepOwned`!
private def deadParentScalarProg : Fir.Program :=
  { funs := Src.NatMap.ofDense
      [{ key := .const 972 []
         params := [(0, .tobj)]
         vars := 6
         body :=
           .bind 1 (.ctor stateInfo [.var 0, .lit (.nat 5)]) <|
           .bind 2 (.proj 1 stateKey 0) <|
           .bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)]) <|
           .ret (.var 3) }]
    size := 1, exports := [0], ctors := commonCtors, known := commonKnown }

private def _guard_81 (_ : Unit) : Bool :=
  let (bodies, borrows, uniqs, duns, jU, jD) := Live.liveMapDeep deadParentScalarProg
  match bodies.get? 0 with
  | some c =>
    (countResetStats c).1 == 0 &&
    checkDeepOwned deadParentScalarProg bodies borrows uniqs duns jU jD
  | none => false

-- WB3: `.proj` immediately feeding `.jmp` into a `Nat`-demanding join (`NatDemand.run`) emits
-- ZERO `.inc` on the projected scalar field and passes `checkDeepOwned`!
private def projJmpNatProg : Fir.Program :=
  { funs := Src.NatMap.ofDense
      [{ key := .const 973 []
         params := [(0, .tobj)]
         vars := 10
         body :=
           .bind 1 (.ctor stateInfo [.lit (.nat 7), .lit (.nat 9)]) <|
           .jp 0 [2] false
             (.bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)]) <| .ret (.var 3))
             (.bind 4 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
              .case 4
                [ .mk boolTrueKey (.bind 5 (.proj 1 stateKey 0) <| .jmp 0 [.var 5]),
                  .mk boolFalseKey (.bind 6 (.proj 1 stateKey 1) <| .jmp 0 [.var 6]) ]
                none) }]
    size := 1, exports := [0], ctors := commonCtors, known := commonKnown }

private def _guard_82 (_ : Unit) : Bool :=
  let P' := NatDemand.run projJmpNatProg
  let (bodies, borrows, uniqs, duns, jU, jD) := Live.liveMapDeep P'
  match bodies.get? 0 with
  | some c =>
    (countResetStats c).1 == 0 &&
    checkDeepOwned P' bodies borrows uniqs duns jU jD
  | none => false

-- WB4: `UnboxProd` written-contract guard (`funHasWrittenContracts`):
-- Self-recursive `loop(n, pair, extra)` unboxes `pair` when all contracts are default `.many`,
-- but MUST skip unboxing when `fd` carries ANY written contract (e.g. `@unique` on `extra`,
-- `@borrowed`, or `@unique` result), preventing parameter-index misalignment on `fd.key`!
private def mkUnboxLoopProg (contracts : List Ixon.V3.BinderMode)
    (result : Ixon.V3.ResultMode) : Fir.Program :=
  let worker : Fir.Fun :=
    { key := .const 975 []
      params := [(0, .tobj), (1, .tobj), (2, .tobj)]
      contracts := contracts
      result := result
      vars := 12
      body :=
        .bind 3 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
        .case 3
          [ .mk boolTrueKey (.bind 4 (.proj 1 stateKey 0) <| .bind 5 (.prim .natAdd [.var 4, .var 2]) <| .ret (.var 5)),
            .mk boolFalseKey
              (.bind 6 (.proj 1 stateKey 0) <|
               .bind 7 (.proj 1 stateKey 1) <|
               .bind 8 (.prim .natAdd [.var 6, .var 7]) <|
               .bind 9 (.ctor stateInfo [.var 8, .var 7]) <|
               .bind 10 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
               .tcall 1 [.var 10, .var 9, .var 2]) ]
          none }
  let entry : Fir.Fun :=
    { key := .const 974 []
      params := [(0, .tobj)]
      vars := 6
      body :=
        .bind 1 (.ctor stateInfo [.lit (.nat 1), .lit (.nat 2)]) <|
        .bind 2 (.call 1 [.var 0, .var 1, .lit (.nat 3)]) <|
        .ret (.var 2) }
  { funs := Src.NatMap.ofDense [entry, worker]
    size := 2, exports := [0], ctors := commonCtors, known := commonKnown }

-- Control: unannotated program IS unboxed (`size` grows from 2 to 3 with worker `f2`).
private def _guard_83 (_ : Unit) : Bool :=
  (UnboxProd.run (mkUnboxLoopProg [.many, .many, .many] .shared)).size > 2
-- Guarded: written `@unique` on param 2 (after the unboxed pair!) skips `UnboxProd`, keeping arity 3!
private def _guard_84 (_ : Unit) : Bool :=
  (UnboxProd.run (mkUnboxLoopProg [.many, .many, .unique] .shared)).size == 2
-- Guarded: written `@borrowed` on param 2 skips `UnboxProd`!
private def _guard_85 (_ : Unit) : Bool :=
  (UnboxProd.run (mkUnboxLoopProg [.many, .many, .borrowed] .shared)).size == 2
-- Guarded: written `@unique` result skips `UnboxProd`!
private def _guard_86 (_ : Unit) : Bool :=
  (UnboxProd.run (mkUnboxLoopProg [.many, .many, .many] .unique)).size == 2

-- WB5: `UnboxProd` `retStep` guard: a helper returning a pair whose caller only projects field 0
-- is return-unboxed when unannotated, but skipped when `fd.result = .unique`!
private def mkRetUnboxProg (result : Ixon.V3.ResultMode) : Fir.Program :=
  let helper : Fir.Fun :=
    { key := .const 977 []
      params := [(0, .tobj)]
      contracts := [.many]
      result := result
      vars := 6
      body :=
        .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
        .bind 2 (.ctor stateInfo [.var 1, .var 0]) <|
        .ret (.var 2) }
  let entry : Fir.Fun :=
    { key := .const 976 []
      params := [(0, .tobj)]
      vars := 6
      body :=
        .bind 1 (.call 1 [.var 0]) <|
        .bind 2 (.proj 1 stateKey 0) <|
        .ret (.var 2) }
  { funs := Src.NatMap.ofDense [entry, helper]
    size := 2, exports := [0], ctors := commonCtors, known := commonKnown }

private def _guard_87 (_ : Unit) : Bool :=
  (UnboxProd.retStep (mkRetUnboxProg .shared)).size > 2
private def _guard_88 (_ : Unit) : Bool :=
  (UnboxProd.retStep (mkRetUnboxProg .unique)).size == 2

/-! ## Overnight Soundness Regression Controls (P1 #1, P1 #2, P2 #1, P2 #2) -/

-- Helper to construct a minimal `ProducedFir` for testing `--rc auto` contract gates.
private def mkTestProducedFir (src : Src.Program) (firRawOpt : Fir.Program) :
    Recheck.RcReplay.ProducedFir :=
  let fir := plainLowerFir firRawOpt
  { src
    checked := default
    lam := default
    anf := default
    fir
    rawFir := firRawOpt
    firRawOpt
    tableCert := default
    relevance := default
    mid := default
    tableDiags := #[]
    tableStats := default
    fires := default
    stages := [] }

-- (a1) P1 #1 (`.zeroRc` bypass): `badUniqZeroRc` has `!codeAllocsOrProjs` so
-- `selectRcPolicyForSrc` selects `.zeroRc`, yet `f0` passes its shared exported parameter
-- twice to `f1 (@unique x)`, VIOLATING `@unique`!
-- `verifyWrittenContractsForZeroRc` and `finishZeroRcCert` MUST refuse fail-closed with
-- `code == "assert.contract.written"` instead of silently compiling under `.zeroRc`!
private def badUniqZeroRcProg : Fir.Program :=
  let f1 : Fir.Fun :=
    { key := .const 981 []
      params := [(0, .tobj)]
      contracts := [.unique]
      result := .shared
      vars := 3
      body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)) }
  let f0 : Fir.Fun :=
    { key := .const 980 []
      params := [(0, .tobj)]
      contracts := [.many]
      result := .shared
      vars := 5
      body :=
        .bind 1 (.call 1 [.var 0]) <|
        .bind 2 (.call 1 [.var 0]) <|
        .bind 3 (.prim .natAdd [.var 1, .var 2]) <|
        .ret (.var 3) }
  { funs := Src.NatMap.ofDense [f0, f1]
    size := 2, exports := [0], ctors := commonCtors, known := commonKnown }

private def badUniqZeroRcFront : Recheck.RcReplay.ProducedFir :=
  mkTestProducedFir default badUniqZeroRcProg

private def _guard_89 (_ : Unit) : Bool :=
  selectRcPolicyForSrc badUniqZeroRcFront.src badUniqZeroRcFront.fir == .zeroRc
private def _guard_90 (_ : Unit) : Bool :=
  match Recheck.RcReplay.verifyWrittenContractsForZeroRc badUniqZeroRcFront with
    | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[unique]").length > 1
    | .ok () => false
private def _guard_91 (_ : Unit) : Bool :=
  match Recheck.RcReplay.finishZeroRcCert {} badUniqZeroRcFront with
    | .error e => e.code == "assert.contract.written"
    | .ok _ => false

-- Checkpoint 2 P1 #1 + P2 #2 controls:
-- Any program carrying enforced written `@borrowed`/`@unique` contracts is REFUSED on
-- zero-RC / immortal certs (`ixcc/cert/1`, `ixcc/opt-cert/1`) by BOTH producer guards
-- (`verifyWrittenContractsForZeroRc`, `finishZeroRcCert`, `OptReplay.finishZeroRcOptCert`)
-- AND verifier gates (`DefAsserts.ctxOfArtifact` / `DefAsserts.checkWithReading` /
-- `OptReplay.checkOptWithReading`), and routed by `RcReplay.autoPolicy` to `.plainRc`!
private def goodBorrowZeroRcFront : Recheck.RcReplay.ProducedFir :=
  mkTestProducedFir default a2Prog

private def _guard_92 (_ : Unit) : Bool :=
  Recheck.RcReplay.autoPolicy badUniqZeroRcFront == .plainRc
private def _guard_93 (_ : Unit) : Bool :=
  Recheck.RcReplay.autoPolicy goodBorrowZeroRcFront == .plainRc
private def _guard_94 (_ : Unit) : Bool :=
  match Recheck.RcReplay.verifyWrittenContractsForZeroRc goodBorrowZeroRcFront with
    | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[borrowed]").length > 1
    | .ok () => false
private def _guard_95 (_ : Unit) : Bool :=
  match Recheck.OptReplay.finishZeroRcOptCert {} badUniqZeroRcFront with
    | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[unique]").length > 1
    | .ok _ => false
private def _guard_96 (_ : Unit) : Bool :=
  match Recheck.OptReplay.finishZeroRcOptCert {} goodBorrowZeroRcFront with
    | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[borrowed]").length > 1
    | .ok _ => false

-- Positive control: unannotated scalar zero-RC program (no written `@borrowed`/`@unique` contracts)
-- selects `.zeroRc` under `autoPolicy` and passes `verifyWrittenContractsForZeroRc`!
private def unannotatedZeroRcProg : Fir.Program :=
  let f0 : Fir.Fun :=
    { key := .const 986 []
      params := [(0, .tobj)]
      contracts := [.many]
      result := .shared
      vars := 3
      body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)) }
  { funs := Src.NatMap.ofDense [f0]
    size := 1, exports := [0], ctors := commonCtors, known := commonKnown }

private def unannotatedZeroRcFront : Recheck.RcReplay.ProducedFir :=
  mkTestProducedFir default unannotatedZeroRcProg

private def _guard_97 (_ : Unit) : Bool :=
  Recheck.RcReplay.autoPolicy unannotatedZeroRcFront == .zeroRc
private def _guard_98 (_ : Unit) : Bool :=
  (Recheck.RcReplay.verifyWrittenContractsForZeroRc unannotatedZeroRcFront).isOk == true

-- Hostile forged-cert verifier controls (Checkpoint 2 P1 #1):
-- Violated written `@unique` contract `f (@unique x : Pair) := Pair.mk x x` (aliased duplication),
-- forged into a zero-RC `Recheck.Artifact` (`ixcc/cert/1`) and `OptReplay.OptArtifact` (`ixcc/opt-cert/1`)
-- with empty `asserts = .leaf`, MUST be REJECTED fail-closed at verify time (`DefAsserts.checkArtifact`,
-- `DefAsserts.checkWithReading`, and `OptReplay.checkOptWithReading`) with `code == "assert.contract.written"`!
private def forgedDupUniquePairProg : Fir.Program :=
  let dupUnique : Fir.Fun :=
    { key := .const 988 []
      params := [(0, .tobj)]
      contracts := [.unique]
      result := .shared
      vars := 3
      body := .bind 1 (.ctor stateInfo [.var 0, .var 0]) (.ret (.var 1)) }
  let entry : Fir.Fun :=
    { key := .const 987 []
      params := [(0, .tobj)]
      contracts := [.many]
      result := .shared
      vars := 5
      body :=
        .bind 1 (.ctor stateInfo [.var 0, .lit (.nat 1)]) <|
        .bind 2 (.call 1 [.var 1]) <|
        .bind 3 (.ctor stateInfo [.var 2, .var 1]) <|
        .ret (.var 3) }
  { funs := Src.NatMap.ofDense [entry, dupUnique]
    size := 2, exports := [0], ctors := commonCtors, known := commonKnown }

private def mkForgedZeroRcArtifact? (fir : Fir.Program) : Option Recheck.Artifact :=
  let own := Own.immortal fir
  let cfg := Cfg.lower own
  match Rt.lower { names := ["entry"] } cfg with
  | .error _ => none
  | .ok lowered =>
    match Backend.compile lowered.program (lowered.config (.ixir1Policy default 1 1)) with
    | .error _ => none
    | .ok backend =>
      some {
        src := default, checked := default, lam := default, anf := default,
        fir, own, cfg, lowered,
        xv := { funcs := #[], main := 0 },
        xl := { funcs := #[], main := 0 },
        backend, roots := [] }

private def mkForgedZeroRcOptArtifact? (fir : Fir.Program) : Option Recheck.OptReplay.OptArtifact :=
  let own := Own.immortal fir
  let cfg := Cfg.lower own
  match Rt.lower { names := ["entry"] } cfg with
  | .error _ => none
  | .ok lowered =>
    let optLir := Lir.Opt.run lowered.program
    match Backend.compile optLir (lowered.config (.ixir1Policy default 1 Recheck.optPassPolicy)) with
    | .error _ => none
    | .ok backend =>
      some {
        front := {
          src := default, checked := default, lam := default, anf := default,
          fir, own, cfg, lowered },
        optLir,
        xv := { funcs := #[], main := 0 },
        xl := { funcs := #[], main := 0 },
        backend, roots := [] }

private def emptyReading : Src.KernelFront.Reading := default

-- Forged `ixcc/cert/1` (`DefAsserts.checkArtifact` + `DefAsserts.checkWithReading`) rejects
-- `f (@unique x : Pair) := Pair.mk x x`, `badUniqZeroRcProg`, AND `a2Prog` (`@borrowed`)!
private def _guard_99 (_ : Unit) : Bool :=
  match mkForgedZeroRcArtifact? forgedDupUniquePairProg with
    | some art =>
      match Recheck.DefAsserts.checkArtifact .leaf art (some []),
            Recheck.DefAsserts.checkWithReading emptyReading art default with
      | .error e1, .error e2 =>
        e1.code == "assert.contract.written" && (e1.message.splitOn "@[unique]").length > 1 &&
        e2.code == "assert.contract.written" && (e2.message.splitOn "@[unique]").length > 1
      | _, _ => false
    | none => false
private def _guard_100 (_ : Unit) : Bool :=
  match mkForgedZeroRcArtifact? badUniqZeroRcProg with
    | some art =>
      match Recheck.DefAsserts.checkWithReading emptyReading art default with
      | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[unique]").length > 1
      | .ok () => false
    | none => false
private def _guard_101 (_ : Unit) : Bool :=
  match mkForgedZeroRcArtifact? a2Prog with
    | some art =>
      match Recheck.DefAsserts.checkWithReading emptyReading art default with
      | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[borrowed]").length > 1
      | .ok () => false
    | none => false

-- Forged `ixcc/opt-cert/1` (`OptReplay.checkOptWithReading`) rejects ALL THREE fail-closed!
private def _guard_102 (_ : Unit) : Bool :=
  match mkForgedZeroRcOptArtifact? forgedDupUniquePairProg with
    | some art =>
      match Recheck.OptReplay.checkOptWithReading emptyReading art
          { base := default, trace := default } with
      | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[unique]").length > 1
      | .ok () => false
    | none => false
private def _guard_103 (_ : Unit) : Bool :=
  match mkForgedZeroRcOptArtifact? badUniqZeroRcProg with
    | some art =>
      match Recheck.OptReplay.checkOptWithReading emptyReading art
          { base := default, trace := default } with
      | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[unique]").length > 1
      | .ok () => false
    | none => false
private def _guard_104 (_ : Unit) : Bool :=
  match mkForgedZeroRcOptArtifact? a2Prog with
    | some art =>
      match Recheck.OptReplay.checkOptWithReading emptyReading art
          { base := default, trace := default } with
      | .error e => e.code == "assert.contract.written" && (e.message.splitOn "@[borrowed]").length > 1
      | .ok () => false
    | none => false

-- Even on plain-RC (`ixcc/rc-cert/2`), `f (@unique x : Pair) := Pair.mk x x` fails `DefAsserts.check`
-- with `code == "assert.contract.written"` (violated `@unique` is NEVER accepted on ANY route)!
private def _guard_105 (_ : Unit) : Bool :=
  match buildLiveRcCtxs forgedDupUniquePairProg true with
    | some (preCtx, postCtx) =>
      match Recheck.DefAsserts.check preCtx .leaf none,
            Recheck.DefAsserts.check postCtx .leaf none with
      | .error e1, .error e2 =>
        e1.code == "assert.contract.written" && (e1.message.splitOn "@[unique]").length > 1 &&
        e2.code == "assert.contract.written" && (e2.message.splitOn "@[unique]").length > 1
      | _, _ => false
    | none => false

-- Positive verifier controls: unannotated zero-RC `ixcc/cert/1` and `ixcc/opt-cert/1` PASS
-- `DefAsserts.checkWithReading` and `OptReplay.checkOptWithReading`!
private def _guard_106 (_ : Unit) : Bool :=
  match mkForgedZeroRcArtifact? unannotatedZeroRcProg with
    | some art => (Recheck.DefAsserts.checkWithReading emptyReading art default).isOk
    | none => false
private def _guard_107 (_ : Unit) : Bool :=
  match mkForgedZeroRcOptArtifact? unannotatedZeroRcProg with
    | some art =>
      (Recheck.OptReplay.checkOptWithReading emptyReading art
        { base := default, trace := default }).isOk
    | none => false

-- (a2) P1 #1 (`withPlainRcProposal` pre-check immortal fallback):
-- A program outside `contractProgramDomain` (ctor with `nscalar := 1`) carrying a written
-- `@unique` contract MUST throw `code == "assert.contract.written"` (so `--rc auto` refuses
-- fail-closed without immortal fallback), while the same program WITHOUT written contracts
-- still throws `code == "own.plain"` (permitting immortal fallback).
private def badDomainCtor : Fir.CtorInfo :=
  { key := stateKey, tag := 0, nobj := 1, nscalar := 1, fieldKinds := [.shared] }

private def mkBadDomainProg (contracts : List Ixon.V3.BinderMode) : Fir.Program :=
  let f1 : Fir.Fun :=
    { key := .const 983 []
      params := [(0, .tobj)]
      contracts := contracts
      result := .shared
      vars := 4
      body := .bind 1 (.ctor badDomainCtor [.var 0]) (.ret (.var 1)) }
  let f0 : Fir.Fun :=
    { key := .const 982 []
      params := [(0, .tobj)]
      contracts := [.many]
      result := .shared
      vars := 4
      body := .bind 1 (.call 1 [.var 0]) (.ret (.var 1)) }
  { funs := Src.NatMap.ofDense [f0, f1]
    size := 2, exports := [0], ctors := commonCtors, known := commonKnown }

private def _guard_108 (_ : Unit) : Bool :=
  match Recheck.RcReplay.withPlainRcProposal
      (mkTestProducedFir default (mkBadDomainProg [.unique])) (fun _ _ => .ok ()) with
    | .error e => e.code == "assert.contract.written" && e.code.startsWith "assert."
    | .ok _ => false
private def _guard_109 (_ : Unit) : Bool :=
  match Recheck.RcReplay.withPlainRcProposal
      (mkTestProducedFir default (mkBadDomainProg [.many])) (fun _ _ => .ok ()) with
    | .error e => e.code == "own.plain" && !e.code.startsWith "assert."
    | .ok _ => false

-- (b) P1 #2: Written `@borrowed`/`@unique` parameter contracts on lifted `.lam` functions
-- survive `FirOpt.run` (`plainLowerFir`) via `enrichWrittenContractsFrom` using `front.anf`,
-- so a forged certificate with empty borrows/uniqs is REJECTED fail-closed!
private def liftedLamAnf : Anf.Program :=
  let g0 : Anf.GDef :=
    { key := .const 984 [], ps := [.many], result := .shared, body := .ret (.lit (.nat 0)) }
  let g1 : Anf.GDef :=
    { key := .lam (.const 984 []) [0], ps := [.many, .borrowed], result := .shared,
      body := .ret (.lit (.nat 0)) }
  let g2 : Anf.GDef :=
    { key := .lam (.const 984 []) [1], ps := [.unique], result := .shared,
      body := .ret (.lit (.nat 0)) }
  { globals := Src.NatMap.ofDense [g0, g1, g2], size := 3, roots := [0],
    ctors := commonCtors, known := commonKnown }

private def liftedLamFirStripped : Fir.Program :=
  let f0 : Fir.Fun :=
    { key := .const 984 [], params := [(0, .tobj)], contracts := [], result := .shared,
      vars := 2, body := .ret (.lit (.nat 0)) }
  let f1 : Fir.Fun :=
    { key := .lam (.const 984 []) [0], params := [(0, .tobj), (1, .tobj)],
      contracts := [], result := .shared, vars := 3, body := .ret (.lit (.nat 0)) }
  let f2 : Fir.Fun :=
    { key := .lam (.const 984 []) [1], params := [(0, .tobj)],
      contracts := [], result := .shared, vars := 2, body := .ret (.lit (.nat 0)) }
  { funs := Src.NatMap.ofDense [f0, f1, f2], size := 3, exports := [0],
    ctors := commonCtors, known := commonKnown }

private def liftedLamEnriched : Fir.Program :=
  enrichWrittenContractsFrom default liftedLamAnf liftedLamFirStripped

private def _guard_110 (_ : Unit) : Bool :=
  (liftedLamEnriched.fun? 1).map (·.contracts) == some [.many, .borrowed]
private def _guard_111 (_ : Unit) : Bool :=
  (liftedLamEnriched.fun? 2).map (·.contracts) == some [.unique]
-- Forged cert omitting lifted `.lam` `@borrowed` is rejected fail-closed!
private def _guard_112 (_ : Unit) : Bool :=
  match writtenHonouredE liftedLamEnriched .leaf (Src.NatMap.insert .leaf 2 ([true], false)) with
    | .error msg => (msg.splitOn "function f1 (constant 984) parameter 1").length > 1 && (msg.splitOn "@[borrowed]").length > 1
    | .ok () => false
-- Forged cert omitting lifted `.lam` `@unique` is rejected fail-closed!
private def _guard_113 (_ : Unit) : Bool :=
  match writtenHonouredE liftedLamEnriched (Src.NatMap.insert .leaf 1 [false, true]) .leaf with
    | .error msg => (msg.splitOn "function f2 (constant 984) parameter 0").length > 1 && (msg.splitOn "@[unique]").length > 1
    | .ok () => false
-- Honoured lifted `.lam` contracts ARE accepted!
private def _guard_114 (_ : Unit) : Bool :=
  (writtenHonouredE liftedLamEnriched
      (Src.NatMap.insert .leaf 1 [false, true])
      (Src.NatMap.insert .leaf 2 ([true], false))).isOk == true

-- (c) P2 #1: Inner `.lam` nested inside a parent constant with `@unique` return mode does NOT
-- blindly inherit the parent's `@unique` return (avoiding false rejection of non-unique helpers).
private def uniqParentSrc : Src.Program :=
  let uniqRetType : Src.Term :=
    .pi { mode := { result := .unique } } (.sort .zero) (.sort .zero)
  let entry : Src.ConstEntry :=
    { ref := default
      addr := default
      decl := .defn .defn .safe 0 uniqRetType (.lam {} (.sort .zero) (.var 0)) }
  { (default : Src.Program) with consts := Src.NatMap.insert .leaf 985 entry }

private def innerLamInUniqParentFir : Fir.Program :=
  let parent : Fir.Fun :=
    { key := .const 985 [], params := [(0, .tobj)], contracts := [], result := .shared,
      vars := 2, body := .ret (.var 0) }
  let innerLam : Fir.Fun :=
    { key := .lam (.const 985 []) [0], params := [(0, .tobj)], contracts := [], result := .shared,
      vars := 2, body := .ret (.var 0) }
  { funs := Src.NatMap.ofDense [parent, innerLam], size := 2, exports := [0],
    ctors := commonCtors, known := commonKnown }

private def _guard_115 (_ : Unit) : Bool :=
  srcKeyResult uniqParentSrc (.const 985 []) == .unique
private def _guard_116 (_ : Unit) : Bool :=
  srcKeyResult uniqParentSrc (.lam (.const 985 []) [0]) == .shared
private def _guard_117 (_ : Unit) : Bool :=
  progKeyResult uniqParentSrc innerLamInUniqParentFir (.lam (.const 985 []) [0]) == .shared
-- Parent has `retU = true`, inner `.lam` has `retU = false` -> MUST be accepted (no false reject)!
private def _guard_118 (_ : Unit) : Bool :=
  (writtenHonouredE (enrichWrittenContractsFrom uniqParentSrc default innerLamInUniqParentFir)
      .leaf (Src.NatMap.insert .leaf 0 ([], true))).isOk == true

-- (d) P2 #2: `UnboxProd.makeWorker` assigns `.spec fd.key (unboxSpecArgs ...)` so Pi-type-only
-- written contracts on shifted parameters remain index-aligned on the worker AND `gkeyOrigin?`
-- preserves the originating `Src.CId` for `DefAsserts`.
private def piOnlyContractSrc : Src.Program :=
  let ty : Src.Term :=
    .pi {} (.sort .zero)
      (.pi {} (.sort .zero)
        (.pi { mode := Ixon.V3.AllMode.unique } (.sort .zero) (.sort .zero)))
  let entry : Src.ConstEntry :=
    { ref := default
      addr := default
      decl := .defn .defn .safe 0 ty (.sort .zero) }
  { (default : Src.Program) with consts := Src.NatMap.insert .leaf 975 entry }

private def unboxedPiProg : Fir.Program :=
  UnboxProd.run (mkUnboxLoopProg [] .shared)

private def _guard_119 (_ : Unit) : Bool :=
  match unboxedPiProg.fun? 2 with
    | some worker =>
      worker.params.length == 4 &&
      srcKeyContracts piOnlyContractSrc worker.key == [.many, .many, .many, .unique] &&
      Recheck.DefAsserts.gkeyOrigin? worker.key == some 975
    | none => false

/-! ## Checkpoint 3 P1: ANF `cert.mid` Inline/Prune Protection for Written Contracts -/

/-- info: 'IxCC.Recheck.DefAsserts.checkInlineRoundCallees_no_written_inline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkInlineRoundCallees_no_written_inline

/-- info: 'IxCC.Recheck.DefAsserts.checkPreAnfLoop_written_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.DefAsserts.checkPreAnfLoop_written_survives

-- Hostile forged-cert P1 test:
-- Source program with root `entry` (CId 990) calling non-recursive helper `f` (CId 991)
-- carrying a violated `@unique` contract (`def f (@unique x : Pair) : Pair := Pair.mk x x`)
-- and empty `DefAsserts` (`emptyReading`).
-- A forged cert with `cert.mid.steps := [.inline [(0, [1])]]` inlines `f` into `entry` and
-- prunes `f` so surviving `anf`/`fir` have only `entry` (size 1).
-- Verifier MUST reject fail-closed with `code == "assert.contract.written"` across all routes!
private def mkSimpleConstEntry (ty val : Src.Term) : Src.ConstEntry :=
  { ref := default, addr := default, decl := .defn .defn .safe 0 ty val }

private def midBypassSrc : Src.Program :=
  let entryTy : Src.Term := .pi {} (.sort .zero) (.sort .zero)
  let entryVal : Src.Term := .lam {} (.sort .zero) (.var 0)
  let badTy : Src.Term := .pi { mode := Ixon.V3.AllMode.unique } (.sort .zero) (.sort .zero)
  let badVal : Src.Term := .lam { mode := Ixon.V3.AllMode.unique } (.sort .zero) (.var 0)
  let cs := (Src.NatMap.insert .leaf 990 (mkSimpleConstEntry entryTy entryVal)).insert
    991 (mkSimpleConstEntry badTy badVal)
  { (default : Src.Program) with consts := cs, roots := [(default, 990)] }

private def midBypassLam : Lam.Program :=
  -- g0: entry (x) := let p := state(x, 1) in let r := f p in state(r, p)
  let entryG : Lam.Global :=
    { key := .const 990 []
      result := .shared
      body :=
        .lam .strict .many
          (.letE (.value .many) (.con stateKey [.var 0, .lit (.nat 1)])
            (.letE (.value .many) (.app (.glob 1) (.var 0) .strict)
              (.con stateKey [.var 0, .var 1]))) }
  -- g1: f (@unique x) := state(x, x)  -- VIOLATES @unique!
  let badG : Lam.Global :=
    { key := .const 991 []
      result := .shared
      body := .lam .strict .unique (.con stateKey [.var 0, .var 0]) }
  { globals := Src.NatMap.ofDense [entryG, badG]
    size := 2, roots := [0], ctors := commonCtors, known := commonKnown }

private def forgedInlineMid : Anf.Pipeline.Cert :=
  { steps := [.inline [(0, [1])]] }

-- Confirm the attack actually erases `f` in raw ANF/FIR if unchecked:
private def forgedInlinedAnf? : Option Anf.Program :=
  (Anf.Pipeline.run forgedInlineMid midBypassLam).toOption

private def _guard_120 (_ : Unit) : Bool :=
  match forgedInlinedAnf? with
    | some anf =>
      anf.size == 1 &&
      match Fir.lower anf with
      | .ok fir =>
        fir.size == 1 &&
        (writtenHonouredE (enrichWrittenContractsFrom midBypassSrc anf fir) .leaf .leaf).isOk
      | .error _ => false
    | none => false

-- Build forged artifacts (zero-RC `ixcc/cert/1`, opt `ixcc/opt-cert/1`, and plain-RC
-- `ixcc/rc-cert/2`) from the inlined/pruned `forgedInlinedAnf?`:
private def mkMidForgedZeroArtifact? : Option Recheck.Artifact :=
  match forgedInlinedAnf? with
  | none => none
  | some anf =>
    match Fir.lower anf with
    | .error _ => none
    | .ok fir =>
      let own := Own.immortal fir
      let cfg := Cfg.lower own
      match Rt.lower { names := ["entry"] } cfg with
      | .error _ => none
      | .ok lowered =>
        match Backend.compile lowered.program (lowered.config (.ixir1Policy default 1 1)) with
        | .error _ => none
        | .ok backend =>
          some {
            src := midBypassSrc, checked := default, lam := midBypassLam, anf,
            fir, own, cfg, lowered,
            xv := { funcs := #[], main := 0 },
            xl := { funcs := #[], main := 0 },
            backend, roots := [] }

private def mkMidForgedOptArtifact? : Option Recheck.OptReplay.OptArtifact :=
  match mkMidForgedZeroArtifact? with
  | none => none
  | some a =>
    let optLir := Lir.Opt.run a.lowered.program
    match Backend.compile optLir (a.lowered.config (.ixir1Policy default 1 Recheck.optPassPolicy)) with
    | .error _ => none
    | .ok backend =>
      some {
        front := {
          src := a.src, checked := a.checked, lam := a.lam, anf := a.anf,
          fir := a.fir, own := a.own, cfg := a.cfg, lowered := a.lowered },
        optLir,
        xv := { funcs := #[], main := 0 },
        xl := { funcs := #[], main := 0 },
        backend, roots := [] }

-- (1) Direct `checkMidNoUnsafeInline` rejects the forged inline step with empty `asserts`!
private def _guard_121 (_ : Unit) : Bool :=
  match Recheck.DefAsserts.checkMidNoUnsafeInline .leaf midBypassSrc midBypassLam forgedInlineMid with
    | .error e => e.code == "assert.contract.written"
    | .ok () => false

-- (2) `checkArtifact` (via `checkPreAnfAsserts`, even WITHOUT `cert.mid`) AND `checkWithReading`
-- (`ixcc/cert/1`) both reject fail-closed with `code == "assert.contract.written"`!
private def _guard_122 (_ : Unit) : Bool :=
  match mkMidForgedZeroArtifact? with
    | some art =>
      let cert : Recheck.Cert := { mid := forgedInlineMid }
      match Recheck.DefAsserts.checkArtifact .leaf art (some []),
            Recheck.DefAsserts.checkWithReading emptyReading art cert with
      | .error e1, .error e2 =>
        e1.code == "assert.contract.written" && e2.code == "assert.contract.written"
      | _, _ => false
    | none => false

-- (3) `OptReplay.checkOptWithReading` (`ixcc/opt-cert/1`) rejects BOTH with `forgedInlineMid`
-- AND even if `cert.mid` were empty (via `checkPreAnfAsserts`)!
private def _guard_123 (_ : Unit) : Bool :=
  match mkMidForgedOptArtifact? with
    | some art =>
      match Recheck.OptReplay.checkOptWithReading emptyReading art
              { base := { mid := forgedInlineMid }, trace := default },
            Recheck.OptReplay.checkOptWithReading emptyReading art
              { base := default, trace := default } with
      | .error e1, .error e2 =>
        e1.code == "assert.contract.written" && e2.code == "assert.contract.written"
      | _, _ => false
    | none => false

-- (4) Plain-RC route (`DefAsserts.check` with `lam := some midBypassLam` on the inlined/pruned FIR)
-- rejects fail-closed via `checkPreAnfAsserts` with `code == "assert.contract.written"`!
private def _guard_124 (_ : Unit) : Bool :=
  match forgedInlinedAnf? with
    | some anf =>
      match Fir.lower anf with
      | .ok fir =>
        match buildLiveRcCtxs fir false with
        | some (preCtx, _) =>
          let ctx : Recheck.DefAsserts.CheckCtx :=
            { preCtx with
              lam := some midBypassLam
              writtenOrigins := Recheck.DefAsserts.writtenContractOrigins midBypassSrc }
          match Recheck.DefAsserts.check ctx .leaf none with
          | .error e => e.code == "assert.contract.written"
          | .ok () => false
        | none => false
      | .error _ => false
    | none => false

-- (5) Producer guard (`Recheck.withAssertedNoInline`) puts `991` into `noInlineOrigins` even when
-- `asserts` is empty, so honest `Anf.Pipeline.produce` NEVER inlines/prunes `f`!
private def _guard_125 (_ : Unit) : Bool :=
  (Recheck.withAssertedNoInline emptyReading midBypassSrc {}).inline.noInlineOrigins.contains 991 == true
private def _guard_126 (_ : Unit) : Bool :=
  match Anf.Pipeline.produce (Recheck.withAssertedNoInline emptyReading midBypassSrc {}) midBypassLam with
    | .ok tr =>
      match Anf.Pipeline.run tr.cert midBypassLam with
      | .ok anf => anf.size == 2
      | .error _ => false
    | .error _ => false

-- Positive control: valid helper `bump (@unique s : Pair) : @unique Pair := state(s.0 + 1, s.1)`
-- with empty `asserts` (`emptyReading`) survives `Anf.Pipeline.produce (withAssertedNoInline ...)`,
-- survives `Own.Plain.FirOpt.runRaw` (`SmallInline` does NOT inline/stub it), AND passes BOTH
-- `DefAsserts.checkMidNoUnsafeInline` AND plain-RC `DefAsserts.check`!
private def validMidSrc : Src.Program :=
  let entryTy : Src.Term := .pi {} (.sort .zero) (.sort .zero)
  let entryVal : Src.Term := .lam {} (.sort .zero) (.var 0)
  let bumpTy : Src.Term :=
    .pi { mode := { input := .unique, result := .unique } } (.sort .zero) (.sort .zero)
  let bumpVal : Src.Term := .lam { mode := Ixon.V3.AllMode.unique } (.sort .zero) (.var 0)
  let cs := (Src.NatMap.insert .leaf 992 (mkSimpleConstEntry entryTy entryVal)).insert
    993 (mkSimpleConstEntry bumpTy bumpVal)
  { (default : Src.Program) with consts := cs, roots := [(default, 992)] }

private def validMidLam : Lam.Program :=
  -- g0: entry (x) := let p := state(x, 5) in let p' := bump p in proj stateKey 0 p'
  let entryG : Lam.Global :=
    { key := .const 992 []
      result := .shared
      body :=
        .lam .strict .many
          (.letE (.value .many) (.con stateKey [.var 0, .lit (.nat 5)])
            (.letE (.value .many) (.app (.glob 1) (.var 0) .strict)
              (.proj stateKey 0 (.var 0)))) }
  -- g1: bump (@unique s) : @unique Pair := case s of stateKey (a, b) => state(a + 1, b)
  let bumpG : Lam.Global :=
    { key := .const 993 []
      result := .unique
      body :=
        .lam .strict .unique
          (.case (.var 0)
            [ .mk stateKey 2
                (.con stateKey [.prim .natAdd [.var 1, .lit (.nat 1)], .var 0]) ]
            none) }
  { globals := Src.NatMap.ofDense [entryG, bumpG]
    size := 2, roots := [0], ctors := commonCtors, known := commonKnown }

private def validMidPositiveOk : Bool :=
  let budgets := Recheck.withAssertedNoInline emptyReading validMidSrc {}
  match Anf.Pipeline.produce budgets validMidLam with
  | .error _ => false
  | .ok tr =>
    if !(Recheck.DefAsserts.checkMidNoUnsafeInline .leaf validMidSrc validMidLam tr.cert).isOk then false
    else
      match Anf.Pipeline.run tr.cert validMidLam with
      | .error _ => false
      | .ok anf =>
        if anf.size != 2 then false
        else
          match Fir.lower anf with
          | .error _ => false
          | .ok rawFir =>
            let optRawFir := Own.Plain.FirOpt.runRaw .leaf rawFir
            let optFir := plainLowerFir optRawFir
            let enrichedFir := enrichWrittenContractsFrom validMidSrc anf optFir
            match buildLiveRcCtxs enrichedFir false with
            | none => false
            | some (preCtx, postCtx) =>
              let wOrigins := Recheck.DefAsserts.writtenContractOrigins validMidSrc
              let preCtx' : Recheck.DefAsserts.CheckCtx :=
                { preCtx with lam := some validMidLam, writtenOrigins := wOrigins }
              let postCtx' : Recheck.DefAsserts.CheckCtx :=
                { postCtx with lam := some validMidLam, writtenOrigins := wOrigins }
              (Recheck.DefAsserts.check preCtx' .leaf none).isOk &&
              (Recheck.DefAsserts.check postCtx' .leaf none).isOk

private def _guard_127 (_ : Unit) : Bool :=
  validMidPositiveOk == true

/-! ## `DefAsserts` gate outcomes on array-free programs

`lowerUnifiedAuto` lowers every program through `ArrayPublic.lower`, and the `@[no_rc]` and
`@[no_alloc]` gates decide over the raw counted program that lowering is given. Each program here
has no array primitive. -/

private def allAsserts (F : Fir.Program) (a : _root_.Ixon.DefAsserts) :
    Src.NatMap _root_.Ixon.DefAsserts :=
  F.funs.toList.foldl (fun m (_, fd) => match fd.key with
    | .const c _ => m.insert c a
    | _ => m) .leaf

private def arrayFree (F : Fir.Program) : Bool :=
  !(plainLowerFir (withTightVars F)).hasArrPrim

private def gateCodes (F : Fir.Program) (useDeep : Bool) (a : _root_.Ixon.DefAsserts) :
    Option (String × String) :=
  (buildLiveRcCtxs F useDeep).map fun (pre, post) =>
    let code (ctx : Recheck.DefAsserts.CheckCtx) :=
      match Recheck.DefAsserts.check ctx (allAsserts F a) none with
      | .ok _ => "ok"
      | .error e => e.code
    (code pre, code post)

-- Accepted: the struct update reuses its argument's cell statically; `@[no_rc]` on every function
-- holds on `--rc on` and `--rc on --opt`.
private def _guard_128 (_ : Unit) : Bool :=
  arrayFree structUpdProg == true
private def _guard_129 (_ : Unit) : Bool :=
  gateCodes structUpdProg true noRcAssert == some ("ok", "ok")

-- Refused: without contracts the list reversal counts and allocates; `@[no_rc]` and `@[no_alloc]`
-- on every function are refused on both routes.
private def _guard_130 (_ : Unit) : Bool :=
  arrayFree listRevPlainProg == true
private def _guard_131 (_ : Unit) : Bool :=
  gateCodes listRevPlainProg false noRcAssert == some ("assert.no_rc", "assert.no_rc")
private def _guard_132 (_ : Unit) : Bool :=
  gateCodes listRevPlainProg false noAllocAssert == some ("assert.no_alloc", "assert.no_alloc")
private def _guard_133 (_ : Unit) : Bool :=
  arrayFree treePlainProg == true
private def _guard_134 (_ : Unit) : Bool :=
  gateCodes treePlainProg false noRcAssert == some ("assert.no_rc", "assert.no_rc")


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.ContractTests"
  r.check "L228" (_guard_1 ())
  r.check "L229" (_guard_2 ())
  r.check "L230" (_guard_3 ())
  r.check "L231" (_guard_4 ())
  r.check "L234" (_guard_5 ())
  r.check "L235" (_guard_6 ())
  r.check "L239" (_guard_7 ())
  r.check "L240" (_guard_8 ())
  r.check "L241" (_guard_9 ())
  r.check "L242" (_guard_10 ())
  r.check "L243" (_guard_11 ())
  r.check "L252" (_guard_12 ())
  r.check "L307" (_guard_13 ())
  r.check "L308" (_guard_14 ())
  r.check "L309" (_guard_15 ())
  r.check "L310" (_guard_16 ())
  r.check "L311" (_guard_17 ())
  r.check "L312" (_guard_18 ())
  r.check "L367" (_guard_19 ())
  r.check "L368" (_guard_20 ())
  r.check "L371" (_guard_21 ())
  r.check "L372" (_guard_22 ())
  r.check "L373" (_guard_23 ())
  r.check "L374" (_guard_24 ())
  r.check "L375" (_guard_25 ())
  r.check "L376" (_guard_26 ())
  r.check "L378" (_guard_27 ())
  r.check "L388" (_guard_28 ())
  r.check "L445" (_guard_29 ())
  r.check "L446" (_guard_30 ())
  r.check "L447" (_guard_31 ())
  r.check "L448" (_guard_32 ())
  r.check "L449" (_guard_33 ())
  r.check "L450" (_guard_34 ())
  r.check "L451" (_guard_35 ())
  r.check "L453" (_guard_36 ())
  r.check "L459" (_guard_37 ())
  r.check "L464" (_guard_38 ())
  r.check "L470" (_guard_39 ())
  r.check "L481" (_guard_40 ())
  r.check "L487" (_guard_41 ())
  r.check "L499" (_guard_42 ())
  r.check "L505" (_guard_43 ())
  r.check "L511" (_guard_44 ())
  r.check "L523" (_guard_45 ())
  r.check "L532" (_guard_46 ())
  r.check "L553" (_guard_47 ())
  r.check "L562" (_guard_48 ())
  r.check "L575" (_guard_49 ())
  r.check "L583" (_guard_50 ())
  r.check "L635" (_guard_51 ())
  r.check "L636" (_guard_52 ())
  r.check "L656" (_guard_53 ())
  r.check "L657" (_guard_54 ())
  r.check "L671" (_guard_55 ())
  r.check "L672" (_guard_56 ())
  r.check "L704" (_guard_57 ())
  r.check "L707" (_guard_58 ())
  r.check "L709" (_guard_59 ())
  r.check "L729" (_guard_60 ())
  r.check "L731" (_guard_61 ())
  r.check "L736" (_guard_62 ())
  r.check "L855" (_guard_63 ())
  r.check "L868" (_guard_64 ())
  r.check "L869" (_guard_65 ())
  r.check "L870" (_guard_66 ())
  r.check "L871" (_guard_67 ())
  r.check "L910" (_guard_68 ())
  r.check "L916" (_guard_69 ())
  r.check "L929" (_guard_70 ())
  r.check "L942" (_guard_71 ())
  r.check "L952" (_guard_72 ())
  r.check "L972" (_guard_73 ())
  r.check "L982" (_guard_74 ())
  r.check "L1015" (_guard_75 ())
  r.check "L1033" (_guard_76 ())
  r.check "L1034" (_guard_77 ())
  r.check "L1035" (_guard_78 ())
  r.check "L1081" (_guard_79 ())
  r.check "L1097" (_guard_80 ())
  r.check "L1120" (_guard_81 ())
  r.check "L1146" (_guard_82 ())
  r.check "L1191" (_guard_83 ())
  r.check "L1193" (_guard_84 ())
  r.check "L1195" (_guard_85 ())
  r.check "L1197" (_guard_86 ())
  r.check "L1223" (_guard_87 ())
  r.check "L1224" (_guard_88 ())
  r.check "L1277" (_guard_89 ())
  r.check "L1278" (_guard_90 ())
  r.check "L1281" (_guard_91 ())
  r.check "L1294" (_guard_92 ())
  r.check "L1295" (_guard_93 ())
  r.check "L1296" (_guard_94 ())
  r.check "L1299" (_guard_95 ())
  r.check "L1302" (_guard_96 ())
  r.check "L1322" (_guard_97 ())
  r.check "L1323" (_guard_98 ())
  r.check "L1391" (_guard_99 ())
  r.check "L1400" (_guard_100 ())
  r.check "L1406" (_guard_101 ())
  r.check "L1414" (_guard_102 ())
  r.check "L1421" (_guard_103 ())
  r.check "L1428" (_guard_104 ())
  r.check "L1438" (_guard_105 ())
  r.check "L1450" (_guard_106 ())
  r.check "L1453" (_guard_107 ())
  r.check "L1485" (_guard_108 ())
  r.check "L1489" (_guard_109 ())
  r.check "L1525" (_guard_110 ())
  r.check "L1526" (_guard_111 ())
  r.check "L1528" (_guard_112 ())
  r.check "L1532" (_guard_113 ())
  r.check "L1536" (_guard_114 ())
  r.check "L1561" (_guard_115 ())
  r.check "L1562" (_guard_116 ())
  r.check "L1563" (_guard_117 ())
  r.check "L1565" (_guard_118 ())
  r.check "L1585" (_guard_119 ())
  r.check "L1646" (_guard_120 ())
  r.check "L1698" (_guard_121 ())
  r.check "L1704" (_guard_122 ())
  r.check "L1716" (_guard_123 ())
  r.check "L1729" (_guard_124 ())
  r.check "L1748" (_guard_125 ())
  r.check "L1749" (_guard_126 ())
  r.check "L1822" (_guard_127 ())
  r.check "L1850" (_guard_128 ())
  r.check "L1851" (_guard_129 ())
  r.check "L1855" (_guard_130 ())
  r.check "L1856" (_guard_131 ())
  r.check "L1857" (_guard_132 ())
  r.check "L1858" (_guard_133 ())
  r.check "L1859" (_guard_134 ())
  r.finish

end IxCCTests.Own.Plain.ContractTests
