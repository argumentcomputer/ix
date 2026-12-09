import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.Auto
import IxCC.Cfg.Rc.Proof.Deep.ControlSteps

/-! # Count-Free Static `free` Lowering Tests (`IxCCTests.Own.Plain.StaticFreeTests`)

Verifies end-to-end count-free static `free` lowering for deep-uniqueness (`checkDeepOwned`)
programs:
1. Axiom fences for `Rt.Rc.Gen.freeDeep`, `Rt.Rc.Gen.freeLeaf`, `DropDeep.collectProgram_sound`,
   `StaticFree.{inlineProgram_sim_clock,pruneDeadStaticFree_sim}`, and
   `Cfg.Rc.Native.Spec.{deep_public_entry_eval_sim,deep_numeric_entry}`.
2. Structural refcount-word hygiene of `Rt.Rc.Gen.freeLeaf` and `Rt.Rc.Gen.freeDeep` (zero live-cell
   refcount reads/tests/writes).
3. End-to-end `Cfg.Rc.Public.lowerAuto` LIR verification & comparison against `ArrayPublic.lower`
   across:
   - `dun` tree drop (`.dec` → inlined `tnz` + direct `rt_rc_free_deep`, 0 `rt_rc_dec` calls, 0 `+4`
     refcount accesses in source functions);
   - static-unique `.dropSlot` → inlined count-free `freeLeaf` (0 `rt_rc_dec` calls, 0 `freeLeaf`
     calls, 0 `+4` refcount accesses);
   - `dun` static-unique `.reset` with a dead pointer field → inlined `resetD` calling
     `rt_rc_free_deep` (0 `rt_rc_dec` calls, 0 `+4` refcount accesses);
   - A1-style linear state-machine loop (`step (@unique s) (@unique m) : @unique State`) →
     0 `rt_rc_inc` calls, 0 `rt_rc_dec` calls, 0 `+4` refcount accesses in source functions;
   - mixed dynamic + `dun` function → dynamic `.dec` retains refcounted decrement while `dun` `.dec`
     lowers to `rt_rc_free_deep`. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.StaticFreeTests

open IxCC IxCC.Own.Plain IxCC.Cfg.Rc

/-! ## 1. Axiom fences -/

/-- info: 'IxCC.Rt.Rc.Gen.freeDeep_caller_complete_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.freeDeep_caller_complete_frame

/-- info: 'IxCC.Rt.Rc.Gen.freeLeaf_caller_complete_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.freeLeaf_caller_complete_frame

/-- info: 'IxCC.Cfg.Rc.DropDeep.collectProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropDeep.collectProgram_sound

/-- info: 'IxCC.Cfg.Rc.StaticFree.inlineProgram_sim_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.StaticFree.inlineProgram_sim_clock

/-- info: 'IxCC.Cfg.Rc.StaticFree.pruneDeadStaticFree_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.StaticFree.pruneDeadStaticFree_eval_eq

/-- info: 'IxCC.Cfg.Rc.Native.Spec.deep_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.deep_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Native.Spec.deep_numeric_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Native.Spec.deep_numeric_entry

/-! ## 2. LIR inspection helpers & runtime refcount-word hygiene -/

private def isRefcountAccess (s : Lir.Stmt) : Bool :=
  match s with
  | .assign _ (.load .w32 _ addr) => addr.disp == 4 && addr.index == none
  | .store .w32 addr _ => addr.disp == 4 && addr.index == none
  | _ => false

private def blockRefcountAccesses (b : Lir.Block) : Nat :=
  b.body.foldl (init := 0) fun acc s => acc + if isRefcountAccess s then 1 else 0

private def funcRefcountAccesses (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b => acc + blockRefcountAccesses b

private def funcCallsTo (target : Nat) (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    b.body.foldl (init := acc) fun a s =>
      match s with
      | .call _ f _ => a + if f == target then 1 else 0
      | _ => a

private def funcCallsInRange (lo hi : Nat) (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b =>
    b.body.foldl (init := acc) fun a s =>
      match s with
      | .call _ f _ => a + if lo ≤ f && f < hi then 1 else 0
      | _ => a

private def funcStmtCount (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b => acc + b.body.size

private def isTrappedStub (F : Lir.Func) : Bool :=
  F.blocks.size == 1 && match F.blocks[0]? with
  | some b => b.body.isEmpty && b.term == .trap
  | none => false

-- `freeLeaf` never reads or writes the refcount word (`+4`).
#guard funcRefcountAccesses IxCC.Rt.Rc.Gen.freeLeaf == 0

-- `freeDeep` never reads or writes `+4` in any live-cell dispatch/leaf block (0, 1, 2, 3, 6, 7, 8)
-- and is strictly smaller than `Gen.dec` (10 blocks vs 13 blocks).
#guard ([0, 1, 2, 3, 6, 7, 8].all fun i =>
  match IxCC.Rt.Rc.Gen.freeDeep.blocks[i]? with
  | some b => blockRefcountAccesses b == 0
  | none => false) == true
#guard IxCC.Rt.Rc.Gen.freeDeep.blocks.size == 10
#guard IxCC.Rt.Rc.Gen.dec.blocks.size == 13

/-! ## 3. Source LIR metrics for `Public.lowerAuto` vs `ArrayPublic.lower` -/

private structure SourceLirMetrics where
  incCalls : Nat
  decCalls : Nat
  freeDeepCalls : Nat
  freeDeepWrapCalls : Nat
  freeLeafCalls : Nat
  resetDCalls : Nat
  rcWordOps : Nat
  stmts : Nat
  blocks : Nat
  freeDeepWrapPruned : Bool
  freeLeafPruned : Bool
  deriving Repr, DecidableEq

private def measureSource (P : Cfg.Rc.Program) (prog : Lir.Program) : SourceLirMetrics :=
  let l : Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let srcFuncs := (List.range l.sourceCount).filterMap fun i => prog.funcs[i]?
  let sum (f : Lir.Func → Nat) : Nat := srcFuncs.foldl (init := 0) fun a fn => a + f fn
  { incCalls := sum (funcCallsTo l.incProc) + sum (funcCallsTo l.incWrapper)
    decCalls := sum (funcCallsTo l.decProc) + sum (funcCallsTo l.decWrapper)
    freeDeepCalls := sum (funcCallsTo l.freeDeepProc)
    freeDeepWrapCalls := sum (funcCallsTo l.freeDeepWrapper)
    freeLeafCalls := sum (funcCallsTo l.freeLeafProc)
    resetDCalls := sum (funcCallsInRange (l.resetDWrapper 0) (l.resetDWrapper l.ctors.length))
    rcWordOps := sum funcRefcountAccesses
    stmts := sum funcStmtCount
    blocks := srcFuncs.foldl (init := 0) fun a fn => a + fn.blocks.size
    freeDeepWrapPruned := (prog.funcs[l.freeDeepWrapper]?.map isTrappedStub).getD false
    freeLeafPruned := (prog.funcs[l.freeLeafProc]?.map isTrappedStub).getD false }

private def lowerAutoMetrics (F : Fir.Program) : Option SourceLirMetrics := do
  let res := Live.liveMapDeep F
  let bodies := res.1
  let borrows := res.2.1
  let uniqs := res.2.2.1
  let P ← Cfg.Rc.generate F bodies
  guard (Cfg.Rc.checkScopedProgramAuto F bodies P borrows uniqs)
  guard (Cfg.Rc.useDeepStaticFree F bodies borrows uniqs)
  match Cfg.Rc.Public.lowerAuto {} F bodies P borrows uniqs with
  | .ok lowered => some (measureSource P lowered.runtime.program)
  | .error _ => none

private def lowerShallowMetrics (F : Fir.Program) : Option SourceLirMetrics := do
  let res := Live.liveMapFull F
  let bodies := res.1
  let borrows := res.2.1
  let uniqs := res.2.2
  let P ← Cfg.Rc.generate F bodies
  guard (Cfg.Rc.checkScopedProgram F bodies P borrows uniqs)
  match Cfg.Rc.ArrayPublic.lower {} F bodies P borrows uniqs with
  | .ok lowered => some (measureSource P lowered.runtime.program)
  | .error _ => none

/-! ## 4. Shared constructors -/

private def boolFalseKey : Key.CtorKey := .src 950
private def boolTrueKey : Key.CtorKey := .src 951
private def leafKey : Key.CtorKey := .src 952
private def nodeKey : Key.CtorKey := .src 953
private def pairKey : Key.CtorKey := .src 954
private def stateKey : Key.CtorKey := .src 955
private def msgKey : Key.CtorKey := .src 956

private def leafInfo : Fir.CtorInfo :=
  { key := leafKey, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }
private def nodeInfo : Fir.CtorInfo :=
  { key := nodeKey, tag := 1, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }
private def pairInfo : Fir.CtorInfo :=
  { key := pairKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }
private def stateInfo : Fir.CtorInfo :=
  { key := stateKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }
private def msgInfo : Fir.CtorInfo :=
  { key := msgKey, tag := 1, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def testCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 },
    { key := leafKey, tag := 0, arity := 0 },
    { key := nodeKey, tag := 1, arity := 2 },
    { key := pairKey, tag := 0, arity := 2 },
    { key := stateKey, tag := 0, arity := 2 },
    { key := msgKey, tag := 1, arity := 2 } ]

private def testKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

/-! ## 5. Fixture 1: `dun` tree drop (`.dec` → direct `rt_rc_free_deep`, 0 `rt_rc_dec`, 0 `+4` ops) -/

-- f0: mkTree n := if n == 0 then Leaf else Node(mkTree (n-1), mkTree (n-1))
private def mkTreeFun : Fir.Fun :=
  { key := .const 960 []
    params := [(0, .tobj)]
    vars := 7
    body :=
      .bind 1 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 1
        [ .mk boolTrueKey (.bind 2 (.ctor leafInfo []) <| .ret (.var 2)),
          .mk boolFalseKey
            (.bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
             .bind 4 (.call 0 [.var 3]) <|
             .bind 5 (.call 0 [.var 3]) <|
             .bind 6 (.ctor nodeInfo [.var 4, .var 5]) <|
             .ret (.var 6)) ]
        none }

-- f1 (exported): dropTree n := let t := mkTree n; n  (drops `t` via `dun` `.dec`)
private def dropTreeFun : Fir.Fun :=
  { key := .const 961 []
    params := [(0, .tobj)]
    vars := 2
    body :=
      .bind 1 (.call 0 [.var 0]) <|
      .ret (.var 0) }

private def dropTreeProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [mkTreeFun, dropTreeFun]
    size := 2, exports := [1], ctors := testCtors, known := testKnown }

#guard match lowerAutoMetrics dropTreeProg, lowerShallowMetrics dropTreeProg with
  | some auto, some sh =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.freeDeepCalls ≥ 1 &&
      auto.freeDeepWrapCalls == 0 &&
      auto.freeDeepWrapPruned &&
      auto.rcWordOps == 0 &&
      sh.decCalls ≥ 1 &&
      sh.rcWordOps ≥ 1
  | _, _ => false

/-! ## 6. Fixture 2: static-unique `.dropSlot` → inlined count-free `freeLeaf` -/

-- f0 (exported): build Pair(n+1, n+2), case split with branch that reuses on `n == 0` and drops slot otherwise
private def dropSlotFun : Fir.Fun :=
  { key := .const 962 []
    params := [(0, .tobj)]
    vars := 11
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.prim .natAdd [.var 0, .lit (.nat 2)]) <|
      .bind 3 (.ctor pairInfo [.var 1, .var 2]) <|
      .case 3
        [ .mk pairKey
            (.bind 4 (.proj 3 pairKey 0) <|
             .bind 5 (.proj 3 pairKey 1) <|
             .bind 6 (.prim .natBeq [.var 4, .lit (.nat 0)]) <|
             .case 6
               [ .mk boolTrueKey
                   (.bind 7 (.ctor pairInfo [.var 5, .var 4]) <|
                    .case 7
                      [ .mk pairKey (.bind 8 (.proj 7 pairKey 0) <| .ret (.var 8)) ]
                      none),
                 .mk boolFalseKey
                   (.bind 9 (.prim .natAdd [.var 4, .var 5]) <|
                    .ret (.var 9)) ]
               none) ]
        none }

private def dropSlotProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [dropSlotFun]
    size := 1, exports := [0], ctors := testCtors, known := testKnown }

#guard match lowerAutoMetrics dropSlotProg, lowerShallowMetrics dropSlotProg with
  | some auto, some sh =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.freeLeafCalls == 0 &&
      auto.freeLeafPruned &&
      auto.rcWordOps == 0 &&
      sh.decCalls ≥ 1 &&
      sh.rcWordOps ≥ 1
  | _, _ => false

/-! ## 7. Fixture 3: `dun` static-unique `.reset` with dead pointer field → inlined `resetD` -/

-- f1 (exported): build Node(mkTree n, mkTree n) (with immediate Nat `n := v0 + 0`),
-- keep left child, drop right child via `dun` static-unique `.reset` (`resetD`), reuse shell for Node(l, Leaf)
private def resetDeadFun : Fir.Fun :=
  { key := .const 963 []
    params := [(0, .tobj)]
    vars := 8
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 0)]) <|
      .bind 2 (.call 0 [.var 1]) <|
      .bind 3 (.call 0 [.var 1]) <|
      .bind 4 (.ctor nodeInfo [.var 2, .var 3]) <|
      .case 4
        [ .mk nodeKey
            (.bind 5 (.proj 4 nodeKey 0) <|
             .bind 6 (.ctor leafInfo []) <|
             .bind 7 (.ctor nodeInfo [.var 5, .var 6]) <|
             .case 7
               [ .mk nodeKey (.ret (.var 1)) ]
               none) ]
        none }

private def resetDeadProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [mkTreeFun, resetDeadFun]
    size := 2, exports := [1], ctors := testCtors, known := testKnown }

#guard match lowerAutoMetrics resetDeadProg, lowerShallowMetrics resetDeadProg with
  | some auto, some sh =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.freeDeepCalls == 2 &&
      auto.resetDCalls == 0 &&
      auto.rcWordOps == 0 &&
      sh.decCalls == 2 &&
      sh.rcWordOps ≥ 2
  | _, _ => false

/-! ## 8. Fixture 4: A1-style linear state-machine loop (0 inc, 0 dec, 0 refcount-word ops!) -/

-- f1: step (s, m) -> State (inferred unique/dun in deep mode)
private def stepFun : Fir.Fun :=
  { key := .const 964 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 8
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
  { key := .const 965 []
    params := [(0, .tobj)]
    vars := 9
    joins := 1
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

private def a1LoopProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [loopEntryFun, stepFun]
    size := 2, exports := [0], ctors := testCtors, known := testKnown }

#guard match lowerAutoMetrics a1LoopProg, lowerShallowMetrics a1LoopProg with
  | some auto, some sh =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.rcWordOps == 0 &&
      sh.decCalls ≥ 1 &&
      sh.rcWordOps ≥ 1
  | _, _ => false

/-! ## 9. Fixture 5: Mixed dynamic + `dun` function -/

-- f1 (exported): alias `t1 := mkTree n` via `Pair(t1, t1)` (so `t1` becomes shared/dynamic),
-- AND allocate a separate `dun` tree `t2 := mkTree n` and drop both.
private def mixedFun : Fir.Fun :=
  { key := .const 966 []
    params := [(0, .tobj)]
    vars := 5
    body :=
      .bind 1 (.call 0 [.var 0]) <|
      .bind 2 (.ctor pairInfo [.var 1, .var 1]) <|
      .bind 3 (.call 0 [.var 0]) <|
      .case 2
        [ .mk pairKey
            (.bind 4 (.proj 2 pairKey 0) <|
             .ret (.var 0)) ]
        none }

private def mixedProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [mkTreeFun, mixedFun]
    size := 2, exports := [1], ctors := testCtors, known := testKnown }

#guard match lowerAutoMetrics mixedProg, lowerShallowMetrics mixedProg with
  | some auto, some sh =>
      auto.incCalls == 0 &&
      auto.freeDeepCalls == 1 &&
      auto.decCalls == 1 &&
      auto.rcWordOps == 4 &&
      auto.freeDeepWrapPruned &&
      auto.freeLeafPruned &&
      sh.decCalls == 2 &&
      sh.rcWordOps == 6 &&
      auto.stmts < sh.stmts &&
      auto.blocks < sh.blocks
  | _, _ => false

end IxCCTests.Own.Plain.StaticFreeTests
