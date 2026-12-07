import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.Auto
import IxCC.Cfg.Rc.Proof.Deep.ArrSound

/-! # Boxed-Array Count-Free Static `free` Lowering Tests (`IxCCTests.Own.Plain.StaticFreeArrTests`)

Verifies end-to-end count-free static `free` lowering for deep-uniqueness (`checkScopedProgramDeepArr`)
boxed-array programs (`Public.lowerDeepArr` / `Public.lowerArrAuto`):
1. Axiom fences for `Rt.Rc.Gen.freeDeepArr_caller_complete_frame`,
   `Rt.Rc.Gen.freeDeepArr_release_unified_tags`, `DropDeep.collectSetProgram_sound`,
   `StaticFree.{inlineArrProgram_sim_clock,pruneDeadArrStaticFree_eval_eq}`, and
   `Proof.Deep.{deepArr_public_init_heap,deepArr_public_drop_sound,deepArr_public_entry_eval_sim,deepArr_numeric_entry,deepArr_object_call_sound}`.
2. Structural refcount-word hygiene of `Rt.Rc.Gen.freeDeepArr` (zero live-cell `+4` reads/tests/writes
   across all dispatch, leaf, array-size, finish, and recycle blocks; 15 blocks vs `Gen.decArr`'s 18).
3. End-to-end `Public.lowerArrAuto` / `Public.lowerDeepArr` LIR verification & comparison against
   `ArrayPublic.lower` across 6 boxed-array fixtures:
   - Fixture 1: deep-unique `Array (Pair Nat Nat)` build + drop (0 `rt_rc_dec`, 1 `rt_rc_free_deep_arr`,
     0 wrapper calls, wrapper pruned, strictly fewer `+4` RC ops & stmts than `ArrayPublic.lower`);
   - Fixture 2: deep-unique nested `Array (Array Nat)` build + drop;
   - Fixture 3: deep-unique `Pair (Array (Pair Nat Nat)) Nat` build + drop (both constructor and
     nested boxed array freed in one count-free `rt_rc_free_deep_arr` traversal);
   - Fixture 4: dedicated deep-unique boxed-array drop caller (`dropPairArrCaller` calling `mkPairArr`)
     → literally `0` `+4` RC ops, `0` `rt_rc_dec` calls, `1` `rt_rc_free_deep_arr` call in the caller;
   - Fixture 5: linear boxed-array mutation (`set` + drop on deep-unique `Array (Pair Nat Nat)`) →
     count-free `wrapSetUniq` + count-free `rt_rc_free_deep_arr`, cutting both `dec` calls and `+4`
     RC ops vs `ArrayPublic.lower`;
   - Fixture 6: mixed aliased + `dun` boxed arrays in one function → aliased array retains `rt_rc_dec`,
     `dun` array lowers to count-free `rt_rc_free_deep_arr`. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.StaticFreeArrTests

open IxCC IxCC.Own.Plain IxCC.Cfg.Rc

/-! ## 1. Axiom fences -/

/-- info: 'IxCC.Rt.Rc.Gen.freeDeepArr_caller_complete_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.freeDeepArr_caller_complete_frame

/-- info: 'IxCC.Rt.Rc.Gen.freeDeepArr_release_unified_tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Gen.freeDeepArr_release_unified_tags

/-- info: 'IxCC.Cfg.Rc.DropDeep.collectSetProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.DropDeep.collectSetProgram_sound

/-- info: 'IxCC.Cfg.Rc.StaticFree.inlineArrProgram_sim_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.StaticFree.inlineArrProgram_sim_clock

/-- info: 'IxCC.Cfg.Rc.StaticFree.pruneDeadArrStaticFree_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.StaticFree.pruneDeadArrStaticFree_eval_eq

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_public_init_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_public_init_heap

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_public_drop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_public_drop_sound

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_numeric_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_numeric_entry

/-- info: 'IxCC.Cfg.Rc.Proof.Deep.deepArr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Deep.deepArr_object_call_sound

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

private def funcStmtCount (F : Lir.Func) : Nat :=
  F.blocks.foldl (init := 0) fun acc b => acc + b.body.size

private def isTrappedStub (F : Lir.Func) : Bool :=
  F.blocks.size == 1 && match F.blocks[0]? with
  | some b => b.body.isEmpty && b.term == .trap
  | none => false

-- `freeDeepArr` never reads or writes `+4` in any live-cell dispatch/leaf/array-size/finish/recycle
-- block (0, 1, 2, 3, 5, 6, 7, 8, 9, 12) and is strictly smaller than `Gen.decArr` (15 vs 18 blocks).
#guard ([0, 1, 2, 3, 5, 6, 7, 8, 9, 12].all fun i =>
  match IxCC.Rt.Rc.Gen.freeDeepArr.blocks[i]? with
  | some b => blockRefcountAccesses b == 0
  | none => false) == true
#guard IxCC.Rt.Rc.Gen.freeDeepArr.blocks.size == 15
#guard IxCC.Rt.Rc.Gen.decArr.blocks.size == 18

/-! ## 3. Source LIR metrics for `Public.lowerArrAuto` vs `ArrayPublic.lower` -/

private structure ArrSourceMetrics where
  incCalls : Nat
  decCalls : Nat
  freeDeepArrCalls : Nat
  freeDeepArrWrapCalls : Nat
  rcWordOps : Nat
  stmts : Nat
  blocks : Nat
  freeDeepArrWrapPruned : Bool
  deriving Repr, DecidableEq

private def measureArrFuncs (P : Cfg.Rc.Program) (prog : Lir.Program) (ids : List Nat) :
    ArrSourceMetrics :=
  let l : Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let srcFuncs := ids.filterMap fun i => prog.funcs[i]?
  let sum (f : Lir.Func → Nat) : Nat := srcFuncs.foldl (init := 0) fun a fn => a + f fn
  { incCalls := sum (funcCallsTo l.incProc) + sum (funcCallsTo l.incWrapper)
    decCalls := sum (funcCallsTo l.decProc) + sum (funcCallsTo l.decWrapper)
    freeDeepArrCalls := sum (funcCallsTo l.freeDeepArrProc)
    freeDeepArrWrapCalls := sum (funcCallsTo l.freeDeepArrWrapper)
    rcWordOps := sum funcRefcountAccesses
    stmts := sum funcStmtCount
    blocks := srcFuncs.foldl (init := 0) fun a fn => a + fn.blocks.size
    freeDeepArrWrapPruned := (prog.funcs[l.freeDeepArrWrapper]?.map isTrappedStub).getD false }

private def measureArrSource (P : Cfg.Rc.Program) (prog : Lir.Program) : ArrSourceMetrics :=
  measureArrFuncs P prog (List.range P.base.size)

private def lowerArrAutoMetrics (F : Fir.Program) (ids : Option (List Nat) := none) :
    Option ArrSourceMetrics := do
  let res := Live.liveMapDeep F
  let bodies := res.1
  let borrows := res.2.1
  let uniqs := res.2.2.1
  let P ← Cfg.Rc.generate F bodies
  guard (Cfg.Rc.checkScopedProgramDeepArr F bodies P borrows uniqs)
  guard (Cfg.Rc.useDeepArrStaticFree F bodies borrows uniqs)
  match Cfg.Rc.Public.lowerArrAuto {} F bodies P borrows uniqs with
  | .ok lowered =>
      some (measureArrFuncs P lowered.runtime.program (ids.getD (List.range P.base.size)))
  | .error _ => none

private def lowerArrayBaseMetrics (F : Fir.Program) (ids : Option (List Nat) := none) :
    Option ArrSourceMetrics := do
  let res := Live.liveMapFull F
  let bodies := res.1
  let borrows := res.2.1
  let uniqs := res.2.2
  let P ← Cfg.Rc.generate F bodies
  guard (Cfg.Rc.checkScopedProgram F bodies P borrows uniqs)
  match Cfg.Rc.ArrayPublic.lower {} F bodies P borrows uniqs with
  | .ok lowered =>
      some (measureArrFuncs P lowered.runtime.program (ids.getD (List.range P.base.size)))
  | .error _ => none

/-! ## 4. Shared constructors -/

private def boolFalseKey : Key.CtorKey := .src 980
private def boolTrueKey : Key.CtorKey := .src 981
private def pairKey : Key.CtorKey := .src 982

private def pairInfo : Fir.CtorInfo :=
  { key := pairKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def testCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 },
    { key := pairKey, tag := 0, arity := 2 } ]

private def testKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

/-! ## 5. Fixture 1: deep-unique `Array (Pair Nat Nat)` build + drop -/

-- f0 (exported): build Pair(n+1, n+2), push into Array, read size, drop array via count-free `freeDeepArr`
private def dropPairArrFun : Fir.Fun :=
  { key := .const 985 []
    params := [(0, .tobj)]
    vars := 7
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.prim .natAdd [.var 0, .lit (.nat 2)]) <|
      .bind 3 (.ctor pairInfo [.var 1, .var 2]) <|
      .bind 4 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 5 (.prim (.arr .push) [.var 4, .var 3]) <|
      .bind 6 (.prim (.arr .size) [.var 5]) <|
      .ret (.var 6) }

private def dropPairArrProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [dropPairArrFun]
    size := 1, exports := [0], ctors := testCtors, known := testKnown }

#guard match lowerArrAutoMetrics dropPairArrProg, lowerArrayBaseMetrics dropPairArrProg with
  | some auto, some base =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.freeDeepArrCalls == 1 &&
      auto.freeDeepArrWrapCalls == 0 &&
      auto.freeDeepArrWrapPruned &&
      auto.rcWordOps < base.rcWordOps &&
      auto.stmts < base.stmts &&
      base.decCalls ≥ 1
  | _, _ => false

/-! ## 6. Fixture 2: deep-unique nested `Array (Array Nat)` build + drop -/

private def dropNestedArrFun : Fir.Fun :=
  { key := .const 986 []
    params := [(0, .tobj)]
    vars := 7
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 3 (.prim (.arr .push) [.var 2, .var 1]) <|
      .bind 4 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 5 (.prim (.arr .push) [.var 4, .var 3]) <|
      .bind 6 (.prim (.arr .size) [.var 5]) <|
      .ret (.var 6) }

private def dropNestedArrProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [dropNestedArrFun]
    size := 1, exports := [0], ctors := testCtors, known := testKnown }

#guard match lowerArrAutoMetrics dropNestedArrProg, lowerArrayBaseMetrics dropNestedArrProg with
  | some auto, some base =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.freeDeepArrCalls == 1 &&
      auto.freeDeepArrWrapCalls == 0 &&
      auto.freeDeepArrWrapPruned &&
      auto.rcWordOps < base.rcWordOps &&
      auto.stmts < base.stmts &&
      base.decCalls ≥ 1
  | _, _ => false

/-! ## 7. Fixture 3: deep-unique `Pair (Array (Pair Nat Nat)) Nat` build + drop -/

-- f0 (exported): allocate `Pair(Array(Pair(n+1, n+1)), n+1)` and drop the entire composite
-- constructor+array graph via one count-free `rt_rc_free_deep_arr` traversal.
private def dropPairOfArrFun : Fir.Fun :=
  { key := .const 987 []
    params := [(0, .tobj)]
    vars := 6
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.ctor pairInfo [.var 1, .var 1]) <|
      .bind 3 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 4 (.prim (.arr .push) [.var 3, .var 2]) <|
      .bind 5 (.ctor pairInfo [.var 4, .var 1]) <|
      .ret (.var 1) }

private def dropPairOfArrProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [dropPairOfArrFun]
    size := 1, exports := [0], ctors := testCtors, known := testKnown }

#guard match lowerArrAutoMetrics dropPairOfArrProg, lowerArrayBaseMetrics dropPairOfArrProg with
  | some auto, some base =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.freeDeepArrCalls == 1 &&
      auto.freeDeepArrWrapCalls == 0 &&
      auto.freeDeepArrWrapPruned &&
      auto.rcWordOps < base.rcWordOps &&
      auto.stmts < base.stmts &&
      base.decCalls ≥ 1
  | _, _ => false

/-! ## 8. Fixture 4: dedicated deep-unique boxed-array drop caller (literal 0 `+4` RC ops!) -/

-- f0: mkPairArr n -> deep-unique Array (Pair Nat Nat)
private def mkPairArrFun : Fir.Fun :=
  { key := .const 990 []
    params := [(0, .tobj)]
    vars := 6
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.prim .natAdd [.var 0, .lit (.nat 2)]) <|
      .bind 3 (.ctor pairInfo [.var 1, .var 2]) <|
      .bind 4 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 5 (.prim (.arr .push) [.var 4, .var 3]) <|
      .ret (.var 5) }

-- f1 (exported): call mkPairArr (n+1), read size, drop deep-unique boxed array with 0 `+4` RC ops
private def dropPairArrCallerFun : Fir.Fun :=
  { key := .const 991 []
    params := [(0, .tobj)]
    vars := 4
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.call 0 [.var 1]) <|
      .bind 3 (.prim (.arr .size) [.var 2]) <|
      .ret (.var 3) }

private def dropPairArrCallerProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [mkPairArrFun, dropPairArrCallerFun]
    size := 2, exports := [1], ctors := testCtors, known := testKnown }

#guard match lowerArrAutoMetrics dropPairArrCallerProg (some [1]),
             lowerArrayBaseMetrics dropPairArrCallerProg (some [1]) with
  | some auto, some base =>
      auto.incCalls == 0 &&
      auto.decCalls == 0 &&
      auto.freeDeepArrCalls == 1 &&
      auto.freeDeepArrWrapCalls == 0 &&
      auto.freeDeepArrWrapPruned &&
      auto.rcWordOps == 0 &&
      base.decCalls ≥ 1 &&
      base.rcWordOps ≥ 1
  | _, _ => false

/-! ## 9. Fixture 5: linear boxed-array `set` + drop (count-free `wrapSetUniq` + `freeDeepArr`) -/

private def linearSetDropFun : Fir.Fun :=
  { key := .const 988 []
    params := [(0, .tobj)]
    vars := 9
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.prim .natAdd [.var 0, .lit (.nat 2)]) <|
      .bind 3 (.ctor pairInfo [.var 1, .var 2]) <|
      .bind 4 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 5 (.prim (.arr .push) [.var 4, .var 3]) <|
      .bind 6 (.ctor pairInfo [.var 2, .var 1]) <|
      .bind 7 (.prim (.arr .set) [.var 5, .lit (.nat 0), .var 6]) <|
      .bind 8 (.prim (.arr .size) [.var 7]) <|
      .ret (.var 8) }

private def linearSetDropProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [linearSetDropFun]
    size := 1, exports := [0], ctors := testCtors, known := testKnown }

#guard match lowerArrAutoMetrics linearSetDropProg, lowerArrayBaseMetrics linearSetDropProg with
  | some auto, some base =>
      auto.incCalls == 0 &&
      auto.freeDeepArrCalls == 1 &&
      auto.freeDeepArrWrapCalls == 0 &&
      auto.freeDeepArrWrapPruned &&
      auto.decCalls < base.decCalls &&
      auto.rcWordOps < base.rcWordOps &&
      auto.stmts < base.stmts
  | _, _ => false

/-! ## 10. Fixture 6: mixed aliased + `dun` boxed arrays in one function -/

-- f0 (exported): `arrAliased` is stored twice in `Pair(arrAliased, arrAliased)` (so its drop is
-- dynamic `rt_rc_dec`), while `arrDun` is uniquely owned and drops via count-free `rt_rc_free_deep_arr`.
private def mixedArrFun : Fir.Fun :=
  { key := .const 989 []
    params := [(0, .tobj)]
    vars := 9
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
      .bind 2 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 3 (.prim (.arr .push) [.var 2, .var 1]) <|
      .bind 4 (.ctor pairInfo [.var 3, .var 3]) <|
      .bind 5 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 6 (.prim (.arr .push) [.var 5, .var 1]) <|
      .bind 7 (.prim (.arr .size) [.var 6]) <|
      .bind 8 (.proj 4 pairKey 0) <|
      .ret (.var 7) }

private def mixedArrProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [mixedArrFun]
    size := 1, exports := [0], ctors := testCtors, known := testKnown }

#guard match lowerArrAutoMetrics mixedArrProg with
  | some auto =>
      auto.decCalls ≥ 1 &&
      auto.freeDeepArrCalls ≥ 1 &&
      auto.freeDeepArrWrapCalls == 0 &&
      auto.freeDeepArrWrapPruned
  | none => false

end IxCCTests.Own.Plain.StaticFreeArrTests
