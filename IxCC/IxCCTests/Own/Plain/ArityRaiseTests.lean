import IxCC.Own.Plain.ArityRaise
import IxCC.Own.Plain.Proof.ArityRaise

/-! # Certified Worker/Wrapper Arity Raising Tests (`IxCCTests.Own.Plain.ArityRaiseTests`)

Verifies `IxCC.Own.Plain.ArityRaise`:
1. Axiom fences for `ArityRaise.step_sim`, `ArityRaise.run_sim`, and `ArityRaise.run_refines`.
2. Recursive 3-field state-record loop (`go (State.mk a b c) n`): flattened to `go_flat a b c n`
   with 0 `.ctor` allocations inside the loop and entry caller, thin wrapper on `go`, and exact
   `Fir.run` parity.
3. Two-record parameter function (`step2 (Pair.mk a b) (Pair.mk c d) n`) and two-level nested
   record (`outer (Outer.mk (Inner.mk x y) z) n`): two-round `ArityRaise.run` flattens both
   records to 0 `.ctor` allocations with exact `Fir.run` parity.
4. Mixed exported thin wrapper + internal caller, plus non-entry-strict guarded record loop
   (`wrapOrig = false` preserves lazy behavior on non-record inputs while flattening recursion).
5. Negative controls: escaping record (returned or stored into another constructor),
   multi-constructor sum parameter, mismatched constructor key at call site, and non-default
   contract functions. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.ArityRaiseTests

open IxCC IxCC.Fir IxCC.Own.Plain

/-! ## 1. Axiom fences -/

/-- info: 'IxCC.Own.Plain.ArityRaise.step_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.ArityRaise.step_sim

/-- info: 'IxCC.Own.Plain.ArityRaise.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.ArityRaise.run_sim

/-- info: 'IxCC.Own.Plain.ArityRaise.run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.ArityRaise.run_refines

/-! ## Helpers -/

private def mkKnown : Lam.Known :=
  { boolFalse := some (.src 10), boolTrue := some (.src 11) }

private def falseCtor : CtorInfo :=
  { key := .src 10, tag := 0, nobj := 0, fieldKinds := [] }

private def trueCtor : CtorInfo :=
  { key := .src 11, tag := 1, nobj := 0, fieldKinds := [] }

private def baseCtors : List CtorInfo := [falseCtor, trueCtor]

private def stateCtor : CtorInfo :=
  { key := .src 100, tag := 0, nobj := 3, fieldKinds := [.shared, .shared, .shared] }

private def pairCtor : CtorInfo :=
  { key := .src 200, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def innerCtor : CtorInfo :=
  { key := .src 300, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def outerCtor : CtorInfo :=
  { key := .src 301, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def otherStateCtor : CtorInfo :=
  { key := .src 999, tag := 0, nobj := 3, fieldKinds := [.shared, .shared, .shared] }

private def sumLeftCtor : CtorInfo :=
  { key := .src 400, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def sumRightCtor : CtorInfo :=
  { key := .src 401, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }

mutual
private def countAllCtors : Code → Nat
  | .bind _ (.ctor _ _) k => 1 + countAllCtors k
  | .bind _ _ k => countAllCtors k
  | .jp _ _ _ b k => countAllCtors b + countAllCtors k
  | .case _ alts d => countAllCtorsAlts alts + countAllCtorsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

private def countAllCtorsAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countAllCtors b + countAllCtorsAlts rest

private def countAllCtorsOpt : Option Code → Nat
  | none => 0
  | some c => countAllCtors c
end

private def toLamCtor (c : Fir.CtorInfo) : Lam.CtorInfo :=
  { key := c.key, tag := c.tag, arity := c.arity }

private def mkProg (fs : List Fun) (exports : List FunId) (extraCtors : List Fir.CtorInfo) : Program :=
  { funs := Src.NatMap.ofDense fs
    size := fs.length
    exports := exports
    ctors := (baseCtors ++ extraCtors).map toLamCtor
    known := mkKnown }

private def natVal (n : Nat) : Val := .lit (.nat n)

private def resTag : Sem.Result Val → String
  | .ok (.lit (.nat n)) => s!"ok:nat:{n}"
  | .ok _ => "ok:other"
  | .stuck => "stuck"
  | .trap => "trap"
  | .timeout => "timeout"
  | .resource _ => "resource"

/-! ## 2. Suite 1: Recursive 3-field state-record loop `go (State.mk a b c) n` -/

-- Fun 0 (`main a b c n`): builds `s := State.mk a b c`, tail-calls `go s n` (Fun 1).
-- Fun 1 (`go s n`): projects `a := s.0`, `b := s.1`, `c := s.2`; if `n == 0` returns `a + b + c`
-- else builds `s' := State.mk (a + 1) (b + 2) (c + 3)` and tail-calls `go s' (n - 1)`.
private def stateLoopMain : Fun :=
  { key := .const 1000 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj)]
    body :=
      .bind 4 (.ctor stateCtor [.var 0, .var 1, .var 2])
        (.tcall 1 [.var 4, .var 3])
    vars := 5 }

private def stateLoopGo : Fun :=
  { key := .const 1001 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.proj 0 stateCtor.key 0)
      (.bind 3 (.proj 0 stateCtor.key 1)
      (.bind 4 (.proj 0 stateCtor.key 2)
      (.bind 5 (.prim .natBeq [.var 1, .lit (.nat 0)])
      (.case 5
        [ .mk trueCtor.key
            (.bind 6 (.prim .natAdd [.var 2, .var 3])
            (.bind 7 (.prim .natAdd [.var 6, .var 4])
              (.ret (.var 7))))
        , .mk falseCtor.key
            (.bind 8 (.prim .natAdd [.var 2, .lit (.nat 1)])
            (.bind 9 (.prim .natAdd [.var 3, .lit (.nat 2)])
            (.bind 10 (.prim .natAdd [.var 4, .lit (.nat 3)])
            (.bind 11 (.prim .natSub [.var 1, .lit (.nat 1)])
            (.bind 12 (.ctor stateCtor [.var 8, .var 9, .var 10])
              (.tcall 1 [.var 12, .var 11])))))) ]
        none))))
    vars := 13 }

private def stateLoopProg : Program :=
  mkProg [stateLoopMain, stateLoopGo] [0, 1] [stateCtor]

private def stateLoopOpt : Program := ArityRaise.run stateLoopProg

-- Worker `go_flat` (Fun 2) is created; 0 `.ctor` allocations remain in `main` and `go_flat`.
#guard stateLoopOpt.size == 3
#guard (stateLoopOpt.fun? 0).map (fun fd => countAllCtors fd.body) == some 0
#guard (stateLoopOpt.fun? 2).map (fun fd => countAllCtors fd.body) == some 0
#guard (stateLoopOpt.fun? 2).map (fun fd => fd.params.length) == some 4
-- Thin wrapper `go` (Fun 1) keeps original arity 2 and allocates 0 constructors.
#guard (stateLoopOpt.fun? 1).map (fun fd => fd.params.length) == some 2
#guard (stateLoopOpt.fun? 1).map (fun fd => countAllCtors fd.body) == some 0

-- Exact `Fir.run` parity on `main` and via the exported thin wrapper `go`.
#guard resTag (Fir.run stateLoopProg 100 0 [natVal 1, natVal 2, natVal 3, natVal 0]) ==
  resTag (Fir.run stateLoopOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 0])
#guard resTag (Fir.run stateLoopOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 0]) == "ok:nat:6"

#guard resTag (Fir.run stateLoopProg 100 0 [natVal 1, natVal 2, natVal 3, natVal 5]) ==
  resTag (Fir.run stateLoopOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 5])
#guard resTag (Fir.run stateLoopOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 5]) == "ok:nat:36"

#guard resTag (Fir.run stateLoopProg 100 0 [natVal 10, natVal 20, natVal 30, natVal 10]) ==
  resTag (Fir.run stateLoopOpt 100 0 [natVal 10, natVal 20, natVal 30, natVal 10])
#guard resTag (Fir.run stateLoopOpt 100 0 [natVal 10, natVal 20, natVal 30, natVal 10]) == "ok:nat:120"

-- Calling exported `go` directly through its thin wrapper with a constructed `State`.
#guard resTag (Fir.run stateLoopProg 100 1 [.ctor stateCtor [natVal 1, natVal 2, natVal 3], natVal 5]) ==
  resTag (Fir.run stateLoopOpt 100 1 [.ctor stateCtor [natVal 1, natVal 2, natVal 3], natVal 5])
-- Ill-typed input to strict wrapper remains `.stuck` in both programs.
#guard resTag (Fir.run stateLoopProg 100 1 [natVal 99, natVal 5]) == "stuck"
#guard resTag (Fir.run stateLoopOpt 100 1 [natVal 99, natVal 5]) == "stuck"

/-! ## 3. Suite 2: Two-record parameter function (two-round flattening) -/

-- Fun 0 (`main a b c d n`): builds `p1 := Pair.mk a b`, `p2 := Pair.mk c d`, calls `step2 p1 p2 n`.
-- Fun 1 (`step2 p1 p2 n`): projects both pairs, recurses `n` times updating `p1 := Pair.mk (a+c) (b+d)`.
private def twoRecMain : Fun :=
  { key := .const 2000 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj), (4, .tobj)]
    body :=
      .bind 5 (.ctor pairCtor [.var 0, .var 1])
      (.bind 6 (.ctor pairCtor [.var 2, .var 3])
        (.tcall 1 [.var 5, .var 6, .var 4]))
    vars := 7 }

private def twoRecStep : Fun :=
  { key := .const 2001 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    body :=
      .bind 3 (.proj 0 pairCtor.key 0)
      (.bind 4 (.proj 0 pairCtor.key 1)
      (.bind 5 (.proj 1 pairCtor.key 0)
      (.bind 6 (.proj 1 pairCtor.key 1)
      (.bind 7 (.prim .natBeq [.var 2, .lit (.nat 0)])
      (.case 7
        [ .mk trueCtor.key
            (.bind 8 (.prim .natAdd [.var 3, .var 4])
              (.ret (.var 8)))
        , .mk falseCtor.key
            (.bind 9 (.prim .natAdd [.var 3, .var 5])
            (.bind 10 (.prim .natAdd [.var 4, .var 6])
            (.bind 11 (.prim .natSub [.var 2, .lit (.nat 1)])
            (.bind 12 (.ctor pairCtor [.var 9, .var 10])
              (.tcall 1 [.var 12, .var 1, .var 11]))))) ]
        none)))))
    vars := 13 }

private def twoRecProg : Program :=
  mkProg [twoRecMain, twoRecStep] [0] [pairCtor]

private def twoRecOpt : Program := ArityRaise.run twoRecProg

-- Round 1 raises `p1` (Fun 2); Round 2 raises `p2` on Fun 2 (creating Fun 3, 5 scalar params, 0 ctors).
#guard twoRecOpt.size == 4
#guard (twoRecOpt.fun? 0).map (fun fd => countAllCtors fd.body) == some 0
#guard (twoRecOpt.fun? 3).map (fun fd => fd.params.length) == some 5
#guard (twoRecOpt.fun? 3).map (fun fd => countAllCtors fd.body) == some 0

#guard resTag (Fir.run twoRecProg 100 0 [natVal 1, natVal 2, natVal 3, natVal 4, natVal 0]) ==
  resTag (Fir.run twoRecOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 4, natVal 0])
#guard resTag (Fir.run twoRecProg 100 0 [natVal 1, natVal 2, natVal 3, natVal 4, natVal 5]) ==
  resTag (Fir.run twoRecOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 4, natVal 5])
#guard resTag (Fir.run twoRecOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 4, natVal 5]) == "ok:nat:38"

/-! ## 4. Suite 3: Two-level nested record `Outer (Inner x y) z` (two-round flattening) -/

private def nestedMain : Fun :=
  { key := .const 3000 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj)]
    body :=
      .bind 4 (.ctor innerCtor [.var 0, .var 1])
      (.bind 5 (.ctor outerCtor [.var 4, .var 2])
        (.tcall 1 [.var 5, .var 3]))
    vars := 6 }

private def nestedLoop : Fun :=
  { key := .const 3001 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.proj 0 outerCtor.key 0)
      (.bind 3 (.proj 0 outerCtor.key 1)
      (.bind 4 (.proj 2 innerCtor.key 0)
      (.bind 5 (.proj 2 innerCtor.key 1)
      (.bind 6 (.prim .natBeq [.var 1, .lit (.nat 0)])
      (.case 6
        [ .mk trueCtor.key
            (.bind 7 (.prim .natAdd [.var 4, .var 5])
              (.ret (.var 7)))
        , .mk falseCtor.key
            (.bind 8 (.prim .natAdd [.var 4, .lit (.nat 1)])
            (.bind 9 (.prim .natAdd [.var 5, .var 3])
            (.bind 10 (.prim .natSub [.var 1, .lit (.nat 1)])
            (.bind 11 (.ctor innerCtor [.var 8, .var 9])
            (.bind 12 (.ctor outerCtor [.var 11, .var 3])
              (.tcall 1 [.var 12, .var 10])))))) ]
        none)))))
    vars := 13 }

private def nestedProg : Program :=
  mkProg [nestedMain, nestedLoop] [0] [innerCtor, outerCtor]

private def nestedOpt : Program := ArityRaise.run nestedProg

-- Round 1 flattens `Outer` (Fun 2); Round 2 flattens `Inner` (Fun 3, 4 scalar params, 0 ctors).
#guard nestedOpt.size == 4
#guard (nestedOpt.fun? 0).map (fun fd => countAllCtors fd.body) == some 0
#guard (nestedOpt.fun? 3).map (fun fd => fd.params.length) == some 4
#guard (nestedOpt.fun? 3).map (fun fd => countAllCtors fd.body) == some 0

#guard resTag (Fir.run nestedProg 100 0 [natVal 2, natVal 3, natVal 10, natVal 0]) ==
  resTag (Fir.run nestedOpt 100 0 [natVal 2, natVal 3, natVal 10, natVal 0])
#guard resTag (Fir.run nestedProg 100 0 [natVal 2, natVal 3, natVal 10, natVal 4]) ==
  resTag (Fir.run nestedOpt 100 0 [natVal 2, natVal 3, natVal 10, natVal 4])
#guard resTag (Fir.run nestedOpt 100 0 [natVal 2, natVal 3, natVal 10, natVal 4]) == "ok:nat:49"

/-! ## 5. Suite 4: Non-entry-strict guarded function (`wrapOrig = false`) -/

-- `lazyGo(s, n)` checks `n == 0` BEFORE projecting `s`. Calling `lazyGo 42 0` must return `0`,
-- so `s.wrapOrig` MUST be `false` (leaving `lazyGo` unwrapped), while `lazyGo_flat` and `lazyMain`
-- still flatten all recursive calls to 0 `.ctor` allocations.
private def lazyMain : Fun :=
  { key := .const 4000 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    body :=
      .bind 3 (.ctor pairCtor [.var 0, .var 1])
        (.tcall 1 [.var 3, .var 2])
    vars := 4 }

private def lazyGo : Fun :=
  { key := .const 4001 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .bind 2 (.prim .natBeq [.var 1, .lit (.nat 0)])
      (.case 2
        [ .mk trueCtor.key (.ret (.lit (.nat 0)))
        , .mk falseCtor.key
            (.bind 3 (.proj 0 pairCtor.key 0)
            (.bind 4 (.proj 0 pairCtor.key 1)
            (.bind 5 (.prim .natSub [.var 1, .lit (.nat 1)])
            (.bind 6 (.ctor pairCtor [.var 3, .var 4])
            (.bind 7 (.call 1 [.var 6, .var 5])
            (.bind 8 (.prim .natAdd [.var 3, .var 7])
              (.ret (.var 8)))))))) ]
        none)
    vars := 9 }

private def lazyProg : Program :=
  mkProg [lazyMain, lazyGo] [0, 1] [pairCtor]

private def lazyOpt : Program := ArityRaise.run lazyProg

#guard (ArityRaise.discoverSpecs lazyProg).map (·.wrapOrig) == [false]
#guard lazyOpt.size == 3
#guard (lazyOpt.fun? 0).map (fun fd => countAllCtors fd.body) == some 0
#guard (lazyOpt.fun? 2).map (fun fd => countAllCtors fd.body) == some 0
-- Calling `lazyGo` with a non-record `42` when `n = 0` STILL returns `0`!
#guard resTag (Fir.run lazyProg 100 1 [natVal 42, natVal 0]) == "ok:nat:0"
#guard resTag (Fir.run lazyOpt 100 1 [natVal 42, natVal 0]) == "ok:nat:0"
#guard resTag (Fir.run lazyProg 100 0 [natVal 7, natVal 9, natVal 4]) ==
  resTag (Fir.run lazyOpt 100 0 [natVal 7, natVal 9, natVal 4])
#guard resTag (Fir.run lazyOpt 100 0 [natVal 7, natVal 9, natVal 4]) == "ok:nat:28"

/-! ## 6. Suite 5: Negative controls -/

-- Control A: escaping parameter (returned directly) → declined (`discoverSpecs == []`).
private def escapeRetFn : Fun :=
  { key := .const 5000 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.proj 0 pairCtor.key 0)
      (.bind 2 (.proj 0 pairCtor.key 1)
        (.ret (.var 0)))
    vars := 3 }

private def escapeRetProg : Program := mkProg [escapeRetFn] [0] [pairCtor]
#guard ArityRaise.discoverSpecs escapeRetProg == []
#guard (ArityRaise.run escapeRetProg).size == escapeRetProg.size

-- Control B: escaping parameter (stored inside another constructor) → declined.
private def escapeStoreFn : Fun :=
  { key := .const 5001 []
    params := [(0, .tobj)]
    body :=
      .bind 1 (.proj 0 pairCtor.key 0)
      (.bind 2 (.ctor outerCtor [.var 0, .var 1])
        (.ret (.var 2)))
    vars := 3 }

private def escapeStoreProg : Program := mkProg [escapeStoreFn] [0] [pairCtor, outerCtor]
#guard ArityRaise.discoverSpecs escapeStoreProg == []
#guard (ArityRaise.run escapeStoreProg).size == escapeStoreProg.size

-- Control C: multi-constructor sum parameter (`case p [Left => ..., Right => ...]`) → declined.
private def sumFn : Fun :=
  { key := .const 5002 []
    params := [(0, .tobj)]
    body :=
      .case 0
        [ .mk sumLeftCtor.key (.bind 1 (.proj 0 sumLeftCtor.key 0) (.ret (.var 1)))
        , .mk sumRightCtor.key (.bind 2 (.proj 0 sumRightCtor.key 1) (.ret (.var 2))) ]
        none
    vars := 3 }

private def sumProg : Program := mkProg [sumFn] [0] [sumLeftCtor, sumRightCtor]
#guard ArityRaise.discoverSpecs sumProg == []
#guard (ArityRaise.run sumProg).size == sumProg.size

-- Control D: mismatched constructor key at call site (`otherStateCtor` passed to `stateLoopGo`).
-- Call site MUST NOT be rewritten to `stateLoopGo`'s worker; exact `.stuck` parity preserved.
private def mismatchCaller : Fun :=
  { key := .const 5003 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj)]
    body :=
      .bind 4 (.ctor otherStateCtor [.var 0, .var 1, .var 2])
        (.tcall 1 [.var 4, .var 3])
    vars := 5 }

private def mismatchProg : Program :=
  mkProg [mismatchCaller, stateLoopGo] [0] [stateCtor, otherStateCtor]

private def mismatchOpt : Program := ArityRaise.run mismatchProg
#guard (mismatchOpt.fun? 0).map (fun fd => countAllCtors fd.body) == some 1
#guard resTag (Fir.run mismatchProg 100 0 [natVal 1, natVal 2, natVal 3, natVal 2]) == "stuck"
#guard resTag (Fir.run mismatchOpt 100 0 [natVal 1, natVal 2, natVal 3, natVal 2]) == "stuck"

-- Control E: function with non-default surface contract (`contracts := [.unique, .many]`) → declined.
private def uniqueContractProg : Program :=
  mkProg [stateLoopMain, { stateLoopGo with contracts := [.unique, .many] }] [0] [stateCtor]
#guard ArityRaise.discoverSpecs uniqueContractProg == []
#guard (ArityRaise.run uniqueContractProg).size == uniqueContractProg.size

end IxCCTests.Own.Plain.ArityRaiseTests
