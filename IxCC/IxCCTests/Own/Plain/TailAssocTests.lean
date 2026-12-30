import IxCC.Own.Plain.TailAssoc
import IxCC.Own.Plain.Proof.TailAssoc
import IxCC.Fir.WellFormed
import IxCCTests.GuardRunner

/-! # Compile-time `#guard` tests for `IxCC.Own.Plain.TailAssoc`

Exercises certified tail-modulo-associative conversion on:
1. `fib`: double self-recursive `natAdd` (`fib(n-1) + fib(n-2)`) → accumulator worker
   with `.tcall` and zero extra `natAdd` on recursive step.
2. `Tree.check`: binary tree `1 + check l + check r` (both left-associated and
   right-associated shapes) → accumulator worker with `.tcall`.
3. `listSum`: singly-linked list `hd + listSum tl` (`SafetyMode.decSafe`) →
   single-loop `.tcall` accumulator worker with zero non-tail calls.
4. `wordXorTree`: fixed-width `UInt64.xor` over a binary tree (`word .w64 .xor`,
   plus `UInt64.mul` and `UInt32.land` coverage) → `.tcall` accumulator worker.
5. Negative controls:
   - non-associative `natSub` (`n - f(n-1)`): untouched;
   - non-tail side effect / potentially trapping `arrGet` after recursive call: untouched;
   - non-terminating untyped `proj` loop (neither `domSafe` nor `decSafe`): untouched.

Every positive test checks:
* self-calls are converted to `.tcall` targeting the synthesized worker;
* `Fir.wellFormed` holds on both original and transformed `Fir.Program`;
* exact `Fir.run` value parity across concrete inputs. -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.TailAssocTests

open IxCC
open IxCC.Fir
open IxCC.Own.Plain
open IxCC.Own.Plain.TailAssoc

private def resEq : Sem.Result Val → Sem.Result Val → Bool
  | .ok v₁, .ok v₂ => v₁ == v₂
  | .timeout, .timeout => true
  | .resource r₁, .resource r₂ => r₁ == r₂
  | .trap, .trap => true
  | .stuck, .stuck => true
  | _, _ => false

/-! ## Helper AST / program builders -/

private def kZero : IxCC.Key.CtorKey := .src 10
private def kSucc : IxCC.Key.CtorKey := .src 11
private def kNil  : IxCC.Key.CtorKey := .src 20
private def kCons : IxCC.Key.CtorKey := .src 21
private def kLeaf : IxCC.Key.CtorKey := .src 30
private def kNode : IxCC.Key.CtorKey := .src 31
private def kWLeaf : IxCC.Key.CtorKey := .src 32
private def kWNode : IxCC.Key.CtorKey := .src 33

private def testCtors : List IxCC.Lam.CtorInfo := [
  { key := kZero, tag := 0, arity := 0 },
  { key := kSucc, tag := 1, arity := 1 },
  { key := kNil,  tag := 0, arity := 0 },
  { key := kCons, tag := 1, arity := 2 },
  { key := kLeaf, tag := 0, arity := 0 },
  { key := kNode, tag := 1, arity := 2 },
  { key := kWLeaf, tag := 0, arity := 0 },
  { key := kWNode, tag := 1, arity := 3 }
]

private def testKnown : IxCC.Lam.Known := {
  natZero := some kZero
  natSucc := some kSucc
}

private def ciNil  : CtorInfo := { key := kNil,  tag := 0, nobj := 0, fieldKinds := [] }
private def ciCons : CtorInfo := { key := kCons, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
private def ciLeaf : CtorInfo := { key := kLeaf, tag := 0, nobj := 0, fieldKinds := [] }
private def ciNode : CtorInfo := { key := kNode, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }
private def ciWLeaf : CtorInfo := { key := kWLeaf, tag := 0, nobj := 0, fieldKinds := [] }
private def ciWNode : CtorInfo := { key := kWNode, tag := 1, nobj := 3, fieldKinds := [.shared, .shared, .shared] }

private def mkProg (fs : List Fun) : Program :=
  let rec go (i : Nat) : List Fun → IxCC.Src.NatMap Fun
    | [] => .leaf
    | fd :: rest => (go (i + 1) rest).insert i fd
  { funs := go 0 fs
    size := fs.length
    exports := [0]
    ctors := testCtors
    known := testKnown }

mutual
private def hasTcallTo (target : FunId) : Code → Bool
  | .bind _ _ k => hasTcallTo target k
  | .jp _ _ _ b k => hasTcallTo target b || hasTcallTo target k
  | .case _ alts d => hasTcallToAlts target alts || hasTcallToOpt target d
  | .tcall f _ => f == target
  | .jmp .. | .ret _ | .trap => false

private def hasTcallToAlts (target : FunId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasTcallTo target b || hasTcallToAlts target rest

private def hasTcallToOpt (target : FunId) : Option Code → Bool
  | none => false
  | some c => hasTcallTo target c
end

mutual
private def countNonTailCalls : Code → Nat
  | .bind _ (.call _ _) k => 1 + countNonTailCalls k
  | .bind _ _ k => countNonTailCalls k
  | .jp _ _ _ b k => countNonTailCalls b + countNonTailCalls k
  | .case _ alts d => countNonTailCallsAlts alts + countNonTailCallsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

private def countNonTailCallsAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countNonTailCalls b + countNonTailCallsAlts rest

private def countNonTailCallsOpt : Option Code → Nat
  | none => 0
  | some c => countNonTailCalls c
end

/-! ## 1. `fib`: `fib(n+2) = fib(n+1) + fib(n)` -/

private def fibFun : Fun := {
  key := .const 1 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kZero (.ret (.lit (.nat 0))),
      .mk kSucc (
        .bind 1 (.proj 0 kSucc 0) (
          .case 1 [
            .mk kZero (.ret (.lit (.nat 1))),
            .mk kSucc (
              .bind 2 (.proj 1 kSucc 0) (
                .bind 3 (.call 0 [.var 1]) (
                  .bind 4 (.call 0 [.var 2]) (
                    .bind 5 (.prim .natAdd [.var 3, .var 4]) (
                      .ret (.var 5))))))
          ] none))
    ] none
  vars := 6
  joins := 0
}

private def fibProg : Program := mkProg [fibFun]
private def fibOpt : Program := TailAssoc.run fibProg

private def _guard_1 (_ : Unit) : Bool :=
  Fir.wellFormed fibProg
private def _guard_2 (_ : Unit) : Bool :=
  Fir.wellFormed fibOpt
private def _guard_3 (_ : Unit) : Bool :=
  fibOpt.size == 2
private def _guard_4 (_ : Unit) : Bool :=
  (fibOpt.fun? 0).map (fun fd => hasTcallTo 1 fd.body) == some true
private def _guard_5 (_ : Unit) : Bool :=
  (fibOpt.fun? 1).map (fun fd => hasTcallTo 1 fd.body && countNonTailCalls fd.body == 1) == some true
private def _guard_6 (_ : Unit) : Bool :=
  [0, 1, 2, 3, 5, 8, 10, 12].all fun n =>
    resEq (Fir.run fibProg 64 0 [.lit (.nat n)]) (Fir.run fibOpt 64 0 [.lit (.nat n)])
private def _guard_7 (_ : Unit) : Bool :=
  resEq (Fir.run fibOpt 64 0 [.lit (.nat 10)]) (.ok (.lit (.nat 55)))

/-! ## 2. `Tree.check`: `1 + check l + check r` -/

private def mkTree : Nat → Val
  | 0 => .ctor ciLeaf []
  | d + 1 => .ctor ciNode [mkTree d, mkTree d]

-- Form A: `a := check l; t1 := 1 + a; b := check r; s := t1 + b; ret s`
private def treeCheckA : Fun := {
  key := .const 2 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kLeaf (.ret (.lit (.nat 1))),
      .mk kNode (
        .bind 1 (.proj 0 kNode 0) (
          .bind 2 (.proj 0 kNode 1) (
            .bind 3 (.call 0 [.var 1]) (
              .bind 4 (.prim .natAdd [.lit (.nat 1), .var 3]) (
                .bind 5 (.call 0 [.var 2]) (
                  .bind 6 (.prim .natAdd [.var 4, .var 5]) (
                    .ret (.var 6))))))))
    ] none
  vars := 7
  joins := 0
}

-- Form B: `a := check l; b := check r; s1 := a + b; s2 := 1 + s1; ret s2`
private def treeCheckB : Fun := {
  key := .const 3 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kLeaf (.ret (.lit (.nat 1))),
      .mk kNode (
        .bind 1 (.proj 0 kNode 0) (
          .bind 2 (.proj 0 kNode 1) (
            .bind 3 (.call 0 [.var 1]) (
              .bind 4 (.call 0 [.var 2]) (
                .bind 5 (.prim .natAdd [.var 3, .var 4]) (
                  .bind 6 (.prim .natAdd [.lit (.nat 1), .var 5]) (
                    .ret (.var 6))))))))
    ] none
  vars := 7
  joins := 0
}

private def treeProgA : Program := mkProg [treeCheckA]
private def treeOptA  : Program := TailAssoc.run treeProgA
private def treeProgB : Program := mkProg [treeCheckB]
private def treeOptB  : Program := TailAssoc.run treeProgB

private def _guard_8 (_ : Unit) : Bool :=
  Fir.wellFormed treeProgA
private def _guard_9 (_ : Unit) : Bool :=
  Fir.wellFormed treeOptA
private def _guard_10 (_ : Unit) : Bool :=
  treeOptA.size == 2
private def _guard_11 (_ : Unit) : Bool :=
  (treeOptA.fun? 1).map (fun fd => hasTcallTo 1 fd.body && countNonTailCalls fd.body == 1) == some true
private def _guard_12 (_ : Unit) : Bool :=
  [0, 1, 2, 3, 4].all fun d =>
    resEq (Fir.run treeProgA 64 0 [mkTree d]) (Fir.run treeOptA 64 0 [mkTree d])
private def _guard_13 (_ : Unit) : Bool :=
  resEq (Fir.run treeOptA 64 0 [mkTree 4]) (.ok (.lit (.nat 31)))

private def _guard_14 (_ : Unit) : Bool :=
  Fir.wellFormed treeProgB
private def _guard_15 (_ : Unit) : Bool :=
  Fir.wellFormed treeOptB
private def _guard_16 (_ : Unit) : Bool :=
  treeOptB.size == 2
private def _guard_17 (_ : Unit) : Bool :=
  (treeOptB.fun? 1).map (fun fd => hasTcallTo 1 fd.body && countNonTailCalls fd.body == 1) == some true
private def _guard_18 (_ : Unit) : Bool :=
  [0, 1, 2, 3, 4].all fun d =>
    resEq (Fir.run treeProgB 64 0 [mkTree d]) (Fir.run treeOptB 64 0 [mkTree d])
private def _guard_19 (_ : Unit) : Bool :=
  resEq (Fir.run treeOptB 64 0 [mkTree 4]) (.ok (.lit (.nat 31)))

/-! ## 3. `listSum`: `hd + listSum tl` (`SafetyMode.decSafe`, 0 non-tail calls!) -/

private def mkNatList : List Nat → Val
  | [] => .ctor ciNil []
  | x :: xs => .ctor ciCons [.lit (.nat x), mkNatList xs]

private def listSumFun : Fun := {
  key := .const 4 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kNil (.ret (.lit (.nat 0))),
      .mk kCons (
        .bind 1 (.proj 0 kCons 0) (
          .bind 2 (.proj 0 kCons 1) (
            .bind 3 (.call 0 [.var 2]) (
              .bind 4 (.prim .natAdd [.var 1, .var 3]) (
                .ret (.var 4))))))
    ] none
  vars := 5
  joins := 0
}

private def listSumProg : Program := mkProg [listSumFun]
private def listSumOpt  : Program := TailAssoc.run listSumProg

private def _guard_20 (_ : Unit) : Bool :=
  Fir.wellFormed listSumProg
private def _guard_21 (_ : Unit) : Bool :=
  Fir.wellFormed listSumOpt
private def _guard_22 (_ : Unit) : Bool :=
  listSumOpt.size == 2
private def _guard_23 (_ : Unit) : Bool :=
  (listSumOpt.fun? 1).map (fun fd => hasTcallTo 1 fd.body && countNonTailCalls fd.body == 0) == some true
private def _guard_24 (_ : Unit) : Bool :=
  [[], [7], [1, 2, 3, 4, 5], [10, 20, 30, 40]].all fun xs =>
    resEq (Fir.run listSumProg 64 0 [mkNatList xs]) (Fir.run listSumOpt 64 0 [mkNatList xs])
private def _guard_25 (_ : Unit) : Bool :=
  resEq (Fir.run listSumOpt 64 0 [mkNatList [10, 20, 30, 40]]) (.ok (.lit (.nat 100)))

/-! ## 4. `wordXorTree`: `UInt64.xor` over a binary tree (+ `UInt64.mul` & `UInt32.land`) -/

private def mkWTree : Nat → Nat → Val
  | 0, _ => .ctor ciWLeaf []
  | d + 1, seed =>
    .ctor ciWNode [.lit (.nat (seed % 65536)), mkWTree d (seed * 3 + 1), mkWTree d (seed * 5 + 2)]

private def wordXorTreeFun : Fun := {
  key := .const 5 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kWLeaf (.ret (.lit (.nat 0))),
      .mk kWNode (
        .bind 1 (.proj 0 kWNode 0) (
          .bind 2 (.proj 0 kWNode 1) (
            .bind 3 (.proj 0 kWNode 2) (
              .bind 4 (.call 0 [.var 2]) (
                .bind 5 (.call 0 [.var 3]) (
                  .bind 6 (.prim (.word .w64 .xor) [.var 4, .var 5]) (
                    .bind 7 (.prim (.word .w64 .xor) [.var 1, .var 6]) (
                      .ret (.var 7)))))))))
    ] none
  vars := 8
  joins := 0
}

private def wordXorProg : Program := mkProg [wordXorTreeFun]
private def wordXorOpt  : Program := TailAssoc.run wordXorProg

private def _guard_26 (_ : Unit) : Bool :=
  Fir.wellFormed wordXorProg
private def _guard_27 (_ : Unit) : Bool :=
  Fir.wellFormed wordXorOpt
private def _guard_28 (_ : Unit) : Bool :=
  wordXorOpt.size == 2
private def _guard_29 (_ : Unit) : Bool :=
  (wordXorOpt.fun? 1).map (fun fd => hasTcallTo 1 fd.body && countNonTailCalls fd.body == 1) == some true
private def _guard_30 (_ : Unit) : Bool :=
  [0, 1, 2, 3].all fun d =>
    resEq (Fir.run wordXorProg 64 0 [mkWTree d 17]) (Fir.run wordXorOpt 64 0 [mkWTree d 17])

-- Also test `word .w32 .land` (non-zero identity `2^32 - 1`) and `word .w64 .mul` (identity `1`)
private def listAnd32Fun : Fun := {
  key := .const 6 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kNil (.ret (.lit (.nat 4294967295))),
      .mk kCons (
        .bind 1 (.proj 0 kCons 0) (
          .bind 2 (.proj 0 kCons 1) (
            .bind 3 (.call 0 [.var 2]) (
              .bind 4 (.prim (.word .w32 .land) [.var 1, .var 3]) (
                .ret (.var 4))))))
    ] none
  vars := 5
  joins := 0
}

private def listAnd32Prog : Program := mkProg [listAnd32Fun]
private def listAnd32Opt  : Program := TailAssoc.run listAnd32Prog

private def _guard_31 (_ : Unit) : Bool :=
  Fir.wellFormed listAnd32Prog
private def _guard_32 (_ : Unit) : Bool :=
  Fir.wellFormed listAnd32Opt
private def _guard_33 (_ : Unit) : Bool :=
  listAnd32Opt.size == 2
private def _guard_34 (_ : Unit) : Bool :=
  (listAnd32Opt.fun? 1).map (fun fd => hasTcallTo 1 fd.body && countNonTailCalls fd.body == 0) == some true
private def _guard_35 (_ : Unit) : Bool :=
  [[], [0xFF0F], [0xFFFF, 0x0FF0, 0x0F0F]].all fun xs =>
    resEq (Fir.run listAnd32Prog 64 0 [mkNatList xs]) (Fir.run listAnd32Opt 64 0 [mkNatList xs])

private def listMul64Fun : Fun := {
  key := .const 7 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kNil (.ret (.lit (.nat 1))),
      .mk kCons (
        .bind 1 (.proj 0 kCons 0) (
          .bind 2 (.proj 0 kCons 1) (
            .bind 3 (.call 0 [.var 2]) (
              .bind 4 (.prim (.word .w64 .mul) [.var 1, .var 3]) (
                .ret (.var 4))))))
    ] none
  vars := 5
  joins := 0
}

private def listMul64Prog : Program := mkProg [listMul64Fun]
private def listMul64Opt  : Program := TailAssoc.run listMul64Prog

private def _guard_36 (_ : Unit) : Bool :=
  Fir.wellFormed listMul64Prog
private def _guard_37 (_ : Unit) : Bool :=
  Fir.wellFormed listMul64Opt
private def _guard_38 (_ : Unit) : Bool :=
  listMul64Opt.size == 2
private def _guard_39 (_ : Unit) : Bool :=
  (listMul64Opt.fun? 1).map (fun fd => hasTcallTo 1 fd.body && countNonTailCalls fd.body == 0) == some true
private def _guard_40 (_ : Unit) : Bool :=
  [[], [3], [2, 3, 5, 7]].all fun xs =>
    resEq (Fir.run listMul64Prog 64 0 [mkNatList xs]) (Fir.run listMul64Opt 64 0 [mkNatList xs])
private def _guard_41 (_ : Unit) : Bool :=
  resEq (Fir.run listMul64Opt 64 0 [mkNatList [2, 3, 5, 7]]) (.ok (.lit (.nat 210)))

/-! ## 5. Negative controls (MUST remain untouched!) -/

-- 5a. Non-associative `natSub` (`hd - f tl`) must NOT be transformed
private def listSubFun : Fun := {
  key := .const 8 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kNil (.ret (.lit (.nat 0))),
      .mk kCons (
        .bind 1 (.proj 0 kCons 0) (
          .bind 2 (.proj 0 kCons 1) (
            .bind 3 (.call 0 [.var 2]) (
              .bind 4 (.prim .natSub [.var 1, .var 3]) (
                .ret (.var 4))))))
    ] none
  vars := 5
  joins := 0
}

private def listSubProg : Program := mkProg [listSubFun]
private def _guard_42 (_ : Unit) : Bool :=
  Fir.wellFormed listSubProg
private def _guard_43 (_ : Unit) : Bool :=
  (TailAssoc.run listSubProg).size == 1

-- 5b. Non-tail potentially trapping side effect (`arrGet`) after recursive call must NOT be transformed
private def listTrapAfterCallFun : Fun := {
  key := .const 9 []
  params := [(0, .tobj), (1, .tobj)]
  body :=
    .case 0 [
      .mk kNil (.ret (.lit (.nat 0))),
      .mk kCons (
        .bind 2 (.proj 0 kCons 0) (
          .bind 3 (.proj 0 kCons 1) (
            .bind 4 (.call 0 [.var 3, .var 1]) (
              .bind 5 (.prim (.arr .get) [.var 1, .var 2]) (
                .bind 6 (.prim .natAdd [.var 5, .var 4]) (
                  .ret (.var 6)))))))
    ] none
  vars := 7
  joins := 0
}

private def listTrapProg : Program := mkProg [listTrapAfterCallFun]
private def _guard_44 (_ : Unit) : Bool :=
  Fir.wellFormed listTrapProg
private def _guard_45 (_ : Unit) : Bool :=
  (TailAssoc.run listTrapProg).size == 1

-- 5c. Non-decreasing untyped `proj` loop (passes `0` instead of `tl`, neither `domSafe` nor `decSafe`)
private def nonDecLoopFun : Fun := {
  key := .const 10 []
  params := [(0, .tobj)]
  body :=
    .case 0 [
      .mk kNil (.ret (.lit (.nat 0))),
      .mk kCons (
        .bind 1 (.proj 0 kCons 0) (
          .bind 2 (.call 0 [.var 0]) (
            .bind 3 (.prim .natAdd [.var 1, .var 2]) (
              .ret (.var 3)))))
    ] none
  vars := 4
  joins := 0
}

private def nonDecProg : Program := mkProg [nonDecLoopFun]
private def _guard_46 (_ : Unit) : Bool :=
  Fir.wellFormed nonDecProg
private def _guard_47 (_ : Unit) : Bool :=
  (TailAssoc.run nonDecProg).size == 1

/-! ## 6. Axiom and theorem-signature fences -/

/-- info: 'IxCC.Own.Plain.TailAssoc.tailAssoc_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TailAssoc.tailAssoc_eval_eq

/-- info: 'IxCC.Own.Plain.TailAssoc.run_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TailAssoc.run_retained

/-- info: 'IxCC.Own.Plain.TailAssoc.run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TailAssoc.run_refines

/-- info: 'IxCC.Own.Plain.TailAssoc.tailAssoc_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TailAssoc.tailAssoc_sim

/-- info: 'IxCC.Own.Plain.TailAssoc.natAdd_overflow_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TailAssoc.natAdd_overflow_monotone

example (P : Program) : Sem.Refines P (TailAssoc.run P) :=
  TailAssoc.run_refines P

example (P : Program) (i : Nat × List Nat) :
    Sem.Sim Eq (TailAssoc.clockMap P i) (Fir.firRun P i) (Fir.firRun (TailAssoc.run P) i) :=
  TailAssoc.tailAssoc_sim P i


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.TailAssocTests"
  r.check "L148" (_guard_1 ())
  r.check "L149" (_guard_2 ())
  r.check "L150" (_guard_3 ())
  r.check "L151" (_guard_4 ())
  r.check "L152" (_guard_5 ())
  r.check "L153" (_guard_6 ())
  r.check "L155" (_guard_7 ())
  r.check "L208" (_guard_8 ())
  r.check "L209" (_guard_9 ())
  r.check "L210" (_guard_10 ())
  r.check "L211" (_guard_11 ())
  r.check "L212" (_guard_12 ())
  r.check "L214" (_guard_13 ())
  r.check "L216" (_guard_14 ())
  r.check "L217" (_guard_15 ())
  r.check "L218" (_guard_16 ())
  r.check "L219" (_guard_17 ())
  r.check "L220" (_guard_18 ())
  r.check "L222" (_guard_19 ())
  r.check "L250" (_guard_20 ())
  r.check "L251" (_guard_21 ())
  r.check "L252" (_guard_22 ())
  r.check "L253" (_guard_23 ())
  r.check "L254" (_guard_24 ())
  r.check "L256" (_guard_25 ())
  r.check "L288" (_guard_26 ())
  r.check "L289" (_guard_27 ())
  r.check "L290" (_guard_28 ())
  r.check "L291" (_guard_29 ())
  r.check "L292" (_guard_30 ())
  r.check "L316" (_guard_31 ())
  r.check "L317" (_guard_32 ())
  r.check "L318" (_guard_33 ())
  r.check "L319" (_guard_34 ())
  r.check "L320" (_guard_35 ())
  r.check "L343" (_guard_36 ())
  r.check "L344" (_guard_37 ())
  r.check "L345" (_guard_38 ())
  r.check "L346" (_guard_39 ())
  r.check "L347" (_guard_40 ())
  r.check "L349" (_guard_41 ())
  r.check "L372" (_guard_42 ())
  r.check "L373" (_guard_43 ())
  r.check "L395" (_guard_44 ())
  r.check "L396" (_guard_45 ())
  r.check "L416" (_guard_46 ())
  r.check "L417" (_guard_47 ())
  r.finish

end IxCCTests.Own.Plain.TailAssocTests
