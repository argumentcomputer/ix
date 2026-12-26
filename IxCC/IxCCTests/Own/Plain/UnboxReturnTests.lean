import IxCC.Own.Plain.UnboxReturn
import IxCC.Own.Plain.Proof.UnboxReturn
import IxCC.Fir.WellFormed
import IxCCTests.GuardRunner

/-! # Certified Multi-Value Return Unboxing Tests (`IxCCTests.Own.Plain.UnboxReturnTests`)

Verifies `IxCC.Own.Plain.UnboxReturn` and its soundness theorems:
1. Axiom fences & theorem API checks (`unpackRetCode_eq`, `unboxReturnWith_sim`, `run_sim`,
   `run_retained`, `unboxReturn_sound`).
2. 2-tuple (`Array × Nat`) return unboxing: zero tuple allocations and zero `.proj` in caller,
   `Fir.wellFormed` preserved, exact `Fir.run`/`Fir.firRun` parity.
3. 3-tuple (`Array × Array × Nat`) and 4-tuple return unboxing.
4. Self-tail-recursive (`tcall`) loop returning a 2-tuple.
5. Internal recursive `jp` loop returning a 2-tuple.
6. Mixed callers of one callee: non-escaping caller, pure escaping caller, partially escaping
   caller with lazy materialization on the cold arm, and direct exported callee call.
7. Direct `case` scrutiny elimination on a returned product.
8. Negative / safety controls: written ownership contracts, mixed-ctor returns, `Nat` ctors,
   non-tail self-calls, and out-of-range arities (`0` and `5`). -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.UnboxReturnTests

open IxCC IxCC.Fir IxCC.Ixon IxCC.Own.Plain

/-! ## 1. Axiom fences & exported theorem API -/

/-- info: 'IxCC.Own.Plain.UnboxReturn.unpackRetCode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.UnboxReturn.unpackRetCode_eq

/-- info: 'IxCC.Own.Plain.UnboxReturn.unboxReturnWith_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.UnboxReturn.unboxReturnWith_sim

/-- info: 'IxCC.Own.Plain.UnboxReturn.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.UnboxReturn.run_sim

/-- info: 'IxCC.Own.Plain.UnboxReturn.run_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.UnboxReturn.run_retained

/-- info: 'IxCC.Own.Plain.UnboxReturn.unboxReturn_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.UnboxReturn.unboxReturn_sound

example (P : Program) (i : Nat × List Nat) :
    Sem.Sim Eq UnboxReturn.clockMap (firRun P i) (firRun (UnboxReturn.run .leaf P) i) :=
  UnboxReturn.run_sim .leaf P i

example (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Sem.Lang.behaviour P i) (Sem.Lang.behaviour (UnboxReturn.run .leaf P) i) :=
  UnboxReturn.run_retained .leaf P i

example (P : Program) : Sem.Refines P (UnboxReturn.run .leaf P) :=
  UnboxReturn.unboxReturn_sound .leaf P

/-! ## Shared constructor / program builders & equality helpers -/

private def litN (n : Nat) : Arg := .lit (.nat n)

private def valEq : Val → Val → Bool
  | .lit l1, .lit l2 => l1 == l2
  | .ctor c1 fs1, .ctor c2 fs2 => c1 == c2 && valsEq fs1 fs2
  | .erased, .erased => true
  | _, _ => false
where
  valsEq : List Val → List Val → Bool
    | [], [] => true
    | v1 :: r1, v2 :: r2 => valEq v1 v2 && valsEq r1 r2
    | _, _ => false

private def resEq : Sem.Result Val → Sem.Result Val → Bool
  | .ok v1, .ok v2 => valEq v1 v2
  | .trap, .trap => true
  | .stuck, .stuck => true
  | .timeout, .timeout => true
  | .resource e1, .resource e2 => e1 == e2
  | _, _ => false

private def kBoolFalse : Key.CtorKey := .src 10
private def kBoolTrue  : Key.CtorKey := .src 11
private def kNatZero   : Key.CtorKey := .src 12
private def kNatSucc   : Key.CtorKey := .src 13
private def kProd2     : Key.CtorKey := .src 20
private def kProd3     : Key.CtorKey := .src 21
private def kProd4     : Key.CtorKey := .src 22
private def kUnit0     : Key.CtorKey := .src 23
private def kProd5     : Key.CtorKey := .src 24
private def kLeft      : Key.CtorKey := .src 25
private def kRight     : Key.CtorKey := .src 26

private def mkCtor (k : Key.CtorKey) (tag nobj : Nat) : CtorInfo :=
  { key := k, tag := tag, nobj := nobj, fieldKinds := List.replicate nobj .shared }

private def ciBoolFalse : CtorInfo := mkCtor kBoolFalse 0 0
private def ciBoolTrue  : CtorInfo := mkCtor kBoolTrue  1 0
private def ciNatZero   : CtorInfo := mkCtor kNatZero   0 0
private def ciNatSucc   : CtorInfo := mkCtor kNatSucc   1 1
private def ciProd2     : CtorInfo := mkCtor kProd2     0 2
private def ciProd3     : CtorInfo := mkCtor kProd3     0 3
private def ciProd4     : CtorInfo := mkCtor kProd4     0 4
private def ciUnit0     : CtorInfo := mkCtor kUnit0     0 0
private def ciProd5     : CtorInfo := mkCtor kProd5     0 5
private def ciLeft      : CtorInfo := mkCtor kLeft      0 1
private def ciRight     : CtorInfo := mkCtor kRight     1 1

private def stdKnown : Lam.Known :=
  { natZero := some kNatZero
    natSucc := some kNatSucc
    boolFalse := some kBoolFalse
    boolTrue := some kBoolTrue }

private def toLamCtor (ci : CtorInfo) : Lam.CtorInfo :=
  { key := ci.key, tag := ci.tag, arity := ci.arity }

private def stdCtors : List Lam.CtorInfo :=
  ([ciBoolFalse, ciBoolTrue, ciNatZero, ciNatSucc,
    ciProd2, ciProd3, ciProd4, ciUnit0, ciProd5, ciLeft, ciRight]).map toLamCtor

private def mkFun (id : Nat) (params : List Var) (body : Code)
    (result : V3.ResultMode := .shared) (contracts : List V3.BinderMode := []) : Fun :=
  let fd : Fun :=
    { key := .const (1000 + id) []
      params := params.map (·, .tobj)
      body := body
      result := result
      contracts := contracts }
  { fd with vars := UnboxReturn.varBoundFun fd, joins := UnboxReturn.joinBoundCode body }

private def mkProg (funs : List Fun) (exports : List FunId := [0]) : Program :=
  { funs := Src.NatMap.ofDense funs
    size := funs.length
    exports := exports
    ctors := stdCtors
    known := stdKnown }

private def funCtorCount (P : Program) (f : FunId) (ck : Key.CtorKey) : Nat :=
  match P.fun? f with
  | some fd => UnboxReturn.countCtorInCode ck fd.body
  | none => 999

private def funProjCount (P : Program) (f : FunId) (ck : Key.CtorKey) : Nat :=
  match P.fun? f with
  | some fd => UnboxReturn.countProjInCode ck fd.body
  | none => 999

mutual
private def hasCallTo (target : FunId) : Code → Bool
  | .bind _ (.call g _) k => g == target || hasCallTo target k
  | .bind _ _ k => hasCallTo target k
  | .jp _ _ _ b k => hasCallTo target b || hasCallTo target k
  | .case _ alts d => hasCallToAlts target alts || hasCallToOpt target d
  | .tcall g _ => g == target
  | .jmp _ _ | .ret _ | .trap => false

private def hasCallToAlts (target : FunId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasCallTo target b || hasCallToAlts target rest

private def hasCallToOpt (target : FunId) : Option Code → Bool
  | none => false
  | some c => hasCallTo target c
end

private def funHasCallTo (P : Program) (f target : FunId) : Bool :=
  match P.fun? f with
  | some fd => hasCallTo target fd.body
  | none => false

private def checkParity (P : Program) (r : Nat) (inputs : List (List Nat)) (clock : Nat := 120) : Bool :=
  let P' := UnboxReturn.run .leaf P
  inputs.all fun args =>
    resEq (firRun P (r, args) clock) (firRun P' (r, args) clock)

private def isOkNat (r : Sem.Result Val) (n : Nat) : Bool :=
  resEq r (.ok (.lit (.nat n)))

/-! ## 2. Fixture 1: 2-tuple (`Array × Nat`) return unboxing -/

-- Callee f1(n, v): builds `a0 := replicate n v`, pushes `v + 1`, computes `sz := size a1`,
-- returns `Prod2 a1 sz`.
private def f1ArrPair : Fun :=
  mkFun 1 [0, 1] <|
    .bind 2 (.prim (.arr .replicate) [.var 0, .var 1]) <|
    .bind 3 (.prim .natAdd [.var 1, litN 1]) <|
    .bind 4 (.prim (.arr .push) [.var 2, .var 3]) <|
    .bind 5 (.prim (.arr .size) [.var 4]) <|
    .bind 6 (.ctor ciProd2 [.var 4, .var 5]) <|
    .ret (.var 6)

-- Caller f0(n, v): calls `f1(n, v)`, unpacks `(arr, sz)`, returns `arr[n] + sz`.
private def f0ArrPairCaller : Fun :=
  mkFun 0 [0, 1] <|
    .bind 2 (.call 1 [.var 0, .var 1]) <|
    .bind 3 (.proj 2 kProd2 0) <|
    .bind 4 (.proj 2 kProd2 1) <|
    .bind 5 (.prim (.arr .get) [.var 3, .var 0]) <|
    .bind 6 (.prim .natAdd [.var 5, .var 4]) <|
    .ret (.var 6)

private def progArrPair : Program := mkProg [f0ArrPairCaller, f1ArrPair] [0, 1]
private def progArrPairOpt : Program := UnboxReturn.run .leaf progArrPair

private def _guard_1 (_ : Unit) : Bool :=
  Fir.wellFormed progArrPair == true
private def _guard_2 (_ : Unit) : Bool :=
  Fir.wellFormed progArrPairOpt == true
private def _guard_3 (_ : Unit) : Bool :=
  funProjCount progArrPair 0 kProd2 == 2
private def _guard_4 (_ : Unit) : Bool :=
  funCtorCount progArrPairOpt 0 kProd2 == 0
private def _guard_5 (_ : Unit) : Bool :=
  funProjCount progArrPairOpt 0 kProd2 == 0
private def _guard_6 (_ : Unit) : Bool :=
  funHasCallTo progArrPairOpt 0 1 == false
-- Original callee preserved for export 1
private def _guard_7 (_ : Unit) : Bool :=
  funCtorCount progArrPairOpt 1 kProd2 == 1
private def _guard_8 (_ : Unit) : Bool :=
  checkParity progArrPair 0 [[0, 7], [3, 10], [5, 42]]
private def _guard_9 (_ : Unit) : Bool :=
  checkParity progArrPair 1 [[2, 9], [4, 1]]
-- Exact numerical value: arr[n] = v + 1, sz = n + 1 => (v + 1) + (n + 1)
private def _guard_10 (_ : Unit) : Bool :=
  isOkNat (firRun progArrPairOpt (0, [3, 10]) 80) 15
private def _guard_11 (_ : Unit) : Bool :=
  resEq (Fir.run progArrPair 80 0 [.lit (.nat 3), .lit (.nat 10)])
               (Fir.run progArrPairOpt 80 0 [.lit (.nat 3), .lit (.nat 10)])

/-! ## 3. Fixture 2: 3-tuple (`Array × Array × Nat`) and 4-tuple return unboxing -/

private def f1Triple : Fun :=
  mkFun 1 [0, 1] <|
    .bind 2 (.prim (.arr .replicate) [.var 0, .var 1]) <|
    .bind 3 (.prim .natAdd [.var 1, litN 10]) <|
    .bind 4 (.prim (.arr .replicate) [.var 0, .var 3]) <|
    .bind 5 (.prim .natAdd [.var 0, .var 1]) <|
    .bind 6 (.ctor ciProd3 [.var 2, .var 4, .var 5]) <|
    .ret (.var 6)

private def f0TripleCaller : Fun :=
  mkFun 0 [0, 1] <|
    .bind 2 (.call 1 [.var 0, .var 1]) <|
    .bind 3 (.proj 2 kProd3 0) <|
    .bind 4 (.proj 2 kProd3 1) <|
    .bind 5 (.proj 2 kProd3 2) <|
    .bind 6 (.prim (.arr .get) [.var 3, litN 0]) <|
    .bind 7 (.prim (.arr .get) [.var 4, litN 0]) <|
    .bind 8 (.prim .natAdd [.var 6, .var 7]) <|
    .bind 9 (.prim .natAdd [.var 8, .var 5]) <|
    .ret (.var 9)

private def progTriple : Program := mkProg [f0TripleCaller, f1Triple] [0]
private def progTripleOpt : Program := UnboxReturn.run .leaf progTriple

private def _guard_12 (_ : Unit) : Bool :=
  Fir.wellFormed progTriple == true
private def _guard_13 (_ : Unit) : Bool :=
  Fir.wellFormed progTripleOpt == true
private def _guard_14 (_ : Unit) : Bool :=
  funCtorCount progTripleOpt 0 kProd3 == 0
private def _guard_15 (_ : Unit) : Bool :=
  funProjCount progTripleOpt 0 kProd3 == 0
-- Copy gate: with the callee (constant 1001) `@[no_rc]` and the caller (constant 1000)
-- unasserted, the callee's body is not spliced into the caller; a `@[no_alloc]` caller takes it.
private def _guard_16 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run ((Src.NatMap.leaf : CopyGate.Gate).insert 1001
    { alloc := .noRc }) progTriple) 0 1 == true
private def _guard_17 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run (((Src.NatMap.leaf : CopyGate.Gate).insert 1001
    { alloc := .noRc }).insert 1000 { alloc := .noAlloc }) progTriple) 0 1 == false
private def _guard_18 (_ : Unit) : Bool :=
  funHasCallTo progTripleOpt 0 1 == false
private def _guard_19 (_ : Unit) : Bool :=
  checkParity progTriple 0 [[1, 5], [4, 20]]
private def _guard_20 (_ : Unit) : Bool :=
  isOkNat (firRun progTripleOpt (0, [4, 20]) 80) 74

private def f1Quad : Fun :=
  mkFun 1 [0, 1] <|
    .bind 2 (.prim .natAdd [.var 0, litN 1]) <|
    .bind 3 (.prim .natAdd [.var 1, litN 2]) <|
    .bind 4 (.prim .natMul [.var 0, .var 1]) <|
    .bind 5 (.prim .natAdd [.var 2, .var 3]) <|
    .bind 6 (.ctor ciProd4 [.var 2, .var 3, .var 4, .var 5]) <|
    .ret (.var 6)

private def f0QuadCaller : Fun :=
  mkFun 0 [0, 1] <|
    .bind 2 (.call 1 [.var 0, .var 1]) <|
    .bind 3 (.proj 2 kProd4 0) <|
    .bind 4 (.proj 2 kProd4 1) <|
    .bind 5 (.proj 2 kProd4 2) <|
    .bind 6 (.proj 2 kProd4 3) <|
    .bind 7 (.prim .natAdd [.var 3, .var 4]) <|
    .bind 8 (.prim .natAdd [.var 5, .var 6]) <|
    .bind 9 (.prim .natAdd [.var 7, .var 8]) <|
    .ret (.var 9)

private def progQuad : Program := mkProg [f0QuadCaller, f1Quad] [0]
private def progQuadOpt : Program := UnboxReturn.run .leaf progQuad

private def _guard_21 (_ : Unit) : Bool :=
  Fir.wellFormed progQuad == true
private def _guard_22 (_ : Unit) : Bool :=
  Fir.wellFormed progQuadOpt == true
private def _guard_23 (_ : Unit) : Bool :=
  funCtorCount progQuadOpt 0 kProd4 == 0
private def _guard_24 (_ : Unit) : Bool :=
  funProjCount progQuadOpt 0 kProd4 == 0
private def _guard_25 (_ : Unit) : Bool :=
  funHasCallTo progQuadOpt 0 1 == false
private def _guard_26 (_ : Unit) : Bool :=
  checkParity progQuad 0 [[2, 3], [5, 7]]
private def _guard_27 (_ : Unit) : Bool :=
  isOkNat (firRun progQuadOpt (0, [2, 3]) 80) 22

/-! ## 4. Fixture 3: Self-tail-recursive (`tcall`) loop returning a 2-tuple -/

-- Callee f1(arr, idx, acc): while idx > 0, sets arr[idx - 1] := acc, recurses via tcall
-- with (arr', idx - 1, acc + 1); at idx == 0 returns `Prod2 arr acc`.
private def f1SelfRec : Fun :=
  mkFun 1 [0, 1, 2] <|
    .bind 3 (.prim .natBeq [.var 1, litN 0]) <|
    .case 3
      [ .mk kBoolTrue <|
          .bind 4 (.ctor ciProd2 [.var 0, .var 2]) <|
          .ret (.var 4),
        .mk kBoolFalse <|
          .bind 5 (.prim .natSub [.var 1, litN 1]) <|
          .bind 6 (.prim (.arr .set) [.var 0, .var 5, .var 2]) <|
          .bind 7 (.prim .natAdd [.var 2, litN 1]) <|
          .tcall 1 [.var 6, .var 5, .var 7] ]
      none

-- Caller f0(n): allocates array of length n, calls f1(arr, n, 1), projects (arr', acc),
-- returns `arr'[0] + acc`.
private def f0SelfRecCaller : Fun :=
  mkFun 0 [0] <|
    .bind 1 (.prim (.arr .replicate) [.var 0, litN 0]) <|
    .bind 2 (.call 1 [.var 1, .var 0, litN 1]) <|
    .bind 3 (.proj 2 kProd2 0) <|
    .bind 4 (.proj 2 kProd2 1) <|
    .bind 5 (.prim (.arr .get) [.var 3, litN 0]) <|
    .bind 6 (.prim .natAdd [.var 5, .var 4]) <|
    .ret (.var 6)

private def progSelfRec : Program := mkProg [f0SelfRecCaller, f1SelfRec] [0]
private def progSelfRecOpt : Program := UnboxReturn.run .leaf progSelfRec

private def _guard_28 (_ : Unit) : Bool :=
  Fir.wellFormed progSelfRec == true
private def _guard_29 (_ : Unit) : Bool :=
  Fir.wellFormed progSelfRecOpt == true
private def _guard_30 (_ : Unit) : Bool :=
  funCtorCount progSelfRecOpt 0 kProd2 == 0
private def _guard_31 (_ : Unit) : Bool :=
  funProjCount progSelfRecOpt 0 kProd2 == 0
private def _guard_32 (_ : Unit) : Bool :=
  funHasCallTo progSelfRecOpt 0 1 == false
private def _guard_33 (_ : Unit) : Bool :=
  checkParity progSelfRec 0 [[1], [3], [5]] 200
-- For n = 4: arr[3]=1, arr[2]=2, arr[1]=3, arr[0]=4, acc=5 => 4 + 5 = 9
private def _guard_34 (_ : Unit) : Bool :=
  isOkNat (firRun progSelfRecOpt (0, [4]) 200) 9

/-! ## 5. Fixture 4: Internal recursive `jp` loop returning a 2-tuple -/

-- Callee f1(arr, n): runs recursive join loop j0(a, i, s) summing indices & writing arr[i] := s,
-- on exit returns `Prod2 a s`.
private def f1InternalJp : Fun :=
  mkFun 1 [0, 1] <|
    .jp 0 [2, 3, 4] true
      (.bind 5 (.prim .natBeq [.var 3, litN 0]) <|
       .case 5
         [ .mk kBoolTrue <|
             .bind 6 (.ctor ciProd2 [.var 2, .var 4]) <|
             .ret (.var 6),
           .mk kBoolFalse <|
             .bind 7 (.prim .natSub [.var 3, litN 1]) <|
             .bind 8 (.prim .natAdd [.var 4, .var 3]) <|
             .bind 9 (.prim (.arr .set) [.var 2, .var 7, .var 8]) <|
             .jmp 0 [.var 9, .var 7, .var 8] ]
         none)
      (.jmp 0 [.var 0, .var 1, litN 0])

private def f0InternalJpCaller : Fun :=
  mkFun 0 [0] <|
    .bind 1 (.prim (.arr .replicate) [.var 0, litN 0]) <|
    .bind 2 (.call 1 [.var 1, .var 0]) <|
    .bind 3 (.proj 2 kProd2 0) <|
    .bind 4 (.proj 2 kProd2 1) <|
    .bind 5 (.prim (.arr .get) [.var 3, litN 0]) <|
    .bind 6 (.prim .natAdd [.var 5, .var 4]) <|
    .ret (.var 6)

private def progInternalJp : Program := mkProg [f0InternalJpCaller, f1InternalJp] [0]
private def progInternalJpOpt : Program := UnboxReturn.run .leaf progInternalJp

private def _guard_35 (_ : Unit) : Bool :=
  Fir.wellFormed progInternalJp == true
private def _guard_36 (_ : Unit) : Bool :=
  Fir.wellFormed progInternalJpOpt == true
private def _guard_37 (_ : Unit) : Bool :=
  funCtorCount progInternalJpOpt 0 kProd2 == 0
private def _guard_38 (_ : Unit) : Bool :=
  funProjCount progInternalJpOpt 0 kProd2 == 0
private def _guard_39 (_ : Unit) : Bool :=
  funHasCallTo progInternalJpOpt 0 1 == false
private def _guard_40 (_ : Unit) : Bool :=
  checkParity progInternalJp 0 [[1], [3], [5]] 200
-- For n = 3: i=3->s=3, i=2->s=5, i=1->s=6, arr[0]=6, final s=6 => 6 + 6 = 12
private def _guard_41 (_ : Unit) : Bool :=
  isOkNat (firRun progInternalJpOpt (0, [3]) 200) 12

/-! ## 6. Fixture 5: Mixed callers (non-escaping, pure escaping, partially escaping, exported) -/

-- Callee f3(x, y): returns `Prod2 (x + 1) (y + 2)`.
private def f3MkPair : Fun :=
  mkFun 3 [0, 1] <|
    .bind 2 (.prim .natAdd [.var 0, litN 1]) <|
    .bind 3 (.prim .natAdd [.var 1, litN 2]) <|
    .bind 4 (.ctor ciProd2 [.var 2, .var 3]) <|
    .ret (.var 4)

-- Caller f0 (non-escaping): projects both fields and sums.
private def f0NonEsc : Fun :=
  mkFun 0 [0, 1] <|
    .bind 2 (.call 3 [.var 0, .var 1]) <|
    .bind 3 (.proj 2 kProd2 0) <|
    .bind 4 (.proj 2 kProd2 1) <|
    .bind 5 (.prim .natAdd [.var 3, .var 4]) <|
    .ret (.var 5)

-- Caller f1 (pure escaping): returns the pair untouched (no proj/case).
private def f1PureEsc : Fun :=
  mkFun 1 [0, 1] <|
    .bind 2 (.call 3 [.var 0, .var 1]) <|
    .ret (.var 2)

-- Caller f2 (mixed): if flag == 0 (hot arm), projects & returns `a + b`;
-- otherwise (cold arm), returns the boxed pair `r` (lazy materialization).
private def f2MixedEsc : Fun :=
  mkFun 2 [0, 1, 2] <|
    .bind 3 (.call 3 [.var 0, .var 1]) <|
    .bind 4 (.prim .natBeq [.var 2, litN 0]) <|
    .case 4
      [ .mk kBoolTrue <|
          .bind 5 (.proj 3 kProd2 0) <|
          .bind 6 (.proj 3 kProd2 1) <|
          .bind 7 (.prim .natAdd [.var 5, .var 6]) <|
          .ret (.var 7),
        .mk kBoolFalse <|
          .ret (.var 3) ]
      none

-- Caller f4 (two-arm escaping): projects field 0, then both arms escape `r` —
-- materialization hoists once above `case` to preserve SSA uniqueness (`Fir.wellFormed`).
private def f4TwoArmEsc : Fun :=
  mkFun 4 [0, 1, 2] <|
    .bind 3 (.call 3 [.var 0, .var 1]) <|
    .bind 4 (.proj 3 kProd2 0) <|
    .bind 5 (.prim .natBeq [.var 2, litN 0]) <|
    .case 5
      [ .mk kBoolTrue (.ret (.var 3)),
        .mk kBoolFalse <|
          .bind 6 (.ctor ciProd2 [.var 4, .var 3]) <|
          .ret (.var 6) ]
      none

private def progMixed : Program :=
  mkProg [f0NonEsc, f1PureEsc, f2MixedEsc, f3MkPair, f4TwoArmEsc] [0, 1, 2, 3, 4]
private def progMixedOpt : Program := UnboxReturn.run .leaf progMixed

private def _guard_42 (_ : Unit) : Bool :=
  Fir.wellFormed progMixed == true
private def _guard_43 (_ : Unit) : Bool :=
  Fir.wellFormed progMixedOpt == true
-- Non-escaping caller: 0 ctor, 0 proj, no call to f3
private def _guard_44 (_ : Unit) : Bool :=
  funCtorCount progMixedOpt 0 kProd2 == 0
private def _guard_45 (_ : Unit) : Bool :=
  funProjCount progMixedOpt 0 kProd2 == 0
private def _guard_46 (_ : Unit) : Bool :=
  funHasCallTo progMixedOpt 0 3 == false
-- Pure escaping caller: left untouched, still calls f3
private def _guard_47 (_ : Unit) : Bool :=
  funHasCallTo progMixedOpt 1 3 == true
private def _guard_48 (_ : Unit) : Bool :=
  funCtorCount progMixedOpt 1 kProd2 == 0
-- Mixed caller: unboxed into jCont, 0 proj, lazy materialization on cold arm only (1 ctor)
private def _guard_49 (_ : Unit) : Bool :=
  funHasCallTo progMixedOpt 2 3 == false
private def _guard_50 (_ : Unit) : Bool :=
  funProjCount progMixedOpt 2 kProd2 == 0
private def _guard_51 (_ : Unit) : Bool :=
  funCtorCount progMixedOpt 2 kProd2 == 1
-- Exported callee f3 preserved
private def _guard_52 (_ : Unit) : Bool :=
  funCtorCount progMixedOpt 3 kProd2 == 1
-- Two-arm escaping caller: SSA-valid, 0 proj, 1 hoisted materialization + 1 outer ctor = 2
private def _guard_53 (_ : Unit) : Bool :=
  funHasCallTo progMixedOpt 4 3 == false
private def _guard_54 (_ : Unit) : Bool :=
  funProjCount progMixedOpt 4 kProd2 == 0
private def _guard_55 (_ : Unit) : Bool :=
  funCtorCount progMixedOpt 4 kProd2 == 2
-- Exact parity across all 5 exports (including both hot & cold arms of f2 and f4)
private def _guard_56 (_ : Unit) : Bool :=
  checkParity progMixed 0 [[3, 4], [10, 20]]
private def _guard_57 (_ : Unit) : Bool :=
  checkParity progMixed 1 [[3, 4], [10, 20]]
private def _guard_58 (_ : Unit) : Bool :=
  checkParity progMixed 2 [[3, 4, 0], [3, 4, 1], [10, 20, 0], [10, 20, 1]]
private def _guard_59 (_ : Unit) : Bool :=
  checkParity progMixed 3 [[3, 4], [10, 20]]
private def _guard_60 (_ : Unit) : Bool :=
  checkParity progMixed 4 [[3, 4, 0], [3, 4, 1], [10, 20, 0], [10, 20, 1]]

/-! ## 7. Fixture 6: Direct `case` scrutiny elimination on returned product -/

private def f0CaseCaller : Fun :=
  mkFun 0 [0, 1] <|
    .bind 2 (.call 1 [.var 0, .var 1]) <|
    .case 2
      [ .mk kProd2 <|
          .bind 3 (.proj 2 kProd2 0) <|
          .bind 4 (.proj 2 kProd2 1) <|
          .bind 5 (.prim .natAdd [.var 3, .var 4]) <|
          .ret (.var 5) ]
      none

private def progCase : Program := mkProg [f0CaseCaller, mkFun 1 [0, 1] f3MkPair.body] [0]
private def progCaseOpt : Program := UnboxReturn.run .leaf progCase

private def _guard_61 (_ : Unit) : Bool :=
  Fir.wellFormed progCase == true
private def _guard_62 (_ : Unit) : Bool :=
  Fir.wellFormed progCaseOpt == true
private def _guard_63 (_ : Unit) : Bool :=
  funCtorCount progCaseOpt 0 kProd2 == 0
private def _guard_64 (_ : Unit) : Bool :=
  funProjCount progCaseOpt 0 kProd2 == 0
private def _guard_65 (_ : Unit) : Bool :=
  funHasCallTo progCaseOpt 0 1 == false
private def _guard_66 (_ : Unit) : Bool :=
  checkParity progCase 0 [[2, 8], [11, 19]]
private def _guard_67 (_ : Unit) : Bool :=
  isOkNat (firRun progCaseOpt (0, [2, 8]) 80) 13

/-! ## 8. Fixture 7: Negative & safety controls (must NOT unbox) -/

-- 8a. Callee with written result contract (`result := .unique`)
private def f1UniqueContract : Fun :=
  mkFun 1 [0, 1] f3MkPair.body (result := .unique)

private def progUniqueContract : Program := mkProg [f0CaseCaller, f1UniqueContract] [0]
private def _guard_68 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progUniqueContract) 0 1 == true

-- 8b. Callee with written param contract (`contracts := [.borrowed, .once]`)
private def f1ParamContract : Fun :=
  mkFun 1 [0, 1] f3MkPair.body (contracts := [.borrowed, .once])

private def progParamContract : Program := mkProg [f0CaseCaller, f1ParamContract] [0]
private def _guard_69 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progParamContract) 0 1 == true

-- 8c. Callee returning mixed constructors (`kLeft` vs `kRight`)
private def f1MixedCtor : Fun :=
  mkFun 1 [0, 1] <|
    .bind 2 (.prim .natBeq [.var 0, litN 0]) <|
    .case 2
      [ .mk kBoolTrue (.bind 3 (.ctor ciLeft [.var 1]) (.ret (.var 3))),
        .mk kBoolFalse (.bind 4 (.ctor ciRight [.var 1]) (.ret (.var 4))) ]
      none

private def f0MixedCtorCaller : Fun :=
  mkFun 0 [0, 1] <|
    .bind 2 (.call 1 [.var 0, .var 1]) <|
    .case 2
      [ .mk kLeft (.bind 3 (.proj 2 kLeft 0) (.ret (.var 3))),
        .mk kRight (.bind 4 (.proj 2 kRight 0) (.ret (.var 4))) ]
      none

private def progMixedCtor : Program := mkProg [f0MixedCtorCaller, f1MixedCtor] [0]
private def _guard_70 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progMixedCtor) 0 1 == true

-- 8d. Callee returning a `Nat` constructor (`known.natSucc`)
private def f1NatCtor : Fun :=
  mkFun 1 [0] <|
    .bind 1 (.ctor ciNatSucc [.var 0]) <|
    .ret (.var 1)

private def f0NatCtorCaller : Fun :=
  mkFun 0 [0] <|
    .bind 1 (.call 1 [.var 0]) <|
    .bind 2 (.proj 1 kNatSucc 0) <|
    .ret (.var 2)

private def progNatCtor : Program := mkProg [f0NatCtorCaller, f1NatCtor] [0]
private def _guard_71 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progNatCtor) 0 1 == true

-- 8e. Callee with non-tail self-call (not tail-recursive)
private def f1NonTailRec : Fun :=
  mkFun 1 [0] <|
    .bind 1 (.prim .natBeq [.var 0, litN 0]) <|
    .case 1
      [ .mk kBoolTrue (.bind 2 (.ctor ciProd2 [litN 0, litN 0]) (.ret (.var 2))),
        .mk kBoolFalse <|
          .bind 3 (.prim .natSub [.var 0, litN 1]) <|
          .bind 4 (.call 1 [.var 3]) <|
          .bind 5 (.proj 4 kProd2 0) <|
          .bind 6 (.ctor ciProd2 [.var 5, .var 0]) <|
          .ret (.var 6) ]
      none

private def f0NonTailCaller : Fun :=
  mkFun 0 [0] <|
    .bind 1 (.call 1 [.var 0]) <|
    .bind 2 (.proj 1 kProd2 0) <|
    .ret (.var 2)

private def progNonTail : Program := mkProg [f0NonTailCaller, f1NonTailRec] [0]
private def _guard_72 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progNonTail) 0 1 == true

-- 8f. Out-of-range arity: arity 0 (`ciUnit0`) and arity 17 (`> maxFields = 16`),
-- while arity 5 (`ciProd5`) unboxes cleanly.
private def f1Unit0 : Fun :=
  mkFun 1 [0] (.bind 1 (.ctor ciUnit0 []) (.ret (.var 1)))
private def f0Unit0Caller : Fun :=
  mkFun 0 [0] <|
    .bind 1 (.call 1 [.var 0]) <|
    .case 1 [.mk kUnit0 (.ret (.var 0))] none
private def progUnit0 : Program := mkProg [f0Unit0Caller, f1Unit0] [0]
private def _guard_73 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progUnit0) 0 1 == true

private def f1Prod5 : Fun :=
  mkFun 1 [0] <|
    .bind 1 (.ctor ciProd5 [.var 0, .var 0, .var 0, .var 0, .var 0]) <|
    .ret (.var 1)
private def f0Prod5Caller : Fun :=
  mkFun 0 [0] <|
    .bind 1 (.call 1 [.var 0]) <|
    .bind 2 (.proj 1 kProd5 0) <|
    .ret (.var 2)
private def progProd5 : Program := mkProg [f0Prod5Caller, f1Prod5] [0]
private def _guard_74 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progProd5) 0 1 == false
private def _guard_75 (_ : Unit) : Bool :=
  checkParity progProd5 0 [[0], [7], [42]]

private def kProd17 : Key.CtorKey := .src 27
private def ciProd17 : CtorInfo := mkCtor kProd17 0 17
private def f1Prod17 : Fun :=
  mkFun 1 [0] <|
    .bind 1 (.ctor ciProd17 (List.replicate 17 (.var 0))) <|
    .ret (.var 1)
private def f0Prod17Caller : Fun :=
  mkFun 0 [0] <|
    .bind 1 (.call 1 [.var 0]) <|
    .bind 2 (.proj 1 kProd17 0) <|
    .ret (.var 2)
private def progProd17 : Program :=
  { mkProg [f0Prod17Caller, f1Prod17] [0] with ctors := toLamCtor ciProd17 :: stdCtors }
private def _guard_76 (_ : Unit) : Bool :=
  funHasCallTo (UnboxReturn.run .leaf progProd17) 0 1 == true


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.UnboxReturnTests"
  r.check "L202" (_guard_1 ())
  r.check "L203" (_guard_2 ())
  r.check "L204" (_guard_3 ())
  r.check "L205" (_guard_4 ())
  r.check "L206" (_guard_5 ())
  r.check "L207" (_guard_6 ())
  r.check "L209" (_guard_7 ())
  r.check "L210" (_guard_8 ())
  r.check "L211" (_guard_9 ())
  r.check "L213" (_guard_10 ())
  r.check "L214" (_guard_11 ())
  r.check "L243" (_guard_12 ())
  r.check "L244" (_guard_13 ())
  r.check "L245" (_guard_14 ())
  r.check "L246" (_guard_15 ())
  r.check "L249" (_guard_16 ())
  r.check "L251" (_guard_17 ())
  r.check "L253" (_guard_18 ())
  r.check "L254" (_guard_19 ())
  r.check "L255" (_guard_20 ())
  r.check "L281" (_guard_21 ())
  r.check "L282" (_guard_22 ())
  r.check "L283" (_guard_23 ())
  r.check "L284" (_guard_24 ())
  r.check "L285" (_guard_25 ())
  r.check "L286" (_guard_26 ())
  r.check "L287" (_guard_27 ())
  r.check "L322" (_guard_28 ())
  r.check "L323" (_guard_29 ())
  r.check "L324" (_guard_30 ())
  r.check "L325" (_guard_31 ())
  r.check "L326" (_guard_32 ())
  r.check "L327" (_guard_33 ())
  r.check "L329" (_guard_34 ())
  r.check "L364" (_guard_35 ())
  r.check "L365" (_guard_36 ())
  r.check "L366" (_guard_37 ())
  r.check "L367" (_guard_38 ())
  r.check "L368" (_guard_39 ())
  r.check "L369" (_guard_40 ())
  r.check "L371" (_guard_41 ())
  r.check "L432" (_guard_42 ())
  r.check "L433" (_guard_43 ())
  r.check "L435" (_guard_44 ())
  r.check "L436" (_guard_45 ())
  r.check "L437" (_guard_46 ())
  r.check "L439" (_guard_47 ())
  r.check "L440" (_guard_48 ())
  r.check "L442" (_guard_49 ())
  r.check "L443" (_guard_50 ())
  r.check "L444" (_guard_51 ())
  r.check "L446" (_guard_52 ())
  r.check "L448" (_guard_53 ())
  r.check "L449" (_guard_54 ())
  r.check "L450" (_guard_55 ())
  r.check "L452" (_guard_56 ())
  r.check "L453" (_guard_57 ())
  r.check "L454" (_guard_58 ())
  r.check "L455" (_guard_59 ())
  r.check "L456" (_guard_60 ())
  r.check "L474" (_guard_61 ())
  r.check "L475" (_guard_62 ())
  r.check "L476" (_guard_63 ())
  r.check "L477" (_guard_64 ())
  r.check "L478" (_guard_65 ())
  r.check "L479" (_guard_66 ())
  r.check "L480" (_guard_67 ())
  r.check "L489" (_guard_68 ())
  r.check "L496" (_guard_69 ())
  r.check "L516" (_guard_70 ())
  r.check "L531" (_guard_71 ())
  r.check "L554" (_guard_72 ())
  r.check "L564" (_guard_73 ())
  r.check "L576" (_guard_74 ())
  r.check "L577" (_guard_75 ())
  r.check "L593" (_guard_76 ())
  r.finish

end IxCCTests.Own.Plain.UnboxReturnTests
