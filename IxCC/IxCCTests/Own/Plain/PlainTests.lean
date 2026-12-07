import IxCC.Own.Plain.Check
import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Live
import IxCC.Fir.ShapeInfer

/-! Focused canonical-transfer controls. Expected action sequences are written
independently; mutants exercise the safety obligations the later refinement
must discharge. These checks do not stand in for a Fir/RC differential suite. -/

namespace IxCCTests.Own.Plain.PlainTests

open IxCC IxCC.Own.Plain
open IxCC.Fir (Var)

private def initialActions : Code → List Action
  | .act a k => a :: initialActions k
  | _ => []

private def omitFirstAction : Code → Code
  | .act _ k => k
  | c => c

private def omitFirstDrop : Code → Code
  | .act (.dec _) k => k
  | .act a k => .act a (omitFirstDrop k)
  | .bind x r k => .bind x r (omitFirstDrop k)
  | c => c

example : initialActions (lowerCode [0] [] (.ret (.var 0))) = [] := by decide +kernel
example : initialActions (lowerCode [0, 1] [] (.tcall 0 [.var 0, .var 1])) = [] := by decide +kernel
example : initialActions (lowerCode [0, 1] [] (.tcall 0 [.var 0, .var 0])) = [.inc 0 1, .dec 1] := by decide +kernel

private def aliasedCall : Fir.Code :=
  .bind 1 (.call 0 [.var 0, .var 0]) (.ret (.var 1))

example : initialActions (lowerCode [0] [] aliasedCall) = [.inc 0 1, .inc 0 1] := by decide +kernel
example : checkBody [(0, 2)] [0] aliasedCall (lowerCode [0] [] aliasedCall) = true := by decide +kernel
example : checkBody [(0, 2)] [0] aliasedCall (omitFirstAction (lowerCode [0] [] aliasedCall)) = false := by decide +kernel
example : checkBody [(0, 2)] [0] aliasedCall (omitFirstDrop (lowerCode [0] [] aliasedCall)) = false := by decide +kernel
example : checkBody [(0, 2)] [0] aliasedCall (.act (.dec 0) (lowerCode [0] [] aliasedCall)) = false := by decide +kernel

private def wrongArity : Fir.Code :=
  .bind 1 (.call 0 [.var 0]) (.ret (.var 1))
example : checkBody [(0, 2)] [0] wrongArity (lowerCode [0] [] wrongArity) = false := by decide +kernel

private def recursiveJoin : Fir.Code :=
  .jp 0 [1] true (.jmp 0 [.var 1]) (.jmp 0 [.var 0])

-- Declaration creates no new owned tokens. The recursive body keeps capture
-- zero and moves parameter one directly into the tail jump without inc/dec.
private def joinActions : Code → Option (List Var × List Action × List Action)
  | .jp _ _ captured _ body k => some (captured, initialActions body, initialActions k)
  | _ => none

example : joinActions (lowerCode [0] [] recursiveJoin) =
    some ([0], [], [.inc 0 1]) := by decide +kernel
example : checkBody [] [0] recursiveJoin (lowerCode [0] [] recursiveJoin) = true := by decide +kernel

private def loseCapture : Code → Code
  | .jp j ps _ rec body k => .jp j ps [] rec body k
  | c => c
example : checkBody [] [0] recursiveJoin (loseCapture (lowerCode [0] [] recursiveJoin)) = false := by decide +kernel

private def unknownJoin : Fir.Code := .jmp 7 [.var 0]
example : checkBody [] [0] unknownJoin (lowerCode [0] [] unknownJoin) = false := by decide +kernel

private def illegalSelf : Fir.Code :=
  .jp 0 [1] false (.jmp 0 [.var 1]) (.jmp 0 [.var 0])
example : checkBody [] [0] illegalSelf (lowerCode [0] [] illegalSelf) = false := by decide +kernel

private def projection : Fir.Code :=
  .bind 1 (.proj 0 (.src 700) 0) (.ret (.var 1))
private def omitProjectionDup : Code → Code
  | .bind x r (.act (.inc _ _) k) => .bind x r k
  | c => c

example : checkBody [] [0] projection (lowerCode [0] [] projection) = true := by decide +kernel
example : checkBody [] [0] projection (omitProjectionDup (lowerCode [0] [] projection)) = false := by decide +kernel

-- Explicit contract-domain declines, without changing the body or its scopes.
private def ordinary : Fir.Fun :=
  { key := .const 800 [], params := [(0, .tobj)], body := .ret (.var 0) }
example : funDomain ordinary = true := by decide +kernel
example : funDomain { ordinary with result := .unique } = false := by decide +kernel
example : funDomain { ordinary with contracts := [.once] } = false := by decide +kernel

private def caller : Fir.Fun :=
  { ordinary with body := .tcall 1 [.var 0] }

private def twoFunctions (callee : Fir.Fun) : Fir.Program :=
  { funs := Src.NatMap.ofDense [caller, callee], size := 2,
    exports := [0], ctors := [], known := default }

-- Same body and same arity: only the transitive callee contract changes.
example : checkFunction (twoFunctions ordinary) 0
    (lowerCode [0] [] caller.body) = true := by decide +kernel
example : checkFunction (twoFunctions { ordinary with result := .unique }) 0
    (lowerCode [0] [] caller.body) = false := by decide +kernel
example : checkFunction (twoFunctions { ordinary with contracts := [.once] }) 0
    (lowerCode [0] [] caller.body) = false := by decide +kernel
example : checkProgram (twoFunctions ordinary)
    [lowerCode [0] [] caller.body, lowerCode [0] [] ordinary.body] = true := by decide +kernel
example : checkProgram (twoFunctions ordinary)
    [lowerCode [0] [] caller.body] = false := by decide +kernel

private def oneField : Fir.CtorInfo :=
  { key := .src 900, tag := 0, nobj := 1, fieldKinds := [.shared] }
private def construct (c : Fir.CtorInfo) : Fir.Code :=
  .bind 1 (.ctor c [.var 0]) (.ret (.var 1))
example : checkBody [] [0] (construct oneField)
    (lowerCode [0] [] (construct oneField)) = true := by decide +kernel
example : checkBody [] [0] (construct { oneField with fieldKinds := [] })
    (lowerCode [0] [] (construct { oneField with fieldKinds := [] })) = false := by decide +kernel
example : checkBody [] [0] (construct { oneField with fieldKinds := [.unique false] })
    (lowerCode [0] [] (construct { oneField with fieldKinds := [.unique false] })) = false := by decide +kernel

-- Contract-aware admission and automatic RC policy selection (`selectRcPolicy`).
example : contractFunDomain { ordinary with result := .unique } = true := by decide +kernel
example : contractFunDomain { ordinary with contracts := [.once] } = true := by decide +kernel
example : contractFunDomain { ordinary with contracts := [.erased] } = true := by decide +kernel
example : contractFunDomain { ordinary with contracts := [.uniqueBorrowed] } = true := by decide +kernel
example : checkContractPlainMap (twoFunctions { ordinary with contracts := [.once] })
    (Program.canonical (twoFunctions { ordinary with contracts := [.once] })).bodies = true := by decide +kernel

private def heapFun (contracts : List Ixon.V3.BinderMode)
    (letContracts : List (Var × Ixon.V3.LetMode) := []) : Fir.Fun :=
  { key := .const 901 [], params := [(0, .tobj)], body := construct oneField,
    contracts, letContracts }

private def singleProgram (f : Fir.Fun) : Fir.Program :=
  { funs := Src.NatMap.ofDense [f], size := 1, exports := [0], ctors := [], known := default }

-- Scalar functions select `.zeroRc`.
example : selectRcPolicy (singleProgram ordinary) = .zeroRc := by decide +kernel

-- Heap-allocating functions with `.many` or omitted contracts select `.plainRc`.
example : selectRcPolicy (singleProgram (heapFun [.many])) = .plainRc := by decide +kernel
example : selectRcPolicy (singleProgram (heapFun [])) = .plainRc := by decide +kernel

-- Heap-allocating functions whose v5 modes allow zero-RC (`0`, `1`, `&`, `!`, `!&`, `let borrow`) select `.zeroRc`.
example : selectRcPolicy (singleProgram (heapFun [.erased])) = .zeroRc := by decide +kernel
example : selectRcPolicy (singleProgram (heapFun [.once])) = .zeroRc := by decide +kernel
example : selectRcPolicy (singleProgram (heapFun [.uniqueBorrowed])) = .zeroRc := by decide +kernel
example : selectRcPolicy (singleProgram (heapFun [.borrowed])) = .zeroRc := by decide +kernel
example : selectRcPolicy (singleProgram (heapFun [.unique])) = .zeroRc := by decide +kernel
example : selectRcPolicy (singleProgram (heapFun [.once] [(1, .borrow)])) = .zeroRc := by decide +kernel
example : selectRcPolicy (singleProgram (heapFun [.once] [(1, .value .many)])) = .plainRc := by decide +kernel

/-! ## Comprehensive Usage, Ownership, Locality, and Borrow Fixture Patterns -/

private def nilKey : Key.CtorKey := .src 910
private def consKey : Key.CtorKey := .src 911
private def natZeroKey : Key.CtorKey := .src 912
private def natSuccKey : Key.CtorKey := .src 913

private def nilInfo : Fir.CtorInfo :=
  { key := nilKey, tag := 0, nobj := 0, fieldKinds := [] }

private def consInfo : Fir.CtorInfo :=
  { key := consKey, tag := 1, nobj := 2, fieldKinds := [.shared, .shared] }

private def listKnown : Lam.Known :=
  { natZero := some natZeroKey, natSucc := some natSuccKey }

private def listCtors : List Lam.CtorInfo :=
  [ { key := nilKey, tag := 0, arity := 0 },
    { key := consKey, tag := 1, arity := 2 },
    { key := natZeroKey, tag := 0, arity := 0 },
    { key := natSuccKey, tag := 1, arity := 1 } ]

private def listProgram (funs : List Fir.Fun) : Fir.Program :=
  { funs := Src.NatMap.ofDense funs,
    size := funs.length,
    exports := List.range funs.length,
    ctors := listCtors,
    known := listKnown }

-- 1. `0` (`Uses.erased`): scalar erased ghost parameter vs heap list traversal `len {0 α} (xs : List α)`.
private def scalarErasedFun : Fir.Fun :=
  { key := .const 920 [],
    params := [(0, .tobj), (1, .tobj)],
    body := .case 1
      [ .mk natZeroKey (.ret (.lit (.nat 1))),
        .mk natSuccKey (.bind 2 (.proj 1 natSuccKey 0) (.ret (.var 2))) ]
      none,
    contracts := [.erased, .many] }

private def lenBody : Fir.Code :=
  .case 1
    [ .mk nilKey (.ret (.lit (.nat 0))),
      .mk consKey
        (.bind 2 (.proj 1 consKey 1)
          (.bind 3 (.call 0 [.erased, .var 2])
            (.bind 4 (.prim .natAdd [.var 3, .lit (.nat 1)])
              (.ret (.var 4))))) ]
    none

private def lenErasedManyFun : Fir.Fun :=
  { key := .const 921 [],
    params := [(0, .tobj), (1, .tobj)],
    body := lenBody,
    contracts := [.erased, .many] }

private def lenErasedBorrowedFun : Fir.Fun :=
  { lenErasedManyFun with
    key := .const 922 [],
    contracts := [.erased, .borrowed] }

-- Scalar `Nat.succ` peeling does not touch the heap, so `0` + `.many` on scalars is `.zeroRc`.
example : codeAllocsOrProjs listKnown scalarErasedFun.body = false := by decide +kernel
example : funDomain scalarErasedFun = false := by decide +kernel
example : contractFunDomain scalarErasedFun = true := by decide +kernel
example : contractProgramDomain (listProgram [scalarErasedFun]) = true := by decide +kernel
example : checkContractPlainMap (listProgram [scalarErasedFun])
    (Program.canonical (listProgram [scalarErasedFun])).bodies = true := by decide +kernel
example : selectRcPolicy (listProgram [scalarErasedFun]) = .zeroRc := by decide +kernel

-- `len {0 α} (xs : List α)` projects `consKey` on an unannotated `.many` list parameter -> `.plainRc`,
-- whereas `len {0 α} (& xs : List α)` discharges both parameters -> `.zeroRc`.
example : codeAllocsOrProjs listKnown lenBody = true := by decide +kernel
example : funDomain lenErasedManyFun = false := by decide +kernel
example : contractFunDomain lenErasedManyFun = true := by decide +kernel
example : contractProgramDomain (listProgram [lenErasedManyFun]) = true := by decide +kernel
example : checkContractPlainMap (listProgram [lenErasedManyFun])
    (Program.canonical (listProgram [lenErasedManyFun])).bodies = true := by decide +kernel
example : selectRcPolicy (listProgram [lenErasedManyFun]) = .plainRc := by decide +kernel
example : contractProgramDomain (listProgram [lenErasedBorrowedFun]) = true := by decide +kernel
example : selectRcPolicy (listProgram [lenErasedBorrowedFun]) = .zeroRc := by decide +kernel

-- 2. `1` (`BinderMode.once`): single-use list consumer / constructor (`linCons (1 xs : List Nat)` -> `.zeroRc`).
private def linConsBody : Fir.Code :=
  .bind 1 (.arg (.lit (.nat 42)))
    (.bind 2 (.ctor consInfo [.var 1, .var 0])
      (.ret (.var 2)))

private def linConsFun : Fir.Fun :=
  { key := .const 923 [],
    params := [(0, .tobj)],
    body := linConsBody,
    contracts := [.once] }

private def manyConsFun : Fir.Fun :=
  { linConsFun with key := .const 924 [], contracts := [.many] }

example : codeAllocsOrProjs listKnown linConsBody = true := by decide +kernel
example : funDomain linConsFun = false := by decide +kernel
example : contractFunDomain linConsFun = true := by decide +kernel
example : contractProgramDomain (listProgram [linConsFun]) = true := by decide +kernel
example : checkContractPlainMap (listProgram [linConsFun])
    (Program.canonical (listProgram [linConsFun])).bodies = true := by decide +kernel
example : selectRcPolicy (listProgram [linConsFun]) = .zeroRc := by decide +kernel
example : selectRcPolicy (listProgram [manyConsFun]) = .plainRc := by decide +kernel

-- 3. `!&` (`BinderMode.uniqueBorrowed`): unique-borrowed list reader (`affHead (!& xs : List Nat)` -> `.zeroRc`).
private def affHeadBody : Fir.Code :=
  .case 0
    [ .mk nilKey (.ret (.lit (.nat 0))),
      .mk consKey (.bind 1 (.proj 0 consKey 0) (.ret (.var 1))) ]
    none

private def affHeadFun : Fir.Fun :=
  { key := .const 925 [],
    params := [(0, .tobj)],
    body := affHeadBody,
    contracts := [.uniqueBorrowed] }

private def manyHeadFun : Fir.Fun :=
  { affHeadFun with key := .const 926 [], contracts := [.many] }

example : codeAllocsOrProjs listKnown affHeadBody = true := by decide +kernel
example : funDomain affHeadFun = false := by decide +kernel
example : contractFunDomain affHeadFun = true := by decide +kernel
example : contractProgramDomain (listProgram [affHeadFun]) = true := by decide +kernel
example : checkContractPlainMap (listProgram [affHeadFun])
    (Program.canonical (listProgram [affHeadFun])).bodies = true := by decide +kernel
example : selectRcPolicy (listProgram [affHeadFun]) = .zeroRc := by decide +kernel
example : selectRcPolicy (listProgram [manyHeadFun]) = .plainRc := by decide +kernel

-- 4. `&` (`BinderMode.borrowed`) & `let borrow` (`LetMode.borrow`):
-- borrowed list length / lookup (`borrowLen (& xs : List Nat)` with `let borrow (& v) := xs` -> `.zeroRc`).
private def borrowLenBody : Fir.Code :=
  .bind 1 (.arg (.var 0))
    (.jp 0 [2, 3] true
      (.case 2
        [ .mk nilKey (.ret (.var 3)),
          .mk consKey
            (.bind 4 (.proj 2 consKey 1)
              (.bind 5 (.prim .natAdd [.var 3, .lit (.nat 1)])
                (.jmp 0 [.var 4, .var 5]))) ]
        none)
      (.jmp 0 [.var 1, .lit (.nat 0)]))

private def borrowLenFun : Fir.Fun :=
  { key := .const 927 [],
    params := [(0, .tobj)],
    body := borrowLenBody,
    result := .borrowed,
    contracts := [.borrowed],
    letContracts := [(1, .borrow)] }

private def borrowLenUnannotatedLetFun : Fir.Fun :=
  { borrowLenFun with
    key := .const 928 [],
    letContracts := [(1, .value .many)] }

example : codeAllocsOrProjs listKnown borrowLenBody = true := by decide +kernel
example : funDomain borrowLenFun = false := by decide +kernel
example : contractFunDomain borrowLenFun = true := by decide +kernel
example : contractProgramDomain (listProgram [borrowLenFun]) = true := by decide +kernel
example : checkContractPlainMap (listProgram [borrowLenFun])
    (Program.canonical (listProgram [borrowLenFun])).bodies = true := by decide +kernel
example : selectRcPolicy (listProgram [borrowLenFun]) = .zeroRc := by decide +kernel
example : selectRcPolicy (listProgram [borrowLenUnannotatedLetFun]) = .plainRc := by decide +kernel

-- 5. `!` (`BinderMode.unique` / `ResultMode.unique`): unique in-place list reversal / accumulator
-- (`revUnique (! xs : List Nat) (! acc : List Nat) : ! List Nat` -> `.zeroRc`)
-- contrasted against `.many` (`revMany` -> `.plainRc`) and half-annotated (`revHalfUnique` -> `.plainRc`).
private def revAccBody : Fir.Code :=
  .case 0
    [ .mk nilKey (.ret (.var 1)),
      .mk consKey
        (.bind 2 (.proj 0 consKey 0)
          (.bind 3 (.proj 0 consKey 1)
            (.bind 4 (.ctor consInfo [.var 2, .var 1])
              (.tcall 0 [.var 3, .var 4])))) ]
    none

private def revUniqueFun : Fir.Fun :=
  { key := .const 929 [],
    params := [(0, .tobj), (1, .tobj)],
    body := revAccBody,
    result := .unique,
    contracts := [.unique, .unique] }

private def revManyFun : Fir.Fun :=
  { key := .const 930 [],
    params := [(0, .tobj), (1, .tobj)],
    body := revAccBody,
    result := .shared,
    contracts := [.many, .many] }

private def revHalfUniqueFun : Fir.Fun :=
  { key := .const 931 [],
    params := [(0, .tobj), (1, .tobj)],
    body := revAccBody,
    result := .unique,
    contracts := [.many, .unique] }

example : codeAllocsOrProjs listKnown revAccBody = true := by decide +kernel
example : funDomain revUniqueFun = false := by decide +kernel
example : funDomain revManyFun = true := by decide +kernel
example : contractFunDomain revUniqueFun = true := by decide +kernel
example : contractFunDomain revManyFun = true := by decide +kernel
example : contractFunDomain revHalfUniqueFun = true := by decide +kernel
example : contractProgramDomain (listProgram [revUniqueFun]) = true := by decide +kernel
example : contractProgramDomain (listProgram [revManyFun]) = true := by decide +kernel
example : contractProgramDomain (listProgram [revHalfUniqueFun]) = true := by decide +kernel
example : checkContractPlainMap (listProgram [revUniqueFun])
    (Program.canonical (listProgram [revUniqueFun])).bodies = true := by decide +kernel
example : selectRcPolicy (listProgram [revUniqueFun]) = .zeroRc := by decide +kernel
example : selectRcPolicy (listProgram [revManyFun]) = .plainRc := by decide +kernel
example : selectRcPolicy (listProgram [revHalfUniqueFun]) = .plainRc := by decide +kernel

-- 6. Multi-function program combining all zero-RC annotations (`0`, `1`, `&`, `~`, `let borrow`, `!`)
-- selects `.zeroRc`, and flips to `.plainRc` as soon as an unannotated `.many` heap function is included.
private def allZeroRcProgram : Fir.Program :=
  listProgram [lenErasedBorrowedFun, linConsFun, affHeadFun, borrowLenFun, revUniqueFun, scalarErasedFun]

private def mixedRcProgram : Fir.Program :=
  listProgram [lenErasedBorrowedFun, linConsFun, affHeadFun, borrowLenFun, revUniqueFun, revManyFun]

example : contractProgramDomain allZeroRcProgram = true := by decide +kernel
example : checkContractPlainMap allZeroRcProgram (Program.canonical allZeroRcProgram).bodies = true := by decide +kernel
example : selectRcPolicy allZeroRcProgram = .zeroRc := by decide +kernel

example : contractProgramDomain mixedRcProgram = true := by decide +kernel
example : checkContractPlainMap mixedRcProgram (Program.canonical mixedRcProgram).bodies = true := by decide +kernel
example : selectRcPolicy mixedRcProgram = .plainRc := by decide +kernel

-- 7. Static immediate (`imm`) RC elision: variables bound by `.prim`, fieldless `.ctor` (`arity == 0`),
-- immediate `.arg`, `.prim` operands, and `.proj` of immediate parents emit zero `.inc` or `.dec` actions.
private def immElisionCode : Fir.Code :=
  .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)])
    (.bind 2 (.ctor nilInfo [])
      (.bind 3 (.arg (.var 1))
        (.bind 4 (.proj 1 natSuccKey 0)
          (.bind 5 (.ctor consInfo [.var 4, .var 2])
            (.ret (.var 5))))))

example : lowerCode [0, 9] [] immElisionCode =
    .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)])
      (.bind 2 (.ctor nilInfo [])
        (.bind 3 (.arg (.var 1))
          (.bind 4 (.proj 1 natSuccKey 0)
            (.bind 5 (.ctor consInfo [.var 4, .var 2])
              (.act (.dec 9) (.ret (.var 5))))))) := rfl
example : checkBody [] [0, 9] immElisionCode (lowerCode [0, 9] [] immElisionCode) = true := by decide +kernel

-- 8. Wave 5 FirOpt & Live regressions:
-- (a) SpecInline inlines leaf constructor wrappers in `bind` position (while preserving shared
-- `tcall` constructor wrappers so large match tables do not duplicate inline allocations).
private def leafCtorProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 900 [], params := [(0, .tobj), (1, .tobj)],
        body := .bind 3 (.call 1 [.var 0, .var 1]) (.ret (.var 3)) },
      { key := .const 901 [], params := [(0, .tobj), (1, .tobj)],
        body := .bind 2 (.ctor consInfo [.var 0, .var 1]) (.ret (.var 2)) }]
    size := 2, exports := [0], ctors := [], known := default }

#guard match (SpecInline.run leafCtorProg).fun? 0 with
  | some fd => match fd.body with
    | .bind 3 (.ctor _ [.var 0, .var 1]) (.ret (.var 3)) => true
    | _ => false
  | none => false

-- (b) Sink sinks pure constructor allocations past pure projections into a unique case arm.
private def sinkPastProjCode : Fir.Code :=
  .bind 2 (.ctor consInfo [.var 0, .var 1])
    (.bind 3 (.proj 0 consKey 0)
      (.case 3 [
        .mk nilKey (.ret (.var 1)),
        .mk consKey (.ret (.var 2))] none))

#guard match Sink.sinkCode sinkPastProjCode with
  | .bind 3 (.proj 0 _ 0) (.case 3 [.mk _ (.ret (.var 1)), .mk _ (.bind 2 (.ctor _ _) (.ret (.var 2)))] none) => true
  | _ => false

-- (c) UnboxProd specializes small helpers whose parameter is scrutinized by `case` on a local ctor.
private def unboxCaseProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 920 [], params := [(0, .tobj), (1, .tobj)],
        body := .bind 2 (.ctor consInfo [.var 0, .var 1]) (.tcall 1 [.var 2]) },
      { key := .const 921 [], params := [(0, .tobj)],
        body := .case 0 [
          .mk nilKey (.ret (.lit (.nat 0))),
          .mk consKey (.bind 1 (.proj 0 consKey 0) (.ret (.var 1)))] none }]
    size := 2, exports := [0]
    ctors := [{ key := nilKey, tag := 0, arity := 0 }, { key := consKey, tag := 1, arity := 2 }]
    known := default }

#guard (UnboxProd.run unboxCaseProg).size == 3

-- (e) Live.inferBorrows preserves `@borrowed` on parameters callers keep live (`kept`), while
-- allowing parameters that callers exclusively move (`moved && !kept`) to become owned.
private def projCtorBody : Fir.Code :=
  .case 0 [
    .mk nilKey (.ret (.lit (.nat 0))),
    .mk consKey
      (.bind 1 (.proj 0 consKey 0)
        (.bind 2 (.ctor nilInfo [])
          (.bind 3 (.ctor consInfo [.var 1, .var 2])
            (.ret (.var 3)))))] none

private def movedKeptProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 930 [], params := [(0, .tobj)],
        body :=
          .bind 1 (.call 1 [.var 0])
            (.bind 2 (.call 2 [.var 0])
              (.bind 3 (.ctor consInfo [.var 1, .var 2])
                (.ret (.var 3)))) },
      { key := .const 931 [], params := [(0, .tobj)], body := projCtorBody },
      { key := .const 932 [], params := [(0, .tobj)], body := projCtorBody }]
    size := 3, exports := [0]
    ctors := [{ key := nilKey, tag := 0, arity := 0 }, { key := consKey, tag := 1, arity := 2 }]
    known := default }

#guard (Live.inferBorrows movedKeptProg).getD 1 [] == [true]
#guard (Live.inferBorrows movedKeptProg).getD 2 [] == [false]

-- 9. Pillar 1 SmallInline regressions:
mutual
private def hasCallCode : Fir.Code → Bool
  | .bind _ (.call _ _) _ | .tcall _ _ => true
  | .bind _ _ k => hasCallCode k
  | .jp _ _ _ b k => hasCallCode b || hasCallCode k
  | .case _ alts d => hasCallAlts alts || hasCallOpt d
  | _ => false

private def hasCallAlts : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasCallCode b || hasCallAlts rest

private def hasCallOpt : Option Fir.Code → Bool
  | none => false
  | some c => hasCallCode c
end

mutual
private def hasJpCode : Fir.Code → Bool
  | .jp .. => true
  | .bind _ _ k => hasJpCode k
  | .case _ alts d => hasJpAlts alts || hasJpOpt d
  | _ => false

private def hasJpAlts : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasJpCode b || hasJpAlts rest

private def hasJpOpt : Option Fir.Code → Bool
  | none => false
  | some c => hasJpCode c
end

-- (a) 2-round bottom-up straight-line inlining (`main -> mid -> leaf`), zero extra `jp`:
private def smallChainProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 940 [], params := [(0, .tobj)],
        body := .bind 1 (.call 1 [.var 0]) (.ret (.var 1)), vars := 2 },
      { key := .const 941 [], params := [(0, .tobj)],
        body := .bind 1 (.call 2 [.var 0])
          (.bind 2 (.prim .natAdd [.var 1, .lit (.nat 10)]) (.ret (.var 2))), vars := 3 },
      { key := .const 942 [], params := [(0, .tobj)],
        body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)])
          (.bind 2 (.prim .natAdd [.var 1, .var 1]) (.ret (.var 2))), vars := 3 }]
    size := 3, exports := [0], ctors := [], known := default }

#guard match (SmallInline.run smallChainProg).fun? 0 with
  | some fd => !hasCallCode fd.body && !hasJpCode fd.body
  | none => false

-- (b) Branching small helper splices via non-recursive `jp` (zero continuation duplication):
private def branchingHelperProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 943 [], params := [(0, .tobj)],
        body := .bind 1 (.call 1 [.var 0])
          (.bind 2 (.prim .natAdd [.var 1, .lit (.nat 7)]) (.ret (.var 2))), vars := 3 },
      { key := .const 944 [], params := [(0, .tobj)],
        body := .case 0 [
          .mk natZeroKey (.ret (.lit (.nat 1))),
          .mk natSuccKey (.bind 1 (.proj 0 natSuccKey 0) (.ret (.var 1)))] none, vars := 2 }]
    size := 2, exports := [0], ctors := listCtors, known := listKnown }

#guard match (SmallInline.run branchingHelperProg).fun? 0 with
  | some fd => !hasCallCode fd.body && hasJpCode fd.body
  | none => false

-- (c) Self-recursive and mutually-recursive callees are NEVER inlined:
private def mutRecProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 945 [], params := [(0, .tobj)],
        body := .tcall 1 [.var 0], vars := 1 },
      { key := .const 946 [], params := [(0, .tobj)],
        body := .tcall 2 [.var 0], vars := 1 },
      { key := .const 947 [], params := [(0, .tobj)],
        body := .tcall 1 [.var 0], vars := 1 }]
    size := 3, exports := [0], ctors := [], known := default }

#guard match (SmallInline.run mutRecProg).fun? 0 with
  | some fd => hasCallCode fd.body
  | none => false

-- (d) Helpers containing a recursive `jp` are never inlined (prevents loop duplication & keeps clock exact):
private def recJpHelperProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 948 [], params := [(0, .tobj)],
        body := .bind 1 (.call 1 [.var 0]) (.ret (.var 1)), vars := 2 },
      { key := .const 949 [], params := [(0, .tobj)],
        body := .jp 0 [1] true (.ret (.var 1)) (.jmp 0 [.var 0]), vars := 2, joins := 1 }]
    size := 2, exports := [0], ctors := [], known := default }

#guard match (SmallInline.run recJpHelperProg).fun? 0 with
  | some fd => hasCallCode fd.body
  | none => false

-- (e) Single-use internal helper (`callCount == 1 && !export`, size > 80 and ≤ 200) inlines cleanly:
private def mkAddChain : Nat → Fir.Var → Fir.Code
  | 0, v => .ret (.var v)
  | n + 1, v => .bind (v + 1) (.prim .natAdd [.var v, .lit (.nat 1)]) (mkAddChain n (v + 1))

private def singleUseBigProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 950 [], params := [(0, .tobj)],
        body := .bind 1 (.call 1 [.var 0]) (.ret (.var 1)), vars := 2 },
      { key := .const 951 [], params := [(0, .tobj)],
        body := mkAddChain 90 0, vars := 91 }]
    size := 2, exports := [0], ctors := [], known := default }

#guard match (SmallInline.run singleUseBigProg).fun? 0 with
  | some fd => !hasCallCode fd.body && !hasJpCode fd.body
  | none => false

-- (f) Dead single-use callee is stubbed to `.trap` after inlining (keeping `P.size` & `programDomain`):
#guard match (SmallInline.run singleUseBigProg).fun? 1 with
  | some fd => match fd.body with | .trap => true | _ => false
  | none => false

-- (g) Single-pass Kosaraju SCC: acyclic wrapper calling a mutual cycle IS inlined,
-- while the mutually-recursive cycle itself is NOT inlined:
private def wrapperToCycleProg : Fir.Program :=
  { funs := Src.NatMap.ofDense [
      { key := .const 952 [], params := [(0, .tobj)],
        body := .bind 1 (.call 1 [.var 0]) (.ret (.var 1)), vars := 2 },
      { key := .const 953 [], params := [(0, .tobj)],
        body := .tcall 2 [.var 0], vars := 1 },
      { key := .const 954 [], params := [(0, .tobj)],
        body := .tcall 3 [.var 0], vars := 1 },
      { key := .const 955 [], params := [(0, .tobj)],
        body := .tcall 2 [.var 0], vars := 1 }]
    size := 4, exports := [0], ctors := [], known := default }

#guard match (SmallInline.run wrapperToCycleProg).fun? 0, (SmallInline.run wrapperToCycleProg).fun? 1 with
  | some f0, some f1 =>
    (match f0.body with
      | .bind 2 (.arg (.var 0)) (.bind 1 (.call 2 [.var 2]) (.ret (.var 1))) => true
      | _ => false) &&
    (match f1.body with | .trap => true | _ => false)
  | _, _ => false

/-! ## Certified Literal `arrOfList` Cons-List Fusion (`ArrLitFuse`) -/

private def arrFuseKnown : Lam.Known :=
  { listKnown with listNil := some nilKey, listCons := some consKey }

private def mkArrFuseProg (body : Fir.Code) (params : List (Fir.Var × Fir.Rep) := [(0, .tobj), (1, .tobj), (2, .tobj)])
    (vars : Nat := 20) : Fir.Program :=
  { funs := Src.NatMap.ofDense [{ key := .const 960 [], params, body, vars }]
    size := 1, exports := [0], ctors := listCtors, known := arrFuseKnown }

mutual
private def countArrOpCode (target : Src.ArrOp) : Fir.Code → Nat
  | .bind _ (.prim (.arr op) _) k => (if op == target then 1 else 0) + countArrOpCode target k
  | .bind _ _ k => countArrOpCode target k
  | .jp _ _ _ b k => countArrOpCode target b + countArrOpCode target k
  | .case _ alts d => countArrOpAlts target alts + countArrOpOpt target d
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

private def countArrOpAlts (target : Src.ArrOp) : List Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countArrOpCode target b + countArrOpAlts target rest

private def countArrOpOpt (target : Src.ArrOp) : Option Fir.Code → Nat
  | none => 0
  | some c => countArrOpCode target c
end

mutual
private def countCtorKeyCode (target : Key.CtorKey) : Fir.Code → Nat
  | .bind _ (.ctor c _) k => (if c.key == target then 1 else 0) + countCtorKeyCode target k
  | .bind _ _ k => countCtorKeyCode target k
  | .jp _ _ _ b k => countCtorKeyCode target b + countCtorKeyCode target k
  | .case _ alts d => countCtorKeyAlts target alts + countCtorKeyOpt target d
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

private def countCtorKeyAlts (target : Key.CtorKey) : List Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countCtorKeyCode target b + countCtorKeyAlts target rest

private def countCtorKeyOpt (target : Key.CtorKey) : Option Fir.Code → Nat
  | none => 0
  | some c => countCtorKeyCode target c
end

-- (a) Empty list literal `#[]` fuses to `arrEmpty 0` with 0 `List.nil` and 0 `arrOfList`:
private def fuseEmptyBody : Fir.Code :=
  .bind 3 (.ctor nilInfo [])
    (.bind 4 (.prim (.arr .ofList) [.var 3]) (.ret (.var 4)))

#guard match (ArrLitFuse.run (mkArrFuseProg fuseEmptyBody)).fun? 0 with
  | some fd =>
    countArrOpCode .ofList fd.body == 0 &&
    countArrOpCode .empty fd.body == 1 &&
    countCtorKeyCode nilKey fd.body == 0
  | none => false

-- (b) Singleton `#[v0]` fuses to `arrReplicate 1 v0` with 0 `arrSet`, 0 `List.cons`, 0 `List.nil`:
private def fuseSingletonBody : Fir.Code :=
  .bind 3 (.ctor nilInfo [])
    (.bind 4 (.ctor consInfo [.var 0, .var 3])
      (.bind 5 (.prim (.arr .ofList) [.var 4]) (.ret (.var 5))))

#guard match (ArrLitFuse.run (mkArrFuseProg fuseSingletonBody)).fun? 0 with
  | some fd =>
    countArrOpCode .ofList fd.body == 0 &&
    countArrOpCode .replicate fd.body == 1 &&
    countArrOpCode .set fd.body == 0 &&
    countCtorKeyCode consKey fd.body == 0 &&
    countCtorKeyCode nilKey fd.body == 0
  | none => false

-- (c) 3-element `#[v0, v1, v2]` fuses to 1 `arrReplicate 3 v0` + 2 `arrSet`s, eliminating all 3 cons/nil cells,
--     and agrees identically under `Fir.run`:
private def fuseThreeBody : Fir.Code :=
  .bind 3 (.ctor nilInfo [])
    (.bind 4 (.ctor consInfo [.var 2, .var 3])
      (.bind 5 (.ctor consInfo [.var 1, .var 4])
        (.bind 6 (.ctor consInfo [.var 0, .var 5])
          (.bind 7 (.prim (.arr .ofList) [.var 6]) (.ret (.var 7))))))

private def fuseThreeProg : Fir.Program := mkArrFuseProg fuseThreeBody

#guard match (ArrLitFuse.run fuseThreeProg).fun? 0 with
  | some fd =>
    countArrOpCode .ofList fd.body == 0 &&
    countArrOpCode .replicate fd.body == 1 &&
    countArrOpCode .set fd.body == 2 &&
    countCtorKeyCode consKey fd.body == 0 &&
    countCtorKeyCode nilKey fd.body == 0
  | none => false

#guard match Fir.run fuseThreeProg 10 0 [.lit (.nat 10), .lit (.nat 20), .lit (.nat 30)],
             Fir.run (ArrLitFuse.run fuseThreeProg) 10 0 [.lit (.nat 10), .lit (.nat 20), .lit (.nat 30)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

-- (d) Multi-use list (`xs` also returned or consumed after `arrOfList`) is NOT fused:
private def fuseMultiUseBody : Fir.Code :=
  .bind 3 (.ctor nilInfo [])
    (.bind 4 (.ctor consInfo [.var 0, .var 3])
      (.bind 5 (.prim (.arr .ofList) [.var 4])
        (.bind 6 (.ctor consInfo [.var 5, .var 4]) (.ret (.var 6)))))

#guard match (ArrLitFuse.run (mkArrFuseProg fuseMultiUseBody)).fun? 0 with
  | some fd =>
    countArrOpCode .ofList fd.body == 1 &&
    countArrOpCode .replicate fd.body == 0 &&
    countCtorKeyCode consKey fd.body == 2
  | none => false

-- (e) Shadowed element variable invalidates tracked list (preserves exact semantics!):
private def fuseShadowedBody : Fir.Code :=
  .bind 3 (.ctor nilInfo [])
    (.bind 4 (.ctor consInfo [.var 0, .var 3])
      (.bind 0 (.prim .natAdd [.var 0, .lit (.nat 99)])
        (.bind 5 (.prim (.arr .ofList) [.var 4]) (.ret (.var 5)))))

private def fuseShadowedProg : Fir.Program := mkArrFuseProg fuseShadowedBody

#guard match (ArrLitFuse.run fuseShadowedProg).fun? 0 with
  | some fd => countArrOpCode .ofList fd.body == 1
  | none => false

#guard match Fir.run fuseShadowedProg 10 0 [.lit (.nat 7), .lit (.nat 8), .lit (.nat 9)],
             Fir.run (ArrLitFuse.run fuseShadowedProg) 10 0 [.lit (.nat 7), .lit (.nat 8), .lit (.nat 9)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

-- (f) Interleaved non-cons computation between `cons` cells still fuses cleanly and matches `Fir.run`:
private def fuseInterleavedBody : Fir.Code :=
  .bind 3 (.ctor nilInfo [])
    (.bind 4 (.prim .natAdd [.var 1, .lit (.nat 5)])
      (.bind 5 (.ctor consInfo [.var 4, .var 3])
        (.bind 6 (.prim .natAdd [.var 0, .lit (.nat 1)])
          (.bind 7 (.ctor consInfo [.var 6, .var 5])
            (.bind 8 (.prim (.arr .ofList) [.var 7]) (.ret (.var 8)))))))

private def fuseInterleavedProg : Fir.Program := mkArrFuseProg fuseInterleavedBody

#guard match (ArrLitFuse.run fuseInterleavedProg).fun? 0 with
  | some fd =>
    countArrOpCode .ofList fd.body == 0 &&
    countArrOpCode .replicate fd.body == 1 &&
    countArrOpCode .set fd.body == 1 &&
    countCtorKeyCode consKey fd.body == 0 &&
    countCtorKeyCode nilKey fd.body == 0
  | none => false

#guard match Fir.run fuseInterleavedProg 10 0 [.lit (.nat 10), .lit (.nat 20), .lit (.nat 30)],
             Fir.run (ArrLitFuse.run fuseInterleavedProg) 10 0 [.lit (.nat 10), .lit (.nat 20), .lit (.nat 30)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

/-! ## Cross-Function Constant `arrEmpty` Parameter Unsharing (`UnboxProd.splitEmptyProg`) -/

-- (a) Positive control: non-exported helper receiving `arrEmpty 0` at every call site (including
-- transitive forwarding to a second helper) materializes fresh `arrEmpty 0` at each use site
-- and preserves exact `Fir.run` semantics.
private def emptyParamPosProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 970 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
        (.bind 2 (.call 1 [.var 0, .var 1]) (.ret (.var 2)))
  }
  let f1 : Fir.Fun := {
    key := .const 971 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.prim (.arr .push) [.var 1, .var 0])
        (.bind 3 (.call 2 [.var 1, .var 2]) (.ret (.var 3)))
  }
  let f2 : Fir.Fun := {
    key := .const 972 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.prim (.arr .push) [.var 0, .lit (.nat 7)])
        (.bind 3 (.prim (.arr .size) [.var 2])
          (.bind 4 (.prim (.arr .size) [.var 1])
            (.bind 5 (.prim .natAdd [.var 3, .var 4]) (.ret (.var 5)))))
  }
  { funs := Src.NatMap.ofDense [f0, f1, f2], size := 3, exports := [0],
    ctors := listCtors, known := arrFuseKnown }

#guard match (UnboxProd.splitEmptyProg emptyParamPosProg).fun? 1,
             (UnboxProd.splitEmptyProg emptyParamPosProg).fun? 2 with
  | some fd1, some fd2 =>
    countArrOpCode .empty fd1.body == 2 &&
    countArrOpCode .empty fd2.body == 1
  | _, _ => false

#guard match Fir.run emptyParamPosProg 20 0 [.lit (.nat 42)],
             Fir.run (UnboxProd.splitEmptyProg emptyParamPosProg) 20 0 [.lit (.nat 42)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 2)
  | _, _ => false

-- (b) Negative control: mixed-capacity callers (`arrEmpty 0` vs `arrEmpty 16`) must NOT split.
private def emptyParamMixedCapProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 973 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
        (.bind 2 (.prim (.arr .empty) [.lit (.nat 16)])
          (.bind 3 (.call 1 [.var 1])
            (.bind 4 (.call 1 [.var 2])
              (.bind 5 (.prim .natAdd [.var 3, .var 4]) (.ret (.var 5))))))
  }
  let f1 : Fir.Fun := {
    key := .const 974 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.prim (.arr .push) [.var 0, .lit (.nat 1)])
        (.bind 2 (.prim (.arr .push) [.var 0, .lit (.nat 2)])
          (.bind 3 (.prim (.arr .size) [.var 1])
            (.bind 4 (.prim (.arr .size) [.var 2])
              (.bind 5 (.prim .natAdd [.var 3, .var 4]) (.ret (.var 5))))))
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := listCtors, known := arrFuseKnown }

#guard match (UnboxProd.splitEmptyProg emptyParamMixedCapProg).fun? 1 with
  | some fd1 => countArrOpCode .empty fd1.body == 0
  | none => false

#guard match Fir.run emptyParamMixedCapProg 20 0 [.lit (.nat 0)],
             Fir.run (UnboxProd.splitEmptyProg emptyParamMixedCapProg) 20 0 [.lit (.nat 0)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 4)
  | _, _ => false

-- (c) Negative control: shadowed parameter before recursive self-call must NOT split.
private def emptyParamShadowedProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 975 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.prim (.arr .empty) [.lit (.nat 0)])
        (.bind 2 (.call 1 [.var 0, .var 1]) (.ret (.var 2)))
  }
  let f1 : Fir.Fun := {
    key := .const 976 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .case 0
        [ .mk natZeroKey (.bind 3 (.prim (.arr .size) [.var 1]) (.ret (.var 3)))
        , .mk natSuccKey
            (.bind 4 (.proj 0 natSuccKey 0)
              (.bind 1 (.prim (.arr .push) [.var 1, .var 0])
                (.tcall 1 [.var 4, .var 1]))) ]
        none
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := listCtors, known := arrFuseKnown }

#guard match (UnboxProd.splitEmptyProg emptyParamShadowedProg).fun? 1 with
  | some fd1 => countArrOpCode .empty fd1.body == 0
  | none => false

#guard match Fir.run emptyParamShadowedProg 20 0 [.lit (.nat 3)],
             Fir.run (UnboxProd.splitEmptyProg emptyParamShadowedProg) 20 0 [.lit (.nat 3)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 3)
  | _, _ => false

/-! ## Exact-Clock Constructor Reconstruction Elision (`SpecInline.elideCtorProg`) -/

private def pairKeyE : Key.CtorKey := .src 980
private def pairInfoE : Fir.CtorInfo :=
  { key := pairKeyE, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }
private def elideCtors : List Lam.CtorInfo :=
  { key := pairKeyE, tag := 0, arity := 2 } :: listCtors

-- (a) Positive control: destructuring a 2-field constructor and reconstructing it with the same
-- projected fields elides the reconstruction (0 `pairKeyE` ctors in the helper).
private def elidePosProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 981 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor pairInfoE [.var 0, .var 1])
        (.bind 3 (.call 1 [.var 2])
          (.bind 4 (.proj 3 pairKeyE 0)
            (.bind 5 (.proj 3 pairKeyE 1)
              (.bind 6 (.prim .natAdd [.var 4, .var 5]) (.ret (.var 6))))))
  }
  let f1 : Fir.Fun := {
    key := .const 982 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.proj 0 pairKeyE 0)
        (.bind 2 (.proj 0 pairKeyE 1)
          (.bind 3 (.ctor pairInfoE [.var 1, .var 2]) (.ret (.var 3))))
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.elideCtorProg elidePosProg).fun? 1 with
  | some fd1 => countCtorKeyCode pairKeyE fd1.body == 0
  | none => false

#guard match Fir.run elidePosProg 20 0 [.lit (.nat 11), .lit (.nat 31)],
             Fir.run (SpecInline.run elidePosProg) 20 0 [.lit (.nat 11), .lit (.nat 31)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 42)
  | _, _ => false

-- (b) Negative control: shadowed field variable before reconstruction must NOT elide.
private def elideShadowFieldProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 983 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor pairInfoE [.var 0, .var 1])
        (.bind 3 (.call 1 [.var 2])
          (.bind 4 (.proj 3 pairKeyE 0)
            (.bind 5 (.proj 3 pairKeyE 1)
              (.bind 6 (.prim .natAdd [.var 4, .var 5]) (.ret (.var 6))))))
  }
  let f1 : Fir.Fun := {
    key := .const 984 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.proj 0 pairKeyE 0)
        (.bind 2 (.proj 0 pairKeyE 1)
          (.bind 1 (.prim .natAdd [.var 1, .lit (.nat 5)])
            (.bind 3 (.ctor pairInfoE [.var 1, .var 2]) (.ret (.var 3)))))
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.elideCtorProg elideShadowFieldProg).fun? 1 with
  | some fd1 => countCtorKeyCode pairKeyE fd1.body == 1
  | none => false

#guard match Fir.run elideShadowFieldProg 20 0 [.lit (.nat 10), .lit (.nat 20)],
             Fir.run (SpecInline.run elideShadowFieldProg) 20 0 [.lit (.nat 10), .lit (.nat 20)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 35)
  | _, _ => false

-- (c) Negative control: parent variable shadowed AFTER reconstruction keeps sound value via `x := y`.
private def elideShadowAfterProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 985 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor pairInfoE [.var 0, .var 1])
        (.bind 3 (.call 1 [.var 2])
          (.bind 4 (.proj 3 pairKeyE 0)
            (.bind 5 (.proj 3 pairKeyE 1)
              (.bind 6 (.prim .natAdd [.var 4, .var 5]) (.ret (.var 6))))))
  }
  let f1 : Fir.Fun := {
    key := .const 986 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.proj 0 pairKeyE 0)
        (.bind 2 (.proj 0 pairKeyE 1)
          (.bind 3 (.ctor pairInfoE [.var 1, .var 2])
            (.bind 0 (.ctor pairInfoE [.lit (.nat 99), .lit (.nat 99)])
              (.ret (.var 3)))))
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.elideCtorProg elideShadowAfterProg).fun? 1 with
  | some fd1 => countCtorKeyCode pairKeyE fd1.body == 1
  | none => false

#guard match Fir.run elideShadowAfterProg 20 0 [.lit (.nat 3), .lit (.nat 4)],
             Fir.run (SpecInline.run elideShadowAfterProg) 20 0 [.lit (.nat 3), .lit (.nat 4)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 7)
  | _, _ => false

-- (d) Recursive `jp` control: reconstruction inside a recursive `jp` preserves exact semantics
-- while safely clearing projected entries shadowed by `jp` parameters.
private def elideRecJpProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 987 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.ctor pairInfoE [.var 0, .lit (.nat 0)])
        (.jp 0 [2, 3] true
          (.bind 4 (.proj 3 pairKeyE 0)
            (.bind 5 (.proj 3 pairKeyE 1)
              (.case 2
                [ .mk natZeroKey (.bind 7 (.ctor pairInfoE [.var 4, .var 5]) (.ret (.var 7)))
                , .mk natSuccKey
                    (.bind 8 (.proj 2 natSuccKey 0)
                      (.bind 9 (.prim .natAdd [.var 5, .lit (.nat 1)])
                        (.bind 10 (.ctor pairInfoE [.var 4, .var 9])
                          (.jmp 0 [.var 8, .var 10])))) ]
                none)))
          (.jmp 0 [.var 0, .var 1]))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.elideCtorProg elideRecJpProg).fun? 0 with
  | some fd0 => countCtorKeyCode pairKeyE fd0.body == 2
  | none => false

#guard match Fir.run elideRecJpProg 30 0 [.lit (.nat 4)],
             Fir.run (SpecInline.run elideRecJpProg) 30 0 [.lit (.nat 4)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

/-! ## Self-Tail-Rec Inlining + Non-Recursive `jp` Ctor Unpacking (`SmallInline` + `SpecInline`) -/

mutual
private def countCallsTo (target : Fir.FunId) : Fir.Code → Nat
  | .bind _ (.call g _) k => (if g == target then 1 else 0) + countCallsTo target k
  | .bind _ _ k => countCallsTo target k
  | .jp _ _ _ b k => countCallsTo target b + countCallsTo target k
  | .case _ alts d => countCallsToAlts target alts + countCallsToOpt target d
  | .tcall g _ => if g == target then 1 else 0
  | .jmp .. | .ret _ | .trap => 0

private def countCallsToAlts (target : Fir.FunId) : List Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countCallsTo target b + countCallsToAlts target rest

private def countCallsToOpt (target : Fir.FunId) : Option Fir.Code → Nat
  | none => 0
  | some c => countCallsTo target c
end

-- (a) Positive control: self-tail-recursive helper returning 2-level nested `pairInfoE` is inlined
-- into a recursive `jp` by `SmallInline.run` and completely unpacked by `SpecInline.run` (0 calls to
-- helper and 0 `pairKeyE` constructors remain in caller `f0`).
private def selfRecNestedPairProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 990 [], params := [(0, .tobj)], vars := 20
    body :=
      .bind 1 (.call 1 [.var 0, .lit (.nat 0), .lit (.nat 1)])
        (.case 1
          [ .mk pairKeyE
              (.bind 2 (.proj 1 pairKeyE 0)
                (.bind 3 (.proj 1 pairKeyE 1)
                  (.case 3
                    [ .mk pairKeyE
                        (.bind 4 (.proj 3 pairKeyE 0)
                          (.bind 5 (.proj 3 pairKeyE 1)
                            (.bind 6 (.prim .natAdd [.var 2, .var 4])
                              (.bind 7 (.prim .natAdd [.var 6, .var 5]) (.ret (.var 7)))))) ]
                    none))) ]
          none)
  }
  let f1 : Fir.Fun := {
    key := .const 991 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)], vars := 20
    body :=
      .case 0
        [ .mk natZeroKey
            (.bind 3 (.ctor pairInfoE [.var 1, .var 2])
              (.bind 4 (.ctor pairInfoE [.var 0, .var 3]) (.ret (.var 4))))
        , .mk natSuccKey
            (.bind 5 (.proj 0 natSuccKey 0)
              (.bind 6 (.prim .natAdd [.var 1, .var 0])
                (.bind 7 (.prim .natAdd [.var 2, .lit (.nat 2)])
                  (.tcall 1 [.var 5, .var 6, .var 7])))) ]
        none
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.run (SmallInline.run selfRecNestedPairProg)).fun? 0 with
  | some fd0 => countCallsTo 1 fd0.body == 0 && countCtorKeyCode pairKeyE fd0.body == 0
  | none => false

#guard match Fir.run selfRecNestedPairProg 30 0 [.lit (.nat 4)],
             Fir.run (SpecInline.run (SmallInline.run selfRecNestedPairProg)) 30 0 [.lit (.nat 4)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 19)
  | _, _ => false

-- (b) Negative control: multi-use self-recursive helper returning a scalar `Nat` (not a
-- constructor) must NOT be inlined into recursive `jp`s (avoids duplicating loop bodies).
private def selfRecScalarProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 992 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.call 1 [.var 0, .lit (.nat 0)])
        (.bind 2 (.call 1 [.var 0, .var 1])
          (.ret (.var 2)))
  }
  let f1 : Fir.Fun := {
    key := .const 993 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .case 0
        [ .mk natZeroKey (.ret (.var 1))
        , .mk natSuccKey
            (.bind 2 (.proj 0 natSuccKey 0)
              (.bind 3 (.prim .natAdd [.var 1, .var 0])
                (.tcall 1 [.var 2, .var 3]))) ]
        none
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SmallInline.run selfRecScalarProg).fun? 0 with
  | some fd0 => countCallsTo 1 fd0.body == 2
  | none => false

#guard match Fir.run selfRecScalarProg 40 0 [.lit (.nat 4)],
             Fir.run (SmallInline.run selfRecScalarProg) 40 0 [.lit (.nat 4)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 20)
  | _, _ => false

-- (c) Negative control: non-recursive `jp` receiving mixed constructors (`pairInfoE` vs `consInfo`)
-- must NOT unpack.
private def jpMixedCtorProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 994 [], params := [(0, .tobj), (1, .tobj)], vars := 15
    body :=
      .jp 0 [2] false
        (.case 2
          [ .mk pairKeyE (.bind 3 (.proj 2 pairKeyE 0) (.ret (.var 3)))
          , .mk consKey (.bind 4 (.proj 2 consKey 0) (.ret (.var 4))) ]
          none)
        (.case 0
          [ .mk natZeroKey (.bind 5 (.ctor pairInfoE [.var 1, .lit (.nat 1)]) (.jmp 0 [.var 5]))
          , .mk natSuccKey (.bind 6 (.ctor consInfo [.var 1, .lit (.nat 2)]) (.jmp 0 [.var 6])) ]
          none)
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.unpackJpProg jpMixedCtorProg).fun? 0 with
  | some fd0 => countCtorKeyCode pairKeyE fd0.body == 1 && countCtorKeyCode consKey fd0.body == 1
  | none => false

#guard match Fir.run jpMixedCtorProg 20 0 [.lit (.nat 0), .lit (.nat 7)],
             Fir.run (SpecInline.run jpMixedCtorProg) 20 0 [.lit (.nat 0), .lit (.nat 7)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 7)
  | _, _ => false

-- (d) Negative control: shadowed inner `jp` with same ID must NOT unpack outer `jp`.
private def jpShadowedProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 995 [], params := [(0, .tobj)], vars := 15
    body :=
      .jp 0 [1] false
        (.bind 2 (.proj 1 pairKeyE 0) (.ret (.var 2)))
        (.jp 0 [3] false
          (.ret (.var 3))
          (.jmp 0 [.var 0]))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match Fir.run jpShadowedProg 20 0 [.lit (.nat 9)],
             Fir.run (SpecInline.run jpShadowedProg) 20 0 [.lit (.nat 9)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 9)
  | _, _ => false

/-! ## Dead-Arm Projection Sinking (`Sink.run`) -/

private def topBindCount : Fir.Code → Nat
  | .bind _ _ k => 1 + topBindCount k
  | _ => 0

-- (a) Positive control: field projection used only in one `case` arm sinks into that arm.
private def sinkProjPosProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 996 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor pairInfoE [.var 0, .var 1])
        (.bind 3 (.proj 2 pairKeyE 0)
          (.bind 4 (.proj 2 pairKeyE 1)
            (.case 3
              [ .mk natZeroKey (.bind 5 (.prim .natAdd [.var 4, .lit (.nat 10)]) (.ret (.var 5)))
              , .mk natSuccKey (.ret (.lit (.nat 0))) ]
              none)))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (Sink.run sinkProjPosProg).fun? 0 with
  | some fd0 => topBindCount fd0.body == 2
  | none => false

#guard match Fir.run sinkProjPosProg 20 0 [.lit (.nat 0), .lit (.nat 5)],
             Fir.run (Sink.run sinkProjPosProg) 20 0 [.lit (.nat 0), .lit (.nat 5)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 15)
  | _, _ => false

-- (b) Negative control: projection used in BOTH arms must NOT sink.
private def sinkProjBothArmsProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 997 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor pairInfoE [.var 0, .var 1])
        (.bind 3 (.proj 2 pairKeyE 0)
          (.bind 4 (.proj 2 pairKeyE 1)
            (.case 3
              [ .mk natZeroKey (.bind 5 (.prim .natAdd [.var 4, .lit (.nat 1)]) (.ret (.var 5)))
              , .mk natSuccKey (.bind 6 (.prim .natAdd [.var 4, .lit (.nat 2)]) (.ret (.var 6))) ]
              none)))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (Sink.run sinkProjBothArmsProg).fun? 0 with
  | some fd0 => topBindCount fd0.body == 3
  | none => false

#guard match Fir.run sinkProjBothArmsProg 20 0 [.lit (.nat 1), .lit (.nat 5)],
             Fir.run (Sink.run sinkProjBothArmsProg) 20 0 [.lit (.nat 1), .lit (.nat 5)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 7)
  | _, _ => false

-- (c) Negative control: projection read by an intervening binding before `case` must NOT sink past it.
private def sinkProjDepProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 998 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor pairInfoE [.var 0, .var 1])
        (.bind 3 (.proj 2 pairKeyE 0)
          (.bind 4 (.proj 2 pairKeyE 1)
            (.bind 5 (.prim .natAdd [.var 4, .lit (.nat 3)])
              (.case 3
                [ .mk natZeroKey (.ret (.var 5))
                , .mk natSuccKey (.ret (.lit (.nat 0))) ]
                none))))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (Sink.run sinkProjDepProg).fun? 0 with
  | some fd0 => topBindCount fd0.body == 4
  | none => false

#guard match Fir.run sinkProjDepProg 20 0 [.lit (.nat 0), .lit (.nat 5)],
             Fir.run (Sink.run sinkProjDepProg) 20 0 [.lit (.nat 0), .lit (.nat 5)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 8)
  | _, _ => false

/-! ## FBIP-Reuse Preservation in Constructor Reconstruction Elision (`SpecInline.elideCtorProg`) -/

-- Negative control: when `v0` is scrutinized by `case v0 | pair => ...`, dead after its field
-- projections, and enters an inner `case` whose sibling arm allocates a same-arity constructor,
-- `elideCtorProg` must NOT elide the reconstruction `pair [v1, v2] → v0` (which would make `v0`
-- live across the branch and block FBIP `reset v0` for all sibling arms).
private def elideCtorFbipReuseProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 999 [], params := [(0, .tobj)], vars := 10
    body :=
      .case 0
        [ .mk pairKeyE
            (.bind 1 (.proj 0 pairKeyE 0)
              (.bind 2 (.proj 0 pairKeyE 1)
                (.case 1
                  [ .mk natZeroKey (.bind 3 (.ctor pairInfoE [.var 1, .var 2]) (.ret (.var 3)))
                  , .mk natSuccKey (.bind 4 (.ctor pairInfoE [.var 2, .var 1]) (.ret (.var 4))) ]
                  none))) ]
        none
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.elideCtorProg elideCtorFbipReuseProg).fun? 0 with
  | some fd0 => countCtorKeyCode pairKeyE fd0.body == 2
  | none => false

#guard match Fir.run elideCtorFbipReuseProg 20 0 [.ctor pairInfoE [.lit (.nat 0), .lit (.nat 7)]],
             Fir.run (SpecInline.elideCtorProg elideCtorFbipReuseProg) 20 0
               [.ctor pairInfoE [.lit (.nat 0), .lit (.nat 7)]] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

/-! ## External Call-Site Counting for Multi-Arm Self-Tail-Rec Helpers (`SmallInline`) -/

-- Positive control: a self-tail-recursive helper with 2 external call sites AND 2 self-`tcall`
-- arms returning a 3-level nested `pairInfoE` has `extCounts = 2 <= 2` (self-`tcall`s excluded),
-- so `SmallInline.run` inlines both external sites and `SpecInline.run` unpacks all 3 pair levels.
private def unpack3PairBody (resV base : Fir.Var) (k : Fir.Var → Fir.Code) : Fir.Code :=
  .case resV
    [ .mk pairKeyE
        (.bind base (.proj resV pairKeyE 0)
          (.bind (base + 1) (.proj resV pairKeyE 1)
            (.case (base + 1)
              [ .mk pairKeyE
                  (.bind (base + 2) (.proj (base + 1) pairKeyE 0)
                    (.bind (base + 3) (.proj (base + 1) pairKeyE 1)
                      (.case (base + 3)
                        [ .mk pairKeyE
                            (.bind (base + 4) (.proj (base + 3) pairKeyE 0)
                              (.bind (base + 5) (.proj (base + 3) pairKeyE 1)
                                (.bind (base + 6) (.prim .natAdd [.var base, .var (base + 2)])
                                  (.bind (base + 7) (.prim .natAdd [.var (base + 4), .var (base + 5)])
                                    (.bind (base + 8) (.prim .natAdd [.var (base + 6), .var (base + 7)])
                                      (k (base + 8))))))) ]
                        none))) ]
              none))) ]
    none

private def selfRecTwoExtMultiArmProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1001 [], params := [(0, .tobj), (1, .tobj)], vars := 40
    body :=
      .bind 2 (.call 1 [.var 0, .lit (.nat 1), .lit (.nat 2), .lit (.nat 3)])
        (unpack3PairBody 2 10 fun s1 =>
          .bind 3 (.call 1 [.var 1, .lit (.nat 4), .lit (.nat 5), .lit (.nat 6)])
            (unpack3PairBody 3 20 fun s2 =>
              .bind 30 (.prim .natAdd [.var s1, .var s2]) (.ret (.var 30))))
  }
  let f1 : Fir.Fun := {
    key := .const 1002 [], params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj)], vars := 30
    body :=
      .case 0
        [ .mk natZeroKey
            (.bind 4 (.ctor pairInfoE [.var 2, .var 3])
              (.bind 5 (.ctor pairInfoE [.var 1, .var 4])
                (.bind 6 (.ctor pairInfoE [.var 0, .var 5]) (.ret (.var 6)))))
        , .mk natSuccKey
            (.bind 7 (.proj 0 natSuccKey 0)
              (.case 7
                [ .mk natZeroKey
                    (.bind 8 (.prim .natAdd [.var 1, .lit (.nat 1)])
                      (.bind 9 (.prim .natAdd [.var 2, .lit (.nat 2)])
                        (.tcall 1 [.var 7, .var 8, .var 9, .var 3])))
                , .mk natSuccKey
                    (.bind 10 (.prim .natAdd [.var 1, .lit (.nat 2)])
                      (.bind 11 (.prim .natAdd [.var 3, .lit (.nat 4)])
                        (.tcall 1 [.var 7, .var 10, .var 2, .var 11]))) ]
                none)) ]
        none
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := elideCtors, known := arrFuseKnown }

#guard match (SpecInline.run (SmallInline.run selfRecTwoExtMultiArmProg)).fun? 0 with
  | some fd0 => countCallsTo 1 fd0.body == 0 && countCtorKeyCode pairKeyE fd0.body == 0
  | none => false

#guard match Fir.run selfRecTwoExtMultiArmProg 40 0 [.lit (.nat 3), .lit (.nat 2)],
             Fir.run (SpecInline.run (SmallInline.run selfRecTwoExtMultiArmProg)) 40 0
               [.lit (.nat 3), .lit (.nat 2)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

/-! ## Guard-Hoisted Constant-Bound Counted-Loop Specialization (`LoopUnroll`) -/

private def boolFalseKey : Key.CtorKey := .src 915
private def boolTrueKey : Key.CtorKey := .src 916

private def loopUnrollCtors : List Lam.CtorInfo :=
  elideCtors ++
    [ { key := boolFalseKey, tag := 0, arity := 0 },
      { key := boolTrueKey, tag := 1, arity := 0 } ]

private def loopUnrollKnown : Lam.Known :=
  { arrFuseKnown with boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

private def hasCasePrefix : Fir.Code → Bool
  | .bind _ _ k => hasCasePrefix k
  | .case .. => true
  | _ => false

private def extractFastPath (kT : Key.CtorKey) : Nat → Fir.Code → Option Fir.Code
  | 0, c => some c
  | n + 1, .jp _ [] false _ k => extractFastPath kT n k
  | n + 1, .bind x r k =>
    if hasCasePrefix k then extractFastPath kT n k else some (.bind x r k)
  | n + 1, .case _ alts d =>
    match LoopUnroll.findAlt kT alts d with
    | some b => extractFastPath kT n b
    | none => none
  | _, c => some c

private def startsWithZeroGuard : Fir.Code → Bool
  | .jp _ [] false _ (.bind _ (.prim .natBeq [_, .lit (.nat 0)]) (.case _ _ none)) => true
  | _ => false

-- (a) Positive control: 4-iteration constant-bound `arrGet` loop unrolls into a straight-line
-- fast path (0 `tcall`s, 4 `arrGet`s) guarded by `i == 0` and `4 <= arrSize a`, with exact
-- `Fir.run` parity on in-bounds fast path, OOB slow-path fallback, and non-zero start fallback.
private def mkConstLoopFun (tripCount : Nat) (keyId : Nat) : Fir.Fun := {
  key := .const keyId [], params := [(0, .tobj), (1, .tobj), (2, .tobj)], vars := 20
  body :=
    .bind 3 (.prim .natBlt [.var 0, .lit (.nat tripCount)])
      (.case 3
        [ .mk boolFalseKey (.ret (.var 2))
        , .mk boolTrueKey
            (.bind 4 (.prim (.arr .size) [.var 1])
              (.bind 5 (.prim .natBlt [.var 0, .var 4])
                (.case 5
                  [ .mk boolTrueKey
                      (.bind 6 (.prim (.arr .get) [.var 1, .var 0])
                        (.bind 7 (.prim .natAdd [.var 2, .var 6])
                          (.bind 8 (.prim .natAdd [.var 0, .lit (.nat 1)])
                            (.tcall 1 [.var 8, .var 1, .var 7]))))
                  , .mk boolFalseKey (.ret (.var 2)) ]
                  none))) ]
        none)
}

private def loopConstBoundProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1003 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.prim (.arr .replicate) [.var 1, .lit (.nat 3)])
        (.bind 3 (.call 1 [.var 0, .var 2, .lit (.nat 0)]) (.ret (.var 3)))
  }
  { funs := Src.NatMap.ofDense [f0, mkConstLoopFun 4 1004], size := 2, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match (LoopUnroll.run loopConstBoundProg).fun? 1 with
  | some fd1 =>
    startsWithZeroGuard fd1.body &&
    match extractFastPath boolTrueKey 30 fd1.body with
    | some fast => countCallsTo 1 fast == 0 && countArrOpCode .get fast == 4
    | none => false
  | none => false

-- In-bounds (`i = 0`, `len = 6`): executes unrolled fast path.
#guard match Fir.run loopConstBoundProg 30 0 [.lit (.nat 0), .lit (.nat 6)],
             Fir.run (LoopUnroll.run loopConstBoundProg) 30 0 [.lit (.nat 0), .lit (.nat 6)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 12)
  | _, _ => false

-- OOB array (`i = 0`, `len = 2`): hoisted length guard falls back cleanly to slow path.
#guard match Fir.run loopConstBoundProg 30 0 [.lit (.nat 0), .lit (.nat 2)],
             Fir.run (LoopUnroll.run loopConstBoundProg) 30 0 [.lit (.nat 0), .lit (.nat 2)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 6)
  | _, _ => false

-- Non-zero start (`i = 2`, `len = 6`): entry `i == 0` guard falls back cleanly to slow path.
#guard match Fir.run loopConstBoundProg 30 0 [.lit (.nat 2), .lit (.nat 6)],
             Fir.run (LoopUnroll.run loopConstBoundProg) 30 0 [.lit (.nat 2), .lit (.nat 6)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 6)
  | _, _ => false

-- (b) Positive control: variable-offset (`offBound`) + `UInt8.toNat` 256-entry table-lookup
-- 4-iteration loop unrolls straight-line (0 `tcall`s, 8 `arrGet`s) with exact parity on
-- in-bounds fast path, OOB offset fallback, and short-table fallback.
private def loopOffTableProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1005 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)], vars := 12
    body :=
      .bind 3 (.prim (.arr .replicate) [.var 0, .lit (.nat 5)])
        (.bind 4 (.prim (.arr .replicate) [.var 2, .lit (.nat 7)])
          (.bind 5 (.call 1 [.lit (.nat 0), .var 3, .var 1, .var 4, .lit (.nat 0)]) (.ret (.var 5))))
  }
  let f1 : Fir.Fun := {
    key := .const 1006 [],
    params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj), (4, .tobj)], vars := 25
    body :=
      .bind 5 (.prim .natBlt [.var 0, .lit (.nat 4)])
        (.case 5
          [ .mk boolFalseKey (.ret (.var 4))
          , .mk boolTrueKey
              (.bind 6 (.prim .natAdd [.var 2, .var 0])
                (.bind 7 (.prim (.arr .size) [.var 1])
                  (.bind 8 (.prim .natBlt [.var 6, .var 7])
                    (.case 8
                      [ .mk boolTrueKey
                          (.bind 9 (.prim (.arr .get) [.var 1, .var 6])
                            (.bind 10 (.prim (.word .w8 .toNat) [.var 9])
                              (.bind 11 (.prim (.arr .size) [.var 3])
                                (.bind 12 (.prim .natBlt [.var 10, .var 11])
                                  (.case 12
                                    [ .mk boolTrueKey
                                        (.bind 13 (.prim (.arr .get) [.var 3, .var 10])
                                          (.bind 14 (.prim .natAdd [.var 4, .var 13])
                                            (.bind 15 (.prim .natAdd [.var 0, .lit (.nat 1)])
                                              (.tcall 1 [.var 15, .var 1, .var 2, .var 3, .var 14]))))
                                    , .mk boolFalseKey (.ret (.var 4)) ]
                                    none)))))
                      , .mk boolFalseKey (.ret (.var 4)) ]
                      none)))) ]
          none)
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match (LoopUnroll.run loopOffTableProg).fun? 1 with
  | some fd1 =>
    startsWithZeroGuard fd1.body &&
    match extractFastPath boolTrueKey 50 fd1.body with
    | some fast => countCallsTo 1 fast == 0 && countArrOpCode .get fast == 8
    | none => false
  | none => false

-- In-bounds (`srcLen = 8`, `off = 3`, `tblLen = 256`): fast path.
#guard match Fir.run loopOffTableProg 40 0 [.lit (.nat 8), .lit (.nat 3), .lit (.nat 256)],
             Fir.run (LoopUnroll.run loopOffTableProg) 40 0
               [.lit (.nat 8), .lit (.nat 3), .lit (.nat 256)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 28)
  | _, _ => false

-- OOB offset (`srcLen = 8`, `off = 6`, `tblLen = 256`): `offBound` fallback.
#guard match Fir.run loopOffTableProg 40 0 [.lit (.nat 8), .lit (.nat 6), .lit (.nat 256)],
             Fir.run (LoopUnroll.run loopOffTableProg) 40 0
               [.lit (.nat 8), .lit (.nat 6), .lit (.nat 256)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 14)
  | _, _ => false

-- Short table (`srcLen = 8`, `off = 0`, `tblLen = 10`): `constBound 256` fallback.
#guard match Fir.run loopOffTableProg 40 0 [.lit (.nat 8), .lit (.nat 0), .lit (.nat 10)],
             Fir.run (LoopUnroll.run loopOffTableProg) 40 0
               [.lit (.nat 8), .lit (.nat 0), .lit (.nat 10)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 28)
  | _, _ => false

-- (c) Negative control: trip count `20 > LoopUnroll.maxUnroll` is left untouched.
private def loopTooBigProg : Fir.Program :=
  let f0 := mkConstLoopFun 20 1007
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match loopTooBigProg.fun? 0, (LoopUnroll.run loopTooBigProg).fun? 0 with
  | some orig, some after => !startsWithZeroGuard after.body && after.vars == orig.vars
  | _, _ => false

-- (d) Regression control: a counted loop whose body contains an inner non-recursive `jp j0`
-- (e.g. a conditional byte-unpack + `arrPush` loop) must NOT duplicate `jp j0` across guard
-- fallback branches, preserving distinct join IDs and packed `u8` array shape inference under
-- `FirOpt.run` + `Fir.ShapeInfer.run`.
mutual
private def collectJpIds : Fir.Code → List Fir.JoinId
  | .bind _ _ k => collectJpIds k
  | .jp j _ _ b k => j :: collectJpIds b ++ collectJpIds k
  | .case _ alts d => collectJpIdsAlts alts ++ collectJpIdsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => []

private def collectJpIdsAlts : List Fir.Alt → List Fir.JoinId
  | [] => []
  | .mk _ b :: rest => collectJpIds b ++ collectJpIdsAlts rest

private def collectJpIdsOpt : Option Fir.Code → List Fir.JoinId
  | none => []
  | some c => collectJpIds c
end

private def allDistinctIds : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinctIds xs

private def loopInnerJpU8Prog : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1008 [], params := [(0, .tobj), (1, .tobj)], vars := 12
    body :=
      .bind 2 (.prim (.arr .replicate) [.var 1, .lit (.nat 305)])
        (.bind 3 (.prim (.arr .empty) [.lit (.nat 0)])
          (.bind 4 (.call 1 [.var 2, .var 3, .var 0]) (.ret (.var 4))))
  }
  let f1 : Fir.Fun := {
    key := .const 1009 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)], vars := 25, joins := 1
    body :=
      .bind 3 (.prim .natBlt [.var 2, .lit (.nat 4)])
        (.case 3
          [ .mk boolFalseKey (.ret (.var 1))
          , .mk boolTrueKey
              (.bind 4 (.prim (.arr .size) [.var 0])
                (.bind 5 (.prim .natBlt [.var 2, .var 4])
                  (.jp 0 [6] false
                    (.bind 7 (.prim (.word .w32 (.convert .w8)) [.var 6])
                      (.bind 8 (.prim (.arr .push) [.var 1, .var 7])
                        (.bind 9 (.prim .natAdd [.var 2, .lit (.nat 1)])
                          (.tcall 1 [.var 0, .var 8, .var 9]))))
                    (.case 5
                      [ .mk boolTrueKey
                          (.bind 10 (.prim (.arr .get) [.var 0, .var 2])
                            (.jmp 0 [.var 10]))
                      , .mk boolFalseKey (.jmp 0 [.lit (.nat 0)]) ]
                      none)))) ]
          none)
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match (LoopUnroll.run loopInnerJpU8Prog).fun? 1 with
  | some fd1 =>
    startsWithZeroGuard fd1.body &&
    allDistinctIds (collectJpIds fd1.body) &&
    match extractFastPath boolTrueKey 40 fd1.body with
    | some fast =>
      countCallsTo 1 fast == 0 &&
      countArrOpCode .replicate fast == 1 &&
      countArrOpCode .set fast == 3 &&
      countArrOpCode .push fast == 0
    | none => false
  | none => false

#guard
  let optP := FirOpt.run loopInnerJpU8Prog
  let (cert, ok) := Fir.ShapeInfer.run optP
  let allJpsDistinct := (optP.funs.toList).all fun (_, fd) => allDistinctIds (collectJpIds fd.body)
  let retPackedU8 := match (cert.fn 0).ret with
    | .arr (.word .w8) _ => true
    | .arr (.natLt b) _ => b ≤ 256
    | _ => false
  ok && allJpsDistinct && retPackedU8

-- In-bounds fast path, OOB fallback, and non-zero start fallback all preserve exact `Fir.run` parity.
#guard match Fir.run loopInnerJpU8Prog 40 0 [.lit (.nat 0), .lit (.nat 6)],
             Fir.run (FirOpt.run loopInnerJpU8Prog) 40 0 [.lit (.nat 0), .lit (.nat 6)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

#guard match Fir.run loopInnerJpU8Prog 40 0 [.lit (.nat 0), .lit (.nat 2)],
             Fir.run (FirOpt.run loopInnerJpU8Prog) 40 0 [.lit (.nat 0), .lit (.nat 2)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

#guard match Fir.run loopInnerJpU8Prog 40 0 [.lit (.nat 2), .lit (.nat 6)],
             Fir.run (FirOpt.run loopInnerJpU8Prog) 40 0 [.lit (.nat 2), .lit (.nat 6)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

-- (e) Empty-accumulator guard fallback: calling the push loop with a non-empty accumulator array
-- falls back cleanly via `jSlow` and preserves exact `Fir.run` parity.
private def loopNonEmptyAccProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1010 [], params := [(0, .tobj)], vars := 12
    body :=
      .bind 1 (.prim (.arr .replicate) [.lit (.nat 6), .lit (.nat 9)])
        (.bind 2 (.prim (.arr .replicate) [.var 0, .lit (.nat 42)])
          (.bind 3 (.call 1 [.var 1, .var 2, .lit (.nat 0)]) (.ret (.var 3))))
  }
  let f1 := (loopInnerJpU8Prog.fun? 1).get!
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match Fir.run loopNonEmptyAccProg 40 0 [.lit (.nat 2)],
             Fir.run (LoopUnroll.run loopNonEmptyAccProg) 40 0 [.lit (.nat 2)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

#guard match Fir.run loopNonEmptyAccProg 40 0 [.lit (.nat 0)],
             Fir.run (LoopUnroll.run loopNonEmptyAccProg) 40 0 [.lit (.nat 0)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

-- (f) Guard-hoisted straight-line constant-index array specialization:
-- 4 constant-index `arrGet`/`arrSet` checks across nested non-recursive join points collapse
-- into 1 hoisted length guard + straight-line `arrGet`/`arrSet`, with `jSlow` short-array fallback.
private def straightConstIdxProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1011 [], params := [(0, .tobj)], vars := 8
    body :=
      .bind 1 (.prim (.arr .replicate) [.var 0, .lit (.nat 5)])
        (.bind 2 (.call 1 [.var 1]) (.ret (.var 2)))
  }
  let f1 : Fir.Fun := {
    key := .const 1012 [], params := [(0, .tobj)], vars := 30, joins := 4
    body :=
      .bind 1 (.prim (.arr .size) [.var 0])
        (.bind 2 (.prim .natBlt [.lit (.nat 0), .var 1])
          (.jp 0 [3, 4] false
            (.bind 5 (.prim .natBlt [.lit (.nat 1), .var 1])
              (.jp 1 [6, 7] false
                (.bind 8 (.prim .natBlt [.lit (.nat 2), .var 1])
                  (.jp 2 [9, 10] false
                    (.bind 11 (.prim .natBlt [.lit (.nat 3), .var 1])
                      (.jp 3 [12, 13] false
                        (.bind 14 (.prim (.arr .size) [.var 13])
                          (.bind 15 (.prim .natBlt [.lit (.nat 0), .var 14])
                            (.case 15
                              [ .mk boolTrueKey
                                  (.bind 16 (.prim (.arr .set) [.var 13, .lit (.nat 0), .var 12])
                                    (.bind 17 (.prim (.arr .size) [.var 16])
                                      (.bind 18 (.prim .natBlt [.lit (.nat 3), .var 17])
                                        (.case 18
                                          [ .mk boolTrueKey
                                              (.bind 19 (.prim (.arr .set) [.var 16, .lit (.nat 3), .var 3])
                                                (.ret (.var 19)))
                                          , .mk boolFalseKey (.ret (.var 16)) ]
                                          none))))
                              , .mk boolFalseKey (.ret (.var 13)) ]
                              none)))
                        (.case 11
                          [ .mk boolTrueKey
                              (.bind 20 (.prim (.arr .get) [.var 10, .lit (.nat 3)])
                                (.jmp 3 [.var 20, .var 10]))
                          , .mk boolFalseKey (.jmp 3 [.lit (.nat 0), .var 10]) ]
                          none)))
                    (.case 8
                      [ .mk boolTrueKey
                          (.bind 21 (.prim (.arr .get) [.var 7, .lit (.nat 2)])
                            (.jmp 2 [.var 21, .var 7]))
                      , .mk boolFalseKey (.jmp 2 [.lit (.nat 0), .var 7]) ]
                      none)))
                (.case 5
                  [ .mk boolTrueKey
                      (.bind 22 (.prim (.arr .get) [.var 4, .lit (.nat 1)])
                        (.jmp 1 [.var 22, .var 4]))
                  , .mk boolFalseKey (.jmp 1 [.lit (.nat 0), .var 4]) ]
                  none)))
            (.case 2
              [ .mk boolTrueKey
                  (.bind 23 (.prim (.arr .get) [.var 0, .lit (.nat 0)])
                    (.jmp 0 [.var 23, .var 0]))
              , .mk boolFalseKey (.jmp 0 [.lit (.nat 0), .var 0]) ]
              none)))
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match (LoopUnroll.run straightConstIdxProg).fun? 1 with
  | some fd1 =>
    allDistinctIds (collectJpIds fd1.body) &&
    match extractFastPath boolTrueKey 30 fd1.body with
    | some fast =>
      countArrOpCode .get fast == 4 &&
      countArrOpCode .set fast == 2 &&
      collectJpIds fast == []
    | none => false
  | none => false

-- In-bounds fast path (`len = 6`) and short-array fallback (`len = 2`) preserve exact `Fir.run` parity.
#guard match Fir.run straightConstIdxProg 30 0 [.lit (.nat 6)],
             Fir.run (LoopUnroll.run straightConstIdxProg) 30 0 [.lit (.nat 6)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

#guard match Fir.run straightConstIdxProg 30 0 [.lit (.nat 2)],
             Fir.run (LoopUnroll.run straightConstIdxProg) 30 0 [.lit (.nat 2)] with
  | .ok v1, .ok v2 => v1 == v2
  | _, _ => false

-- Negative control: straight-line function with only 2 constant-index checks (`< minStraightChecks`)
-- is left untouched.
private def straightTwoChecksProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1013 [], params := [(0, .tobj)], vars := 12
    body :=
      .bind 1 (.prim (.arr .size) [.var 0])
        (.bind 2 (.prim .natBlt [.lit (.nat 0), .var 1])
          (.case 2
            [ .mk boolTrueKey
                (.bind 3 (.prim .natBlt [.lit (.nat 1), .var 1])
                  (.case 3
                    [ .mk boolTrueKey (.bind 4 (.prim (.arr .get) [.var 0, .lit (.nat 1)]) (.ret (.var 4)))
                    , .mk boolFalseKey (.ret (.lit (.nat 0))) ]
                    none))
            , .mk boolFalseKey (.ret (.lit (.nat 0))) ]
            none))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match straightTwoChecksProg.fun? 0, (LoopUnroll.run straightTwoChecksProg).fun? 0 with
  | some orig, some after => after.vars == orig.vars && after.joins == orig.joins
  | _, _ => false

-- (g) Negative control: non-ctor self-tail-rec helpers (both variable-bound `f1` and
-- constant-bound `f2`) remain standalone calls under `SmallInline.run` so LIR loop peeling
-- and `LoopUnroll` can specialize them cleanly without introducing nested `jp rec` blocks.
private def selfRecVarBoundProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1014 [], params := [(0, .tobj), (1, .tobj)], vars := 8
    body :=
      .bind 2 (.prim (.arr .replicate) [.var 0, .lit (.nat 3)])
        (.bind 3 (.call 1 [.var 1, .var 2, .lit (.nat 0)])
          (.bind 4 (.call 2 [.lit (.nat 0), .var 3, .lit (.nat 0)])
            (.ret (.var 4))))
  }
  let f1 : Fir.Fun := {
    key := .const 1015 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)], vars := 12
    body :=
      .bind 3 (.prim .natBlt [.var 2, .var 0])
        (.case 3
          [ .mk boolFalseKey (.ret (.var 1))
          , .mk boolTrueKey
              (.bind 4 (.prim .natAdd [.var 2, .lit (.nat 1)])
                (.tcall 1 [.var 0, .var 1, .var 4])) ]
          none)
  }
  let f2 : Fir.Fun := {
    key := .const 1016 [], params := [(0, .tobj), (1, .tobj), (2, .tobj)], vars := 20
    body :=
      .bind 3 (.prim .natBlt [.var 0, .lit (.nat 4)])
        (.case 3
          [ .mk boolFalseKey (.ret (.var 2))
          , .mk boolTrueKey
              (.bind 4 (.prim (.arr .size) [.var 1])
                (.bind 5 (.prim .natBlt [.var 0, .var 4])
                  (.case 5
                    [ .mk boolTrueKey
                        (.bind 6 (.prim (.arr .get) [.var 1, .var 0])
                          (.bind 7 (.prim .natAdd [.var 2, .var 6])
                            (.bind 8 (.prim .natAdd [.var 0, .lit (.nat 1)])
                              (.tcall 2 [.var 8, .var 1, .var 7]))))
                    , .mk boolFalseKey (.ret (.var 2)) ]
                    none))) ]
          none)
  }
  { funs := Src.NatMap.ofDense [f0, f1, f2], size := 3, exports := [0],
    ctors := loopUnrollCtors, known := loopUnrollKnown }

#guard match (SmallInline.run selfRecVarBoundProg).fun? 0 with
  | some fd0 => countCallsTo 1 fd0.body == 1 && countCallsTo 2 fd0.body == 1
  | none => false

#guard match Fir.run selfRecVarBoundProg 40 0 [.lit (.nat 6), .lit (.nat 3)],
             Fir.run (SmallInline.run selfRecVarBoundProg) 40 0 [.lit (.nat 6), .lit (.nat 3)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 12)
  | _, _ => false

/-! ## Join-Point Known-Ctor Folding & Projection CSE / Pre-Call Hoisting (`ProjHoist`) -/

private def optNoneKey : Key.CtorKey := .src 1020
private def optSomeKey : Key.CtorKey := .src 1021
private def quadKey : Key.CtorKey := .src 1022

private def boolFalseInfo : Fir.CtorInfo := { key := boolFalseKey, tag := 0, nobj := 0, fieldKinds := [] }
private def boolTrueInfo : Fir.CtorInfo := { key := boolTrueKey, tag := 1, nobj := 0, fieldKinds := [] }
private def optNoneInfo : Fir.CtorInfo := { key := optNoneKey, tag := 0, nobj := 0, fieldKinds := [] }
private def optSomeInfo : Fir.CtorInfo := { key := optSomeKey, tag := 1, nobj := 1, fieldKinds := [.shared] }
private def quadInfo : Fir.CtorInfo :=
  { key := quadKey, tag := 0, nobj := 4, fieldKinds := [.shared, .shared, .shared, .shared] }

private def projHoistCtors : List Lam.CtorInfo :=
  loopUnrollCtors ++
    [ { key := optNoneKey, tag := 0, arity := 0 }
    , { key := optSomeKey, tag := 1, arity := 1 }
    , { key := quadKey, tag := 0, arity := 4 } ]

private def postCallUsesVar (x : Var) : Fir.Code → Bool
  | .bind _ (.call _ _) k => SpecInline.usesVar x k
  | .bind _ _ k => postCallUsesVar x k
  | _ => false

mutual
private def countProjOnVar (x : Var) : Fir.Code → Nat
  | .bind _ (.proj y _ _) k => (if y == x then 1 else 0) + countProjOnVar x k
  | .bind _ _ k => countProjOnVar x k
  | .jp _ _ _ b k => countProjOnVar x b + countProjOnVar x k
  | .case _ alts d => countProjOnVarAlts x alts + countProjOnVarOpt x d
  | _ => 0

private def countProjOnVarAlts (x : Var) : List Fir.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countProjOnVar x b + countProjOnVarAlts x rest

private def countProjOnVarOpt (x : Var) : Option Fir.Code → Nat
  | none => 0
  | some c => countProjOnVar x c
end

-- (h) Positive control (`jpFoldProg`): nested `Bool → Option.some` join-point chain collapses
-- completely, eliminating `Option.some` heap allocations while preserving exact `Fir.run` parity.
private def jpFoldNestedOptProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1022 [], params := [(0, .tobj), (1, .tobj)], vars := 20, joins := 3
    body :=
      .jp 2 [10] false
        (.bind 11 (.prim .natAdd [.var 10, .lit (.nat 1)]) (.ret (.var 11)))
        (.jp 1 [8] false
          (.case 8
            [ .mk optNoneKey (.jmp 2 [.lit (.nat 0)])
            , .mk optSomeKey (.bind 9 (.proj 8 optSomeKey 0) (.jmp 2 [.var 9])) ]
            none)
          (.jp 0 [4] false
            (.case 4
              [ .mk boolFalseKey (.bind 5 (.ctor optNoneInfo []) (.jmp 1 [.var 5]))
              , .mk boolTrueKey
                  (.bind 6 (.prim (.arr .get) [.var 0, .var 1])
                    (.bind 7 (.ctor optSomeInfo [.var 6]) (.jmp 1 [.var 7]))) ]
              none)
            (.bind 2 (.prim (.arr .size) [.var 0])
              (.bind 3 (.prim .natBlt [.var 1, .var 2])
                (.case 3
                  [ .mk boolFalseKey (.bind 12 (.ctor boolFalseInfo []) (.jmp 0 [.var 12]))
                  , .mk boolTrueKey (.bind 13 (.ctor boolTrueInfo []) (.jmp 0 [.var 13])) ]
                  none)))))
  }
  let fMain : Fir.Fun := {
    key := .const 1023 [], params := [(0, .tobj)], vars := 10
    body :=
      .bind 1 (.prim (.arr .replicate) [.lit (.nat 4), .lit (.nat 41)])
        (.bind 2 (.call 0 [.var 1, .var 0]) (.ret (.var 2)))
  }
  { funs := Src.NatMap.ofDense [f0, fMain], size := 2, exports := [1],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (ProjHoist.jpFoldProg jpFoldNestedOptProg).fun? 0 with
  | some fd0 => countCtorKeyCode optSomeKey fd0.body == 0 && countCtorKeyCode optNoneKey fd0.body == 0
  | none => false

#guard match Fir.run jpFoldNestedOptProg 40 1 [.lit (.nat 2)],
             Fir.run (ProjHoist.run jpFoldNestedOptProg) 40 1 [.lit (.nat 2)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 42)
  | _, _ => false

#guard match Fir.run jpFoldNestedOptProg 40 1 [.lit (.nat 9)],
             Fir.run (ProjHoist.run jpFoldNestedOptProg) 40 1 [.lit (.nat 9)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 1)
  | _, _ => false

-- (i) Negative control (`foldCaseJpProg`): capture-avoidance — outer variable `v1` used in `j0`'s
-- arm is rebound before `jmp j0`, so `foldCaseJpProg` must NOT inline `j0`'s arm across the shadow.
private def jpFoldCaptureNegProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1024 [], params := [(0, .tobj)], vars := 15, joins := 1
    body :=
      .bind 1 (.prim .natAdd [.var 0, .lit (.nat 10)])
        (.jp 0 [2] false
          (.case 2
            [ .mk boolTrueKey (.ret (.var 1))
            , .mk boolFalseKey (.ret (.lit (.nat 0))) ]
            none)
          (.bind 1 (.lit (.nat 999) |> .arg)
            (.bind 3 (.ctor boolTrueInfo []) (.jmp 0 [.var 3]))))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match Fir.run jpFoldCaptureNegProg 20 0 [.lit (.nat 5)],
             Fir.run (ProjHoist.run jpFoldCaptureNegProg) 20 0 [.lit (.nat 5)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 15)
  | _, _ => false

-- (j) Positive control (`hoistJpProg` + `foldCaseJpProg` + `unpackTopJpProg`): nested outer `jp j4`
-- (`Bool`) wrapping inner `jp j5` (`Quad`) unpacks `j5` and eliminates all `Quad` allocations.
private def jpHoistUnpackQuadProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1025 [], params := [(0, .tobj), (1, .tobj), (2, .tobj), (3, .tobj)], vars := 25, joins := 2
    body :=
      .bind 4 (.ctor quadInfo [.var 0, .var 1, .var 2, .var 3])
        (.jp 4 [5] false
          (.jp 5 [6] false
            (.bind 7 (.proj 6 quadKey 0)
              (.bind 8 (.proj 6 quadKey 3)
                (.bind 9 (.prim .natAdd [.var 7, .var 8]) (.ret (.var 9)))))
            (.case 5
              [ .mk boolFalseKey (.jmp 5 [.var 4])
              , .mk boolTrueKey
                  (.bind 10 (.prim .natAdd [.var 0, .lit (.nat 1)])
                    (.bind 11 (.ctor quadInfo [.var 10, .var 1, .var 2, .var 3])
                      (.jmp 5 [.var 11]))) ]
              none))
          (.bind 12 (.prim .natBlt [.var 0, .lit (.nat 5)])
            (.case 12
              [ .mk boolTrueKey (.bind 13 (.ctor boolTrueInfo []) (.jmp 4 [.var 13]))
              , .mk boolFalseKey (.bind 14 (.ctor boolFalseInfo []) (.jmp 4 [.var 14])) ]
              none)))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (ProjHoist.jpFoldProg jpHoistUnpackQuadProg).fun? 0 with
  | some fd0 => countCtorKeyCode quadKey fd0.body == 0
  | none => false

#guard match Fir.run jpHoistUnpackQuadProg 30 0 [.lit (.nat 2), .lit (.nat 0), .lit (.nat 0), .lit (.nat 10)],
             Fir.run (ProjHoist.run jpHoistUnpackQuadProg) 30 0 [.lit (.nat 2), .lit (.nat 0), .lit (.nat 0), .lit (.nat 10)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 13)
  | _, _ => false

#guard match Fir.run jpHoistUnpackQuadProg 30 0 [.lit (.nat 7), .lit (.nat 0), .lit (.nat 0), .lit (.nat 10)],
             Fir.run (ProjHoist.run jpHoistUnpackQuadProg) 30 0 [.lit (.nat 7), .lit (.nat 0), .lit (.nat 0), .lit (.nat 10)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 17)
  | _, _ => false

-- (k) Positive control (`projHoistProg`): dominated `.proj` CSE eliminates duplicate `s.0` after
-- `call f1`, AND pre-call hoisting lifts `s.3` above `call f1`, leaving 0 post-call uses of `s`
-- (breaking RC-pinning of `s`'s fields across the call!).
private def projHoistPosProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1026 [], params := [(0, .tobj)], vars := 12
    body :=
      .bind 1 (.proj 0 quadKey 0)
        (.bind 2 (.proj 0 quadKey 1)
          (.bind 3 (.call 1 [.var 1, .var 2])
            (.bind 4 (.proj 0 quadKey 0)
              (.bind 5 (.proj 0 quadKey 3)
                (.bind 6 (.prim .natAdd [.var 3, .var 4])
                  (.bind 7 (.prim .natAdd [.var 6, .var 5]) (.ret (.var 7))))))))
  }
  let f1 : Fir.Fun := {
    key := .const 1027 [], params := [(0, .tobj), (1, .tobj)], vars := 6
    body := .bind 2 (.prim .natAdd [.var 0, .var 1]) (.ret (.var 2))
  }
  let fMain : Fir.Fun := {
    key := .const 1028 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor quadInfo [.var 0, .var 1, .lit (.nat 7), .lit (.nat 100)])
        (.bind 3 (.call 0 [.var 2]) (.ret (.var 3)))
  }
  { funs := Src.NatMap.ofDense [f0, f1, fMain], size := 3, exports := [2],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (ProjHoist.projHoistProg projHoistPosProg).fun? 0 with
  | some fd0 => !postCallUsesVar 0 fd0.body && countProjOnVar 0 fd0.body == 3
  | none => false

#guard match Fir.run projHoistPosProg 30 2 [.lit (.nat 10), .lit (.nat 20)],
             Fir.run (ProjHoist.run projHoistPosProg) 30 2 [.lit (.nat 10), .lit (.nat 20)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 140)
  | _, _ => false

-- (l) Negative control (`projHoistProg`): a post-call `.proj 0 quadKey 3` when `v0` was NOT
-- previously projected or cased as `quadKey` must NOT be hoisted above `call f1` (preserves
-- exact trap/stuck ordering if `v0` is not `quadKey`!).
private def projHoistNegUnprovenProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1029 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.call 1 [.var 1])
        (.bind 3 (.proj 0 quadKey 3)
          (.bind 4 (.prim .natAdd [.var 2, .var 3]) (.ret (.var 4))))
  }
  let f1 : Fir.Fun := {
    key := .const 1030 [], params := [(0, .tobj)], vars := 6
    body := .trap
  }
  { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (ProjHoist.projHoistProg projHoistNegUnprovenProg).fun? 0 with
  | some fd0 => postCallUsesVar 0 fd0.body
  | none => false

-- Even when `v0` is a raw `Nat` (not `quadKey`), `f1` traps BEFORE the post-call `.proj` runs.
#guard match Fir.run projHoistNegUnprovenProg 20 0 [.lit (.nat 0), .lit (.nat 0)],
             Fir.run (ProjHoist.run projHoistNegUnprovenProg) 20 0 [.lit (.nat 0), .lit (.nat 0)] with
  | .trap, .trap => true
  | _, _ => false

/-! ## Round 3: `Sink` past `.jp`, `arrSet`/`arrGet` Swap Reordering, and `ProjHoist` Ctor-Eta -/

-- Helper: check whether the top-level body starts with `.jp` (i.e. ctor sank past `jp`).
private def startsWithJp : Fir.Code → Bool
  | .jp .. => true
  | _ => false

-- Helper: check whether `arrGet` precedes `arrSet` anywhere in `Code`.
mutual
private def hasGetBeforeSet : Fir.Code → Bool
  | .bind _ (.prim (.arr .get) _) (.bind _ (.prim (.arr .set) _) _) => true
  | .bind _ _ k => hasGetBeforeSet k
  | .jp _ _ _ b k => hasGetBeforeSet b || hasGetBeforeSet k
  | .case _ alts d => hasGetBeforeSetAlts alts || hasGetBeforeSetOpt d
  | _ => false
private def hasGetBeforeSetAlts : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasGetBeforeSet b || hasGetBeforeSetAlts rest
private def hasGetBeforeSetOpt : Option Fir.Code → Bool
  | none => false
  | some c => hasGetBeforeSet c
end

-- (m) Positive control (`Sink` past `.jp`): `v4 := quadInfo [...]` before `jp j0` (which does
-- not mention `v4`) sinks past `jp j0` into the single `boolFalseKey` arm, matching `Fir.run`.
private def sinkPastJpPosProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1031 [], params := [(0, .tobj), (1, .tobj)], vars := 12, joins := 2
    body :=
      .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)])
        (.bind 4 (.ctor quadInfo [.var 0, .var 1, .lit (.nat 2), .lit (.nat 3)])
          (.jp 0 [5] false (.ret (.var 5))
            (.case 2
              [ .mk boolTrueKey (.jmp 0 [.var 1])
              , .mk boolFalseKey (.bind 6 (.proj 4 quadKey 3) (.jmp 0 [.var 6])) ]
              none)))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (Sink.run sinkPastJpPosProg).fun? 0 with
  | some fd0 =>
    match fd0.body with
    | .bind 2 (.prim .natBeq _) k => startsWithJp k
    | _ => false
  | none => false

#guard match Fir.run sinkPastJpPosProg 20 0 [.lit (.nat 0), .lit (.nat 42)],
             Fir.run (Sink.run sinkPastJpPosProg) 20 0 [.lit (.nat 0), .lit (.nat 42)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 42)
  | _, _ => false

#guard match Fir.run sinkPastJpPosProg 20 0 [.lit (.nat 5), .lit (.nat 42)],
             Fir.run (Sink.run sinkPastJpPosProg) 20 0 [.lit (.nat 5), .lit (.nat 42)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 3)
  | _, _ => false

-- (n) Negative control (`Sink` past `.jp`): when `v4` IS free in `jp j0`'s body, it MUST NOT
-- sink past `jp j0` (preserving exact capture semantics!).
private def sinkPastJpNegProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1032 [], params := [(0, .tobj), (1, .tobj)], vars := 12, joins := 2
    body :=
      .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)])
        (.bind 4 (.ctor quadInfo [.var 0, .var 1, .lit (.nat 2), .lit (.nat 3)])
          (.jp 0 [5] false (.bind 7 (.proj 4 quadKey 2) (.bind 8 (.prim .natAdd [.var 5, .var 7]) (.ret (.var 8))))
            (.case 2
              [ .mk boolTrueKey (.jmp 0 [.var 1])
              , .mk boolFalseKey (.bind 6 (.proj 4 quadKey 3) (.jmp 0 [.var 6])) ]
              none)))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (Sink.run sinkPastJpNegProg).fun? 0 with
  | some fd0 =>
    match fd0.body with
    | .bind 2 (.prim .natBeq _) (.bind 4 (.ctor _ _) _) => true
    | _ => false
  | none => false

#guard match Fir.run sinkPastJpNegProg 20 0 [.lit (.nat 0), .lit (.nat 42)],
             Fir.run (Sink.run sinkPastJpNegProg) 20 0 [.lit (.nat 0), .lit (.nat 42)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 44)
  | _, _ => false

-- (o) Positive control (`Sink` same-index `arrSet`/`arrGet` reordering):
-- `arrSet a i val; arrGet a i` reorders to `arrGet a i; arrSet a i val` while preserving both
-- normal execution and out-of-bounds `.trap` behavior!
private def swapReorderPosProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1033 [], params := [(0, .tobj), (1, .tobj)], vars := 12
    body :=
      .bind 2 (.prim (.arr .replicate) [.lit (.nat 2), .lit (.nat 10)])
        (.bind 3 (.prim (.arr .set) [.var 2, .lit (.nat 1), .lit (.nat 20)])
          (.bind 4 (.prim (.arr .get) [.var 3, .var 1])
            (.bind 5 (.prim (.arr .set) [.var 3, .var 0, .var 4])
              (.bind 6 (.prim (.arr .get) [.var 3, .var 0])
                (.bind 7 (.prim (.arr .set) [.var 5, .var 1, .var 6])
                  (.bind 8 (.prim (.arr .get) [.var 7, .lit (.nat 0)])
                    (.bind 9 (.prim (.arr .get) [.var 7, .lit (.nat 1)])
                      (.bind 10 (.prim .natMul [.var 8, .lit (.nat 100)])
                        (.bind 11 (.prim .natAdd [.var 10, .var 9]) (.ret (.var 11)))))))))))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (Sink.run swapReorderPosProg).fun? 0 with
  | some fd0 => hasGetBeforeSet fd0.body
  | none => false

#guard match Fir.run swapReorderPosProg 20 0 [.lit (.nat 0), .lit (.nat 1)],
             Fir.run (Sink.run swapReorderPosProg) 20 0 [.lit (.nat 0), .lit (.nat 1)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 2010)
  | _, _ => false

#guard match Fir.run swapReorderPosProg 20 0 [.lit (.nat 5), .lit (.nat 1)],
             Fir.run (Sink.run swapReorderPosProg) 20 0 [.lit (.nat 5), .lit (.nat 1)] with
  | .trap, .trap => true
  | _, _ => false

-- (p) Negative control (`Sink` `arrSet`/`arrGet` reordering): different indices `i ≠ j` MUST NOT
-- reorder (preserves exact trap ordering when `i` is in-bounds and `j` is out-of-bounds or vice versa!).
private def swapReorderNegProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1034 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.prim (.arr .replicate) [.lit (.nat 2), .lit (.nat 10)])
        (.bind 3 (.prim (.arr .set) [.var 2, .var 0, .lit (.nat 99)])
          (.bind 4 (.prim (.arr .get) [.var 2, .var 1])
            (.ret (.var 4))))
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (Sink.run swapReorderNegProg).fun? 0 with
  | some fd0 => !hasGetBeforeSet fd0.body
  | none => false

-- (q) Positive control (`ProjHoist` ctor-eta + `Sink`): projecting all 4 fields of a canonical
-- `quadInfo` value and reconstructing `quadInfo [f0, f1, f2, f3]` in the common arm collapses the
-- reconstruction to an alias of the original variable, leaving 0 `quadInfo` allocations in `f0`
-- and allowing `Sink.run` to sink unused fields `f1..f3` into the single arm that uses them!
private def ctorEtaPosProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1035 [], params := [(0, .tobj)], vars := 14
    body :=
      .case 0
        [ .mk quadKey
            (.bind 1 (.proj 0 quadKey 0)
              (.bind 2 (.proj 0 quadKey 1)
                (.bind 3 (.proj 0 quadKey 2)
                  (.bind 4 (.proj 0 quadKey 3)
                    (.bind 5 (.prim .natBeq [.var 1, .lit (.nat 0)])
                      (.case 5
                        [ .mk boolTrueKey
                            (.bind 6 (.prim .natAdd [.var 2, .var 3])
                              (.bind 7 (.ctor quadInfo [.lit (.nat 1), .var 6, .var 3, .var 4])
                                (.ret (.var 7))))
                        , .mk boolFalseKey
                            (.bind 8 (.ctor quadInfo [.var 1, .var 2, .var 3, .var 4])
                              (.ret (.var 8))) ]
                        none)))))) ]
        none
  }
  let fMain : Fir.Fun := {
    key := .const 1036 [], params := [(0, .tobj), (1, .tobj)], vars := 10
    body :=
      .bind 2 (.ctor quadInfo [.var 0, .var 1, .lit (.nat 7), .lit (.nat 9)])
        (.bind 3 (.call 0 [.var 2])
          (.bind 4 (.proj 3 quadKey 1) (.ret (.var 4))))
  }
  { funs := Src.NatMap.ofDense [f0, fMain], size := 2, exports := [1],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (ProjHoist.projHoistProg ctorEtaPosProg).fun? 0 with
  | some fd0 => countCtorKeyCode quadKey fd0.body == 1
  | none => false

#guard match Fir.run ctorEtaPosProg 20 1 [.lit (.nat 0), .lit (.nat 10)],
             Fir.run (Sink.run (ProjHoist.run ctorEtaPosProg)) 20 1 [.lit (.nat 0), .lit (.nat 10)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 17)
  | _, _ => false

#guard match Fir.run ctorEtaPosProg 20 1 [.lit (.nat 5), .lit (.nat 10)],
             Fir.run (Sink.run (ProjHoist.run ctorEtaPosProg)) 20 1 [.lit (.nat 5), .lit (.nat 10)] with
  | .ok v1, .ok v2 => v1 == v2 && v1 == .lit (.nat 10)
  | _, _ => false

-- (r) Negative control (`ProjHoist` ctor-eta): reordered fields `[f1, f0, f2, f3]` MUST NOT
-- collapse to an alias of the original variable!
private def ctorEtaNegProg : Fir.Program :=
  let f0 : Fir.Fun := {
    key := .const 1037 [], params := [(0, .tobj)], vars := 12
    body :=
      .case 0
        [ .mk quadKey
            (.bind 1 (.proj 0 quadKey 0)
              (.bind 2 (.proj 0 quadKey 1)
                (.bind 3 (.proj 0 quadKey 2)
                  (.bind 4 (.proj 0 quadKey 3)
                    (.bind 5 (.ctor quadInfo [.var 2, .var 1, .var 3, .var 4])
                      (.ret (.var 5))))))) ]
        none
  }
  { funs := Src.NatMap.ofDense [f0], size := 1, exports := [0],
    ctors := projHoistCtors, known := loopUnrollKnown }

#guard match (ProjHoist.projHoistProg ctorEtaNegProg).fun? 0 with
  | some fd0 => countCtorKeyCode quadKey fd0.body == 1
  | none => false

-- (s) Regression guard (`Live.projCanReset` / `placeFbipCore`): nested-`case` multi-ctor
-- `tag = 1` (`List.cons`) projections MUST NOT trigger `projCanReset` or emit speculative
-- `.reset`/`.reuse` (prevents speculative reset + stack-spill regressions on shared ASTs).
mutual
private def countResets : Own.Plain.Code → Nat
  | .bind _ _ k => countResets k
  | .act _ k => countResets k
  | .reset _ _ _ _ _ k => 1 + countResets k
  | .reuse _ _ _ _ _ k => 1 + countResets k
  | .dropSlot _ k => countResets k
  | .ensureUnique _ _ k => countResets k
  | .jp _ _ _ _ b k => countResets b + countResets k
  | .case _ alts d => countResetsAlts alts + (match d with | some c => countResets c | none => 0)
  | .jmp _ _ | .tcall _ _ | .ret _ | .trap => 0

private def countResetsAlts : List Own.Plain.Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countResets b + countResetsAlts rest
end

private def nestedConsProg : Fir.Program :=
  let worker : Fir.Fun :=
    { key := .const 1039 []
      params := [(0, .tobj), (1, .tobj), (2, .tobj)]
      vars := 10
      body :=
        .case 1
          [ .mk nilKey (.ret (.var 0)),
            .mk consKey
              (.case 2
                [ .mk nilKey (.ret (.var 0)),
                  .mk consKey
                    (.bind 3 (.proj 1 consKey 0) <|
                     .bind 4 (.proj 1 consKey 1) <|
                     .bind 5 (.proj 2 consKey 0) <|
                     .bind 6 (.proj 2 consKey 1) <|
                     .bind 7 (.ctor consInfo [.var 3, .var 0]) <|
                     .tcall 1 [.var 7, .var 4, .var 6]) ]
                none) ]
          none }
  let entry : Fir.Fun :=
    { key := .const 1038 []
      params := [(0, .tobj), (1, .tobj)]
      vars := 6
      body :=
        .bind 2 (.ctor nilInfo []) <|
        .bind 3 (.call 1 [.var 2, .var 0, .var 1]) <|
        .ret (.var 3) }
  { funs := Src.NatMap.ofDense [entry, worker]
    size := 2, exports := [0], ctors := listCtors, known := listKnown }

#guard
  let (bodies, borrows, _, _, _, _) := Live.liveMapDeep nestedConsProg
  match bodies.get? 1 with
  | some c1 =>
    countResets c1 == 0 && borrows.getD 1 [] == [false, false, true]
  | none => false

end IxCCTests.Own.Plain.PlainTests
