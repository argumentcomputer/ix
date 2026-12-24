import IxCC.Recheck.Rc.CellsAsserts
import IxCC.Recheck.Rc.CellsProduce

/-! # `CellTables.below63` Elision & `CellsAsserts` Tests

Focused `#guard` tests for:
1. `CellTables.below63` count-marker elision (`isElidedRcCall` + `instrRaw` eliding `inc`,
   `dec`, and `freeLeaf` when `below63 f y = true` and `immVar f y = false`, non-elision when
   both are `false`, and end-to-end `boundedRegs63` on a `< 2^63` runtime local).
2. `DefAsserts.runCellsWithReading`, `DefAsserts.runOptCellsWithReading`, and `RawInput.lowerCells`
   accepting clean counted-cells functions carrying `@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]`,
   and `@[unboxed]` and failing closed when any assertion is violated (`assert.no_alloc`,
   `assert.no_rc`, `assert.unboxed`, `assert.bounded_stack`).
3. `DefAsserts.checkCellsWrittenContracts` and `CellsProduce` (`writtenHonouredE`) pass and
   fail-closed (`assert.contract.written`) checks. -/

set_option autoImplicit false

namespace IxCCTests.Recheck.Rc.CellsAssertsTests

open IxCC IxCC.Src IxCC.Recheck IxCC.Recheck.RcReplay

private def ent (n : Nat) (decl : Decl) : ConstEntry :=
  { ref := .member (Pinned.addrOfNat n) 0, addr := Pinned.addrOfNat n, decl }

private def pin (f : Pins → Option Nat) : Nat := (f Pins.fixed).getD 0
private def primPin (o : PrimOp) : Nat := (Pins.fixed.prim? o).getD 0

private def natC : CId := 0
private def zeroC : CId := 1
private def succC : CId := 2
private def boolC : CId := 3
private def falseC : CId := 4
private def trueC : CId := 5
private def addC : CId := 6

private def natT : Term := .const natC []
private def boolT : Term := .const boolC []
private def fn1 (r : Term) : Term := .pi {} natT r
private def fn2 (r : Term) : Term := .pi {} natT (.pi {} natT r)
private def ap (f a : Term) : Term := .app f a .strict .rel
private def ap2 (f a b : Term) : Term := ap (ap f a) b

private def baseConsts : List ConstEntry :=
  [ ent (pin (·.nat)) (.induct true 0 0 0 (.sort (.succ .zero)) [zeroC, succC]),
    ent (pin (·.natZero)) (.ctor true 0 natC 0 0 0 natT),
    ent (pin (·.natSucc)) (.ctor true 0 natC 1 0 1 (fn1 natT)),
    ent (pin (·.bool)) (.induct true 0 0 0 (.sort (.succ .zero)) [falseC, trueC]),
    ent (pin (·.boolFalse)) (.ctor true 0 boolC 0 0 0 boolT),
    ent (pin (·.boolTrue)) (.ctor true 0 boolC 1 0 0 boolT),
    ent (primPin .add) (.defn .defn .safe 0 (fn2 natT) (.lam {} natT (.lam {} natT (.var 1)))) ]

private def mkProg (extra : List ConstEntry) (roots : List CId) : Src.Program :=
  let p0 := { Program.ofConsts (baseConsts ++ extra) with known := { pins := Pins.fixed } }
  let p1 := { p0 with known := Pinned.known p0 }
  { p1 with roots := roots.map fun c => (p1.addr c, c) }

private def mkReading (n : Nat) (cid : CId) (da : _root_.Ixon.DefAsserts) :
    Src.KernelFront.Reading :=
  let emptySrc : Src.KernelFront.RecSource := default
  let defn : _root_.Ixon.Definition :=
    { (default : _root_.Ixon.Definition) with asserts := da }
  let cRec : _root_.Ixon.Constant :=
    { (default : _root_.Ixon.Constant) with info := .defn defn }
  let hitSrc : Src.KernelFront.RecSource := { emptySrc with constant := cRec }
  let sources := (List.range n).map fun i => if i == cid then hitSrc else emptySrc
  { keys := #[], index := {}, sources := sources.toArray }

private def expectCode {α : Type} (expected : String) (label : String) :
    Except Err α → String
  | .ok _ => s!"{label}: unexpectedly accepted"
  | .error e => if e.code == expected then "" else s!"{label}: expected {expected}, got {e.code}"

/-! ## 1. `CellTables.below63` RC count-marker elision -/

/-- Direct unit check: `isElidedRcCall` and `instrRaw` elide `inc`, `dec`, and `freeLeaf` on a
register with `below63 = true` and `immVar = false`, and keep them when both are `false`. -/
def checkBelow63Unit : Bool :=
  let R : Rt.NatCells.CellTables :=
    { base := { ctors := [], known := {}, bools := none, natPow := 0, natGcd := 0 }
      slow := { inc := some 10, dec := some 11, freeLeaf := some 12 }
      immVar := fun _ _ => false
      below63 := fun _ y => y == 3 }
  let st0 : Rt.Lower.St := { fresh := 20 }
  let elided (g : Fir.FunId) (as : List Fir.Arg) : Bool :=
    Rt.NatCells.isElidedRcCall R 0 g as &&
    match (Rt.NatCells.instrRaw 0 R (.bind 9 (.fir (.call g as)))).run st0 with
    | .ok (true, st') => st'.acc.isEmpty
    | _ => false
  let emitted (g : Fir.FunId) (as : List Fir.Arg) : Bool :=
    !Rt.NatCells.isElidedRcCall R 0 g as &&
    match (Rt.NatCells.instrRaw 0 R (.bind 9 (.fir (.call g as)))).run st0 with
    | .ok (true, st') => st'.acc.length == 1
    | _ => false
  elided 10 [.var 3, .lit (.nat 1)] &&
  elided 11 [.var 3] &&
  elided 12 [.var 3] &&
  emitted 10 [.var 4, .lit (.nat 1)] &&
  emitted 11 [.var 4] &&
  emitted 12 [.var 4]

private def landC : CId := 7
private def clampPairIndC : CId := 8
private def clampPairMkC : CId := 9
private def clampPairC : CId := 10
private def landEntryC : CId := 11

private def landLibEntries : List NatLib.Entry :=
  [{ op := .natLand, entry := landEntryC, thm := 0 }]

private def pClampPairNoLib : Src.Program :=
  let pairT : Term := .const clampPairIndC []
  let clampBody : Term :=
    .lam {} natT
      (.letE false (.value .many) .rel natT (ap2 (.const landC []) (.natLit 255) (.var 0))
        (ap2 (.const clampPairMkC []) (.var 0) (.var 0)))
  mkProg
    [ ent (primPin .land) (.defn .defn .safe 0 (fn2 natT) (.lam {} natT (.lam {} natT (.var 1)))),
      ent 2100 (.induct true 0 0 0 (.sort (.succ .zero)) [clampPairMkC]),
      ent 2101 (.ctor true 0 clampPairIndC 0 0 2 (fn2 pairT)),
      ent 2102 (.defn .defn .safe 0 (fn1 pairT) clampBody),
      ent 2109 (.defn .defn .safe 0 (fn2 natT) (.lam {} natT (.lam {} natT (.var 1)))) ]
    [clampPairC]

private def pClampPair : Src.Program :=
  NatLib.attach pClampPairNoLib landLibEntries

/-- End-to-end check: `Nat.land 255 x` produces a runtime `< 2^63` local in `boundedRegs63`,
elides `rc_marker_inc1` when duplicated into `Pair.mk k k`, and passes optimized replay. -/
def checkBelow63EndToEnd : String :=
  let cfg : Config := { names := ["clampPair"] }
  match produceOptCells cfg pClampPair landLibEntries 1 with
  | .error e => s!"produce:{e.code}:{e.message}"
  | .ok (optCert, art) =>
    let arrL := Cfg.Rc.ArrayNative.verifiedArrLayoutCells art.fir
    let b63 := Cfg.Rc.NatCells.boundedRegs63 arrL art.fir
    let hasB63 := b63.toList.any fun (_, s) => !s.toList.isEmpty
    let prog := art.front.lowered.runtime.program
    let hasIncCall (fnIdx : Nat) : Bool :=
      match prog.funcs[fnIdx]? with
      | none => true
      | some f =>
        f.blocks.any fun blk => blk.body.any fun
          | .call _ g _ =>
            match prog.funcs[g]? with
            | some gf => gf.name == "rc_marker_inc1"
            | none => false
          | _ => false
    if !hasB63 then "expected boundedRegs63 to contain a < 2^63 local"
    else if hasIncCall 0 then "expected 0 inc marker calls in clampPair"
    else
      match runOptCells cfg pClampPair optCert landLibEntries 1 with
      | .error e => s!"replay:{e.code}:{e.message}"
      | .ok _ => ""

/-! ## 2. `CellsAsserts` positive & fail-closed checks -/

private def constTrueC : CId := 7
private def pConstTrue : Src.Program :=
  mkProg [ent 2103 (.defn .defn .safe 0 boolT (.const trueC []))] [constTrueC]

private def pairC : CId := 7
private def pairMkC : CId := 8
private def dupPairC : CId := 9
private def pDupPair : Src.Program :=
  let pairT : Term := .const pairC []
  mkProg
    [ ent 2104 (.induct true 0 0 0 (.sort (.succ .zero)) [pairMkC]),
      ent 2105 (.ctor true 0 pairC 0 0 2 (fn2 pairT)),
      ent 2106 (.defn .defn .safe 0 (fn1 pairT)
        (.lam {} natT (ap2 (.const pairMkC []) (.var 0) (.var 0)))) ]
    [dupPairC]

/-- Positive check: `runCellsWithReading` and `runOptCellsWithReading` accept `pConstTrue` carrying
`@[no_alloc]`, `@[no_rc]`, and `@[bounded_stack]`, and `RawInput.lowerCells` accepts an internal
unboxed counted-cells function carrying `@[no_alloc]`, `@[bounded_stack]`, and `@[unboxed]`. -/
def checkCellsAssertsPositive : String :=
  let cfg : Config := { names := ["constTrue"] }
  let daNoAlloc : _root_.Ixon.DefAsserts := { alloc := .noAlloc, boundedStack := true }
  let daNoRc : _root_.Ixon.DefAsserts := { alloc := .noRc, boundedStack := true }
  let rdNoAlloc := mkReading pConstTrue.size constTrueC daNoAlloc
  let rdNoRc := mkReading pConstTrue.size constTrueC daNoRc
  match produceCells cfg pConstTrue [] 1, produceOptCells cfg pConstTrue [] 1 with
  | .error e, _ => s!"produce:{e.code}:{e.message}"
  | _, .error e => s!"produceOpt:{e.code}:{e.message}"
  | .ok (cert, _), .ok (optCert, _) =>
    match DefAsserts.runCellsWithReading cfg pConstTrue rdNoAlloc cert [] 1 with
    | .error e => s!"unopt noAlloc:{e.code}:{e.message}"
    | .ok _ =>
      match DefAsserts.runCellsWithReading cfg pConstTrue rdNoRc cert [] 1 with
      | .error e => s!"unopt noRc:{e.code}:{e.message}"
      | .ok _ =>
        match DefAsserts.runOptCellsWithReading cfg pConstTrue rdNoAlloc optCert [] 1 with
        | .error e => s!"opt noAlloc:{e.code}:{e.message}"
        | .ok _ =>
          match DefAsserts.runOptCellsWithReading cfg pConstTrue rdNoRc optCert [] 1 with
          | .error e => s!"opt noRc:{e.code}:{e.message}"
          | .ok _ =>
            let f0 : Fir.Fun :=
              { key := .const 2120 [], params := [], vars := 0, joins := 0
                body := .ret (.lit (.nat 42)) }
            let f1 : Fir.Fun :=
              { key := .const 2121 [], params := [], vars := 1, joins := 0
                body := .bind 0 (.call 0 []) (.ret (.var 0)) }
            let F : Fir.Program :=
              { funs := Src.NatMap.ofDense [f0, f1], size := 2, exports := [1]
                ctors := [{ key := .src 4, tag := 0, arity := 0 },
                          { key := .src 5, tag := 1, arity := 0 }]
                known := { boolFalse := some (.src 4), boolTrue := some (.src 5) } }
            let bodies := Own.Plain.Live.liveMap F true
            let prop := Own.Plain.Certificate.proposalNatCells F bodies .leaf .leaf
            match Own.Plain.Certificate.admitNatCells F prop with
            | .error m => s!"admit unboxed:{m}"
            | .ok own =>
              match Cfg.Rc.generate F own.bodies with
              | none => "generate unboxed failed"
              | some cfgP =>
                if !Cfg.Rc.checkScopedProgramN true F own.bodies cfgP own.borrows own.uniqs then
                  "scoped unboxed failed"
                else
                  let slow : Rt.NatCells.NatSlow := {}
                  let inp : DefAsserts.RawInput :=
                    { fir := F, bodies := own.bodies, cfg := cfgP,
                      borrows := own.borrows, uniqs := own.uniqs, roots := [(1, "main")] }
                  match inp.lowerCells slow with
                  | .error m => s!"lowerCells unboxed:{m}"
                  | .ok R =>
                    let frames := (List.range R.program.funcs.size).map fun _ =>
                      (default : Xv.Stacking.FrameLayout)
                    let ctx : DefAsserts.CheckCtx :=
                      { cfg := cfgP.base, lir := R.program, frames
                        rawProg := some fun _ => inp.lowerCells slow
                        rcOwn := some { fir := F, own } }
                    let asserts : Src.NatMap _root_.Ixon.DefAsserts :=
                      Src.NatMap.insert .leaf 2120
                        { alloc := .noAlloc, boundedStack := true, unboxed := true }
                    match DefAsserts.check ctx asserts none with
                    | .error e => s!"unboxed positive:{e.code}:{e.message}"
                    | .ok () => ""

/-- Fail-closed check: `runCellsWithReading` and `runOptCellsWithReading` reject violated
`@[no_alloc]`, `@[no_rc]`, `@[unboxed]`, and `@[bounded_stack]` assertions. -/
def checkCellsAssertsReject : String :=
  let cfgPair : Config := { names := ["dupPair"] }
  let cfgTrue : Config := { names := ["constTrue"] }
  let rdNoAlloc := mkReading pDupPair.size dupPairC { alloc := .noAlloc }
  let rdNoRc := mkReading pDupPair.size dupPairC { alloc := .noRc }
  let rdUnboxed := mkReading pDupPair.size dupPairC { unboxed := true }
  let rdStack := mkReading pConstTrue.size constTrueC { boundedStack := true }
  match produceCells cfgPair pDupPair [] 1, produceOptCells cfgPair pDupPair [] 1,
      produceCells cfgTrue pConstTrue [] 1, produceOptCells cfgTrue pConstTrue [] 1 with
  | .error e, _, _, _ => s!"produce pair:{e.code}:{e.message}"
  | _, .error e, _, _ => s!"produceOpt pair:{e.code}:{e.message}"
  | _, _, .error e, _ => s!"produce true:{e.code}:{e.message}"
  | _, _, _, .error e => s!"produceOpt true:{e.code}:{e.message}"
  | .ok (pairCert, _), .ok (pairOptCert, _), .ok (trueCert, trueArt), .ok (trueOptCert, _) =>
    let checks : List String :=
      [ expectCode "assert.no_alloc" "unopt no_alloc"
          (DefAsserts.runCellsWithReading cfgPair pDupPair rdNoAlloc pairCert [] 1),
        expectCode "assert.no_alloc" "opt no_alloc"
          (DefAsserts.runOptCellsWithReading cfgPair pDupPair rdNoAlloc pairOptCert [] 1),
        expectCode "assert.no_rc" "unopt no_rc"
          (DefAsserts.runCellsWithReading cfgPair pDupPair rdNoRc pairCert [] 1),
        expectCode "assert.no_rc" "opt no_rc"
          (DefAsserts.runOptCellsWithReading cfgPair pDupPair rdNoRc pairOptCert [] 1),
        expectCode "assert.unboxed" "unopt unboxed"
          (DefAsserts.runCellsWithReading cfgPair pDupPair rdUnboxed pairCert [] 1),
        expectCode "assert.unboxed" "opt unboxed"
          (DefAsserts.runOptCellsWithReading cfgPair pDupPair rdUnboxed pairOptCert [] 1),
        expectCode "assert.bounded_stack" "unopt bad witness"
          (DefAsserts.runCellsWithReading cfgTrue pConstTrue rdStack trueCert [] 1
            (witness? := some .leaf)),
        expectCode "assert.bounded_stack" "opt bad witness"
          (DefAsserts.runOptCellsWithReading cfgTrue pConstTrue rdStack trueOptCert [] 1
            (witness? := some .leaf)) ]
    let selfLoopFn : Lir.Func :=
      { name := "constTrue", params := [], results := 1
        blocks := #[{ body := #[.call [0] 0 []], term := .ret [.v 0] }] }
    let cyclicLir : Lir.Program := { funcs := #[selfLoopFn], main := 0 }
    let cyclicCtx := DefAsserts.ctxOfCellsFront trueArt.front cyclicLir trueCert.base.frames
    let cyclicCheck := expectCode "assert.bounded_stack" "cyclic bounded_stack"
      (DefAsserts.check cyclicCtx (rdStack.assertsMap trueArt.src) none)
    match (checks ++ [cyclicCheck]).find? (· != "") with
    | some msg => msg
    | none => ""

/-! ## 3. Written `@borrowed`/`@unique` contract checks (`writtenHonouredE`) -/

private def idNatC : CId := 7
private def pIdNat : Src.Program :=
  mkProg [ent 2107 (.defn .defn .safe 0 (fn1 natT) (.lam {} natT (.var 0)))] [idNatC]

private def pUniqueRes : Src.Program :=
  let b : Src.Binder := { mode := { result := .unique } }
  mkProg [ent 2108 (.defn .defn .safe 0 (.pi b natT natT) (.lam b natT (.var 0)))] [idNatC]

/-- Pass and fail-closed checks for `DefAsserts.checkCellsWrittenContracts` and `CellsProduce`'s
`writtenHonouredE` enforcement. -/
def checkWrittenContracts : String :=
  let cfg : Config := { names := ["idNat"] }
  match produceCells cfg pIdNat [] 1 with
  | .error e => s!"produce idNat:{e.code}:{e.message}"
  | .ok (_, art) =>
    match DefAsserts.checkCellsWrittenContracts art.front with
    | .error e => s!"pass checkCellsWrittenContracts:{e.code}:{e.message}"
    | .ok () =>
      let firPatched : Fir.Program :=
        { art.front.fir with
          funs := art.front.fir.funs.map fun fd => { fd with result := .unique } }
      let badFront : CellsFront := { art.front with fir := firPatched }
      let checks : List String :=
        [ expectCode "assert.contract.written" "patched front written contract"
            (DefAsserts.checkCellsWrittenContracts badFront),
          expectCode "assert.contract.written" "produceCells unique result contract"
            (produceCells cfg pUniqueRes [] 1),
          expectCode "assert.contract.written" "produceOptCells unique result contract"
            (produceOptCells cfg pUniqueRes [] 1) ]
      match checks.find? (· != "") with
      | some msg => msg
      | none => ""

#guard checkBelow63Unit
#guard checkBelow63EndToEnd == ""
#guard checkCellsAssertsPositive == ""
#guard checkCellsAssertsReject == ""
#guard checkWrittenContracts == ""

end IxCCTests.Recheck.Rc.CellsAssertsTests
