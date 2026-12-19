import IxCC.Recheck.Rc.CellsProduce

/-! # Certified Counted-Cells Producer & Replay Round-Trip Tests

Self-contained tests (no external fixtures, no `native_decide`) exercising `produceCells`,
`runCells`, `produceOptCells`, `runOptCells`, and `buildCellsExe` (`X86.Exe.Cells.writeChecked`):

1. `idNat` and `const42` (`E = []`): unoptimized and optimized produce → replay round-trips with
   exact ELF object byte equality, certified ELF executable generation (`buildCellsExe`), and
   cross-verifier `allowRbp` invariance.
2. `inc2` (`Nat.succ` lowered to `.natAdd`, with attached `NatLib.Entry`): successor path through
   unoptimized and optimized counted-cells replay and certified executable generation.
3. `addPair` (`Nat.add` with attached `NatLib.Entry`): exercises the counted-cells fast path +
   slow-edge dispatch through `produceCells → runCells`, `produceOptCells → runOptCells →
   buildCellsExe`, and fail-closed refusals (`natlib.missing`, `own.plain` on default-mode tag,
   `lir.opt` on invalid optimization trace). -/

set_option autoImplicit false

namespace IxCCTests.Recheck.Rc.CellsReplayTests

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

private def idNatC : CId := 7
private def pIdNat : Src.Program :=
  mkProg [ent 2001 (.defn .defn .safe 0 (fn1 natT) (.lam {} natT (.var 0)))] [idNatC]

private def const42C : CId := 7
private def pConst42 : Src.Program :=
  mkProg [ent 2005 (.defn .defn .safe 0 natT (.natLit 42))] [const42C]

private def addPairC : CId := 7
private def addEntryC : CId := 8

private def addLibEntries : List NatLib.Entry :=
  [{ op := .natAdd, entry := addEntryC, thm := 0 }]

private def pInc2NoLib : Src.Program :=
  mkProg
    [ ent 2002 (.defn .defn .safe 0 (fn1 natT)
        (.lam {} natT (ap (.const succC []) (ap (.const succC []) (.var 0))))),
      ent 2004 (.defn .defn .safe 0 (fn2 natT)
        (.lam {} natT (.lam {} natT (.var 1)))) ]
    [addPairC]

private def pInc2WithLib : Src.Program :=
  NatLib.attach pInc2NoLib addLibEntries

private def pAddNoLib : Src.Program :=
  mkProg
    [ ent 2003 (.defn .defn .safe 0 (fn2 natT)
        (.lam {} natT (.lam {} natT (ap2 (.const addC []) (.var 1) (.var 0))))),
      ent 2004 (.defn .defn .safe 0 (fn2 natT)
        (.lam {} natT (.lam {} natT (.var 1)))) ]
    [addPairC]

private def pAddWithLib : Src.Program :=
  NatLib.attach pAddNoLib addLibEntries

private def hasElfMagic (bs : ByteArray) : Bool :=
  bs.size ≥ 4 && bs[0]! == 0x7f && bs[1]! == 0x45 && bs[2]! == 0x4c && bs[3]! == 0x46

/-- Round-trip check: `produceCells` → `runCells` with byte equality and `buildCellsExe`
(empty string on success, diagnostic on failure). -/
def checkUnopt (cfg : Config) (P : Src.Program) (E : List NatLib.Entry) (nUser : Nat) : String :=
  match produceCells cfg P E nUser with
  | .error e => s!"produce:{e.code}:{e.message}"
  | .ok (cert, art1) =>
    match runCells cfg P cert E nUser with
    | .error e => s!"replay:{e.code}:{e.message}"
    | .ok art2 =>
      if art1.backend.object != art2.backend.object then "obj mismatch"
      else
        match buildCellsExe art2 {} with
        | .error e => s!"exe:{e.code}:{e.message}"
        | .ok ⟨_, ce⟩ => if hasElfMagic ce.checked.bytes then "" else "bad elf magic"

/-- Round-trip check: `produceOptCells` → `runOptCells` with byte equality and `buildCellsExe`
(empty string on success, diagnostic on failure). -/
def checkOpt (cfg : Config) (P : Src.Program) (E : List NatLib.Entry) (nUser : Nat) : String :=
  match produceOptCells cfg P E nUser with
  | .error e => s!"produceOpt:{e.code}:{e.message}"
  | .ok (cert, art1) =>
    match runOptCells cfg P cert E nUser with
    | .error e => s!"replayOpt:{e.code}:{e.message}"
    | .ok art2 =>
      if art1.backend.object != art2.backend.object then "opt obj mismatch"
      else
        match buildCellsExe art2 {} with
        | .error e => s!"exeOpt:{e.code}:{e.message}"
        | .ok ⟨_, ce⟩ => if hasElfMagic ce.checked.bytes then "" else "bad opt elf magic"

/-- Cross-verifier `allowRbp` invariance for `produceCells` / `runCells` and `produceOptCells` /
`runOptCells`. -/
def checkAllowRbpInvariance : String :=
  let cfg14 : Config := { names := ["idNat"], env := { allowRbp := true } }
  let cfg13 : Config := { names := ["idNat"], env := { allowRbp := false } }
  match produceCells cfg14 pIdNat [] 1 with
  | .error e => s!"unopt14:{e.code}:{e.message}"
  | .ok (cert14, art14) =>
    if !cert14.base.allowRbp then "cert14.allowRbp=false"
    else
      match runCells cfg13 pIdNat cert14 [] 1 with
      | .error e => s!"replay13:{e.code}:{e.message}"
      | .ok artReplay =>
        if artReplay.backend.object != art14.backend.object then "unopt allowRbp mismatch"
        else
          match produceOptCells cfg13 pIdNat [] 1 with
          | .error e => s!"opt13:{e.code}:{e.message}"
          | .ok (cert13, art13) =>
            if cert13.cells.base.allowRbp then "cert13.allowRbp=true"
            else
              match runOptCells cfg14 pIdNat cert13 [] 1 with
              | .error e => s!"replayOpt14:{e.code}:{e.message}"
              | .ok artReplay2 =>
                if artReplay2.backend.object != art13.backend.object then "opt allowRbp mismatch"
                else ""

/-- Fail-closed checks: missing `Nat` library entry, default-mode ownership tag, and invalid
LIR optimization trace are all refused with their expected error codes. -/
def checkFailClosed : String :=
  let cfg : Config := { names := ["addPair"] }
  match produceCells cfg pAddNoLib [] 1 with
  | .ok _ => "missing natlib unexpectedly accepted"
  | .error e =>
    if e.code != "natlib.missing" then s!"expected natlib.missing, got {e.code}:{e.message}"
    else
      match produceCells cfg pAddWithLib addLibEntries 1 with
      | .error e => s!"addWithLib:{e.code}:{e.message}"
      | .ok (cert, _) =>
        let badCert : CellsCert := { cert with own := { cert.own with format := .v3 } }
        match runCells cfg pAddWithLib badCert addLibEntries 1 with
        | .ok _ => "v3 own cert unexpectedly accepted"
        | .error e =>
          if e.code != "own.plain" then s!"expected own.plain, got {e.code}:{e.message}"
          else
            match produceOptCells cfg pAddWithLib addLibEntries 1 with
            | .error e => s!"optAddWithLib:{e.code}:{e.message}"
            | .ok (optCert, _) =>
              let badOpt : CellsOptCert := { optCert with trace := [.check 9999 default default] }
              match runOptCells cfg pAddWithLib badOpt addLibEntries 1 with
              | .ok _ => "bad trace unexpectedly accepted"
              | .error e =>
                if e.code != "lir.opt" then s!"expected lir.opt, got {e.code}:{e.message}"
                else ""

/-- Direct unit check for `immResult` (`natLor`/`natXor`/`natGcd`, and non-immediate `natMod` on
unknown first operand), `immVarsOf` (nullary `.alloc` and bitwise/gcd), and `instrRaw` elision of
`inc`/`dec`/`freeLeaf` calls on known-immediate registers. -/
def checkImmElideUnit : Bool :=
  let immResOk :=
    Rt.NatCells.immResult .natLor [true, true] &&
    !Rt.NatCells.immResult .natLor [true, false] &&
    !Rt.NatCells.immResult .natLor [false, true] &&
    Rt.NatCells.immResult .natXor [true, true] &&
    !Rt.NatCells.immResult .natXor [true, false] &&
    Rt.NatCells.immResult .natGcd [true, true] &&
    !Rt.NatCells.immResult .natGcd [false, true] &&
    !Rt.NatCells.immResult .natMod [false, true]
  let ctor0 : Fir.CtorInfo :=
    { key := .src 0, tag := 1, nobj := 0, nscalar := 0, fieldKinds := [] }
  let ctor1 : Fir.CtorInfo :=
    { key := .src 1, tag := 0, nobj := 1, nscalar := 0, fieldKinds := [.shared] }
  let fd : Cfg.Fun :=
    { key := .const 0 default, sig := default, vars := 10
      blocks := [{
        params := [(0, default)]
        body := [
          .bind 1 (.alloc ctor0 [] .shared),
          .bind 2 (.alloc ctor1 [.var 0] .shared),
          .bind 3 (.fir (.prim .natLor [.lit (.nat 7), .lit (.nat 9)])),
          .bind 4 (.fir (.prim .natXor [.var 3, .lit (.nat 3)])),
          .bind 5 (.fir (.prim .natGcd [.var 4, .lit (.nat 6)]))
        ]
        term := .ret (.var 5)
      }] }
  let imms := Rt.NatCells.immVarsOf (fun _ => none) fd
  let immSetOk :=
    imms.contains 1 && !imms.contains 2 &&
    imms.contains 3 && imms.contains 4 && imms.contains 5
  let R : Rt.NatCells.CellTables :=
    { base := { ctors := [], known := {}, bools := none, natPow := 0, natGcd := 0 }
      slow := { inc := some 10, dec := some 11, freeLeaf := some 12 }
      immVar := fun _ y => y == 1 }
  let st0 : Rt.Lower.St := { fresh := 20 }
  let elided (g : Fir.FunId) (as : List Fir.Arg) : Bool :=
    match (Rt.NatCells.instrRaw 0 R (.bind 9 (.fir (.call g as)))).run st0 with
    | .ok (true, st') => st'.acc.isEmpty
    | _ => false
  let emitted (g : Fir.FunId) (as : List Fir.Arg) : Bool :=
    match (Rt.NatCells.instrRaw 0 R (.bind 9 (.fir (.call g as)))).run st0 with
    | .ok (true, st') => st'.acc.length == 1
    | _ => false
  immResOk && immSetOk &&
  elided 10 [.var 1, .lit (.nat 1)] &&
  elided 11 [.var 1] &&
  elided 12 [.var 1] &&
  emitted 10 [.var 2, .lit (.nat 1)] &&
  emitted 11 [.var 2] &&
  emitted 12 [.var 2]

private def useBoolC : CId := 7
private def immDupC : CId := 8
private def pImmDup : Src.Program :=
  let useBoolT : Term := .pi {} boolT (.pi {} boolT (.pi {} natT natT))
  let useBoolBody : Term := .lam {} boolT (.lam {} boolT (.lam {} natT (.var 0)))
  let immDupBody : Term :=
    .lam {} natT (.letE false (.value .many) .rel boolT (.const trueC [])
      (ap (ap2 (.const useBoolC []) (.var 0) (.var 0)) (.var 1)))
  mkProg
    [ ent 2006 (.defn .defn .safe 0 useBoolT useBoolBody),
      ent 2007 (.defn .defn .safe 0 (fn1 natT) immDupBody) ]
    [immDupC]

/-- End-to-end check: a nullary constructor duplicated across a call elides its `inc`/`dec`
count-marker calls in the lowered user function and passes unopt + opt replay & ELF build. -/
def checkImmDupElide : String :=
  let cfg : Config := { names := ["immDup"] }
  match produceCells cfg pImmDup [] 2 with
  | .error e => s!"produce:{e.code}:{e.message}"
  | .ok (cert, art) =>
    let prog := art.front.lowered.runtime.program
    let hasRcCall (fnIdx : Nat) : Bool :=
      match prog.funcs[fnIdx]? with
      | none => true
      | some f =>
        f.blocks.any fun blk => blk.body.any fun
          | .call _ g _ =>
            match prog.funcs[g]? with
            | some gf => gf.name == "rc_marker_inc1" || gf.name == "rc_marker_dec"
            | none => false
          | _ => false
    if hasRcCall 0 then "expected 0 inc/dec marker calls in immDup"
    else
      match runCells cfg pImmDup cert [] 2 with
      | .error e => s!"replay:{e.code}:{e.message}"
      | .ok art2 =>
        if art.backend.object != art2.backend.object then "obj mismatch"
        else
          let optRes := checkOpt cfg pImmDup [] 2
          if optRes != "" then s!"opt:{optRes}" else ""

#guard checkUnopt { names := ["idNat"] } pIdNat [] 1 == ""
#guard checkOpt { names := ["idNat"] } pIdNat [] 1 == ""
#guard checkUnopt { names := ["const42"] } pConst42 [] 1 == ""
#guard checkOpt { names := ["const42"] } pConst42 [] 1 == ""
#guard checkAllowRbpInvariance == ""
#guard checkUnopt { names := ["inc2"] } pInc2WithLib addLibEntries 1 == ""
#guard checkOpt { names := ["inc2"] } pInc2WithLib addLibEntries 1 == ""
#guard checkUnopt { names := ["addPair"] } pAddWithLib addLibEntries 1 == ""
#guard checkOpt { names := ["addPair"] } pAddWithLib addLibEntries 1 == ""
#guard checkFailClosed == ""
#guard checkImmElideUnit
#guard checkImmDupElide == ""

end IxCCTests.Recheck.Rc.CellsReplayTests
