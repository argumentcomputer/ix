import IxCC.Recheck.OptReplayCore
import IxCC.Cfg.Rc.NatCells
import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Fir.Print
import IxCC.X86.Exe.ValidateK
import IxCC.X86.Exe.CellsCode
import IxCC.CompileClaim

/-! # The uncertified big-`Nat` route (`IxCC.Recheck.NatCells`)

`ixcc compile --nat-cells` (only with `--replay-only`): the plain-RC `--opt` producer
(`OptReplay.finishPlainRcOptWith`'s steps) with the lowering `Cfg.Rc.ArrayInline.lowerPublic` under
`natCells := true`, the optimized `Fir` first given its explicit word coercions
(`Cfg.Rc.NatCells.Box.run`). It emits an object (`-o`) and, with `--exe FILE --no-embed-cert`, the
executable of the first root (`buildExe`), and no certificate: there is no replay, so nothing
about the object is checked beyond what the producer's own steps check.

Known gaps of this staging route, each recorded in the design:
* a primitive whose library entry the program does not export as a root (`slowOf`) keeps a slow
  edge that fails with `natOverflow`. -/

set_option autoImplicit false

namespace IxCC.Recheck.NatCells

open IxCC.Recheck.OptReplay (remapXlEnv)

/-- What `produceObject` gives: the object and the roots (`Recheck.rootsOf`) of `src`. -/
structure Produced where
  backend : Backend.Artifact
  src : Src.Program
  roots : List Root

/-- The executable writer's input for the first root (`Exe.fragment`'s rules: at most
`maxParams` `Nat` parameters, a `Nat` or a field-less constructor result), calling the root's
export on placed words (`Cfg.Rc.NatCells.placedSymbol`). -/
def exeInput (p : Produced) (layout : X86.Exe.Layout) : Except Err X86.Exe.Input := do
  let err := fun (code message : String) => ({ stage := .exe, code, message } : Err)
  let some root := p.roots.head? | throw (err "exe.root" "the program has no root")
  unless root.params ≤ maxParams && CompileClaim.rootParamsAllNat p.src root do
    throw (err "exe.params" s!"root {root.name}: an executable passes at most {maxParams} Nat parameters")
  let result ← match root.ty with
    | some (_, .nat) => pure X86.Exe.ResultKind.nat
    | some (sig, .ind i) =>
      if CompileClaim.isImmortalViewType sig (.ind i) then
        pure (.enum ((sig.inds[i]?.map List.length).getD 0))
      else throw (err "exe.result" s!"root {root.name} returns constructors with fields")
    | some (_, .arr _) => throw (err "exe.result" s!"root {root.name} returns an array")
    | none => throw (err "exe.result" s!"root {root.name} has no readback type")
  unless layout.check do throw (err "exe.layout" X86.Exe.Error.layout.render)
  pure { object := p.backend.object, root := Cfg.Rc.NatCells.placedSymbol root.symbol,
         arity := root.params, result, layout }

/-- The executable of the first root, without a certificate: the cells shell
(`X86.Exe.Cells.shell`), which passes and prints naturals of any size. -/
def buildExe (p : Produced) (layout : X86.Exe.Layout) : Except Err ByteArray := do
  let i ← exeInput p layout
  match X86.Exe.Cells.writeChecked i with
  | .ok c => pure c.checked.bytes
  | .error e => throw { stage := .exe, code := "exe.write", message := e.render }

/-- The library entry (`IxCC.BigNat.NatEntry`) that is the slow path of each `Nat` primitive. -/
def entryName : Lam.Prim → Option String
  | .natAdd => some "IxCC.BigNat.NatEntry.add"
  | .natSub => some "IxCC.BigNat.NatEntry.sub"
  | .natMul => some "IxCC.BigNat.NatEntry.mul"
  | .natDiv => some "IxCC.BigNat.NatEntry.div"
  | .natMod => some "IxCC.BigNat.NatEntry.mod"
  | .natPow => some "IxCC.BigNat.NatEntry.pow"
  | .natGcd => some "IxCC.BigNat.NatEntry.gcd"
  | .natBeq => some "IxCC.BigNat.NatEntry.beq"
  | .natBle => some "IxCC.BigNat.NatEntry.ble"
  | .natBlt => some "IxCC.BigNat.NatEntry.blt"
  | .natLand => some "IxCC.BigNat.NatEntry.land"
  | .natLor => some "IxCC.BigNat.NatEntry.lor"
  | .natXor => some "IxCC.BigNat.NatEntry.xor"
  | .natShl => some "IxCC.BigNat.NatEntry.shiftLeft"
  | .natShr => some "IxCC.BigNat.NatEntry.shiftRight"
  | .natPred => some "IxCC.BigNat.NatEntry.pred"
  | _ => none

/-- The slow entries of a program whose roots `names` are the exports `exports`: a primitive's
entry is the export of the root named by `entryName`, if any. -/
def slowOf (names : List String) (exports : List Fir.FunId) : Rt.NatCells.NatSlow where
  entry op := (entryName op).bind fun n => ((exports.zip names).find? (·.2 == n)).map (·.1)

/-- How each export of `lowered` passes its arguments: the functions `Cfg.Rc.NatCells.wrapRoots`
appends, from the first root's wrapper on, take words passed unchanged (a root's wrapper
(`Rt.NatCells.rootWrapper`) untagged words, a root's `placedExport` placed tagged words); every
other export as `lowered.reps` says. -/
def cellsReps (lowered : Cfg.Rc.Public.Lowered) (f : Lir.FunId) :
    Option (List Xv.Stacking.ArgRep) :=
  if lowered.runtime.roots.any (·.1 ≤ f) then
    lowered.runtime.program.funcs[f]?.map fun fn => fn.params.map fun _ => .word
  else lowered.reps f

/-- The cells route's diagnostic dump (`--dump-ir natcells`), print-only. For each function of the
optimized `Fir` after `Box.run`: the raw registers and result of `verifiedArrLayoutCells` with
their widths and certified shapes, the word-defined registers `Box.wordDefs` finds on `Fir` (the
lowering checks its own set, `WordDefs.checkedWordDefs`, on the consumed program), and the
registers and result `cellsLayout` keeps raw; then that `Fir`. -/
def dumpCells (cfg : Config) (inp : Recheck.Input) : Except Err String := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp (nativeArrays := true)
  let F := Own.Plain.plainLowerFir (Cfg.Rc.NatCells.Box.run front.firRawOpt)
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCells F
  let W := Cfg.Rc.NatCells.Box.wordDefs F L
  let C := Cfg.Rc.NatCells.cellsLayout W L
  let width : Option Src.Width → String := fun
    | some w => s!"w{w.bits}"
    | none => "tagged"
  let funs := F.funs.toList.map fun (f, fd) =>
    let S := Cfg.Rc.NatCells.regShapes L f fd
    let raw := (L.vars.getD f .leaf).toList.map fun (x, w) =>
      s!"x{x}:w{w.bits}:{Fir.ShapeInfer.render (S.getD x .any)}"
    let ws := (W.vars.getD f .leaf).toList.map fun (x, _) => s!"x{x}"
    let kept := (C.vars.getD f .leaf).toList.map fun (x, _) => s!"x{x}"
    s!"{Cfg.Rc.NatCells.funLabel F f}\n  raw [{" ".intercalate raw}] ret \
      {width (L.retWidth f)}:{Fir.ShapeInfer.render (L.cert.fn f).ret}\n  \
      words [{" ".intercalate ws}] ret {W.ret f}\n  \
      cells raw [{" ".intercalate kept}] ret {width (C.retWidth f)}"
  pure ("\n".intercalate (["== natcells =="] ++ funs ++ ["== fir after Box ==", F.render]))

/-- Produce the object of `inp` with naturals' leaf cells (no certificate, no replay). -/
def produceObject (cfg : Config) (inp : Recheck.Input) : Except Err Produced := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp (nativeArrays := true)
  let boxed := Cfg.Rc.NatCells.Box.run front.firRawOpt
  let front := { front with firRawOpt := boxed, fir := Own.Plain.plainLowerFir boxed }
  do
    (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    (Own.Plain.writtenHonouredE front.enrichedFir .leaf .leaf).mapError fun message =>
      { stage := .cert, code := "assert.contract.written", message }
    let bodies := Own.Plain.Live.liveMap front.enrichedFir true
    let ownP := Own.Plain.Certificate.proposalNatCells front.fir bodies .leaf .leaf
    RcReplay.checkProposalFits ownP
    let admittedOwn ← (Own.Plain.Certificate.admitNatCells front.fir ownP).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
      throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
    unless Cfg.Rc.checkScopedProgramN true front.fir admittedOwn.bodies candidate admittedOwn.borrows
        admittedOwn.uniqs do
      throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
    if !(Rt.lowerStrs candidate.base).isEmpty then
      throw { stage := .rt, code := "rt.string",
              message := "surviving string literal on the plain-RC path" }
    let lowered ← (Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } front.fir admittedOwn.bodies
        candidate admittedOwn.borrows admittedOwn.uniqs {} (natCells := true)
        (slow := slowOf cfg.names candidate.base.exports)).mapError
        fun message =>
      { stage := .rt, code := "rc.lower", message }
    let (compactLir, gcMap) := Lir.Gc.compactExports (Lir.Opt.run lowered.runtime.program)
    let layout : Cfg.Rc.Native.Layout :=
      ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
    let env := remapXlEnv gcMap { layout.arrEnv cfg.env with allowRbp := cfg.env.allowRbp }
    let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
    let allocated ← (Xv.Alloc.runProducer env xv).mapError fun message =>
      { stage := .alloc, code := "alloc.fallback", message }
    let provenance := cfg.provenance.getD
      (.ixir1Policy ((front.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)
    let bcfg : Backend.Config :=
      { lowered.runtime.config provenance with
        layouts := some (Xv.Stacking.produce allocated.program)
        reps := Lir.Gc.remapReps gcMap (cellsReps lowered), env }
    let (stacked, program, exports) ← (Backend.lay allocated.program bcfg).mapError Err.ofBackend
    let backend ← (Backend.finish allocated.program.main stacked program exports provenance).mapError
      Err.ofBackend
    let rows := (List.range front.src.roots.length).zip
      (front.src.roots.zip (candidate.base.exports.zip lowered.runtime.roots))
    pure { backend, src := front.src, roots := Recheck.rootsOf cfg front.src candidate.base lowered.runtime rows }

end IxCC.Recheck.NatCells
