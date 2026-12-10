import IxCC.Cfg.Rc.ArrayInline
import IxCC.Rt.NatCells.Generic

/-! # The RC array lowering with naturals' leaf cells (`IxCC.Cfg.Rc.NatCells`)

Staging twins of `ArrayInline.lowerNative` and `lowerPublic` for the big-`Nat` switch `natCells`
(design `plans/onerc/design.md` §10.2.4): the array consumption runs with `natCells := true` and
the functions lower through `Rt.NatCells` (tag tests, slow edges). Two layouts:
* one copy (the default): every function once over `cellsLayout` (only registers and returns its
  certificate bounds below their width stay raw);
* two copies (`twoCopy := true`, `Rt.NatCells.Generic.functionsTwo`): a fast copy over the
  verified raw layout with unbounded returns tagged and the registers that only carry a tagged
  natural between tagged places kept tagged (`Rt.NatCells.Generic.keptTagged`), whose overflow
  edges deopt, and for the functions where the layouts differ a generic copy over `cellsLayout`,
  which is the one-copy lowering of that function.
Only the uncertified `--nat-cells` route calls these; nothing is proved about them. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.ArrayInline

/-- The raw layout with cells: a raw register or return whose certified shape is not bounded by
its width becomes tagged (a raw slot cannot hold a cell, which an unbounded natural may need), so
`natRaw64`'s overflow-checked form is never reached. Bounded ones stay raw. -/
def cellsLayout (L : Raw.ArrLayout) : Raw.ArrLayout :=
  { L with
    vars := Src.NatMap.ofList (L.vars.toList.map fun (f, m) =>
      (f, Src.NatMap.ofList (m.toList.filter fun (x, w) =>
        ((L.cert.fn f).var x).le (.natLt w.size))))
    rets := Src.NatMap.ofList (L.rets.toList.filter fun (f, w) =>
      (L.cert.fn f).ret.le (.natLt w.size)) }

/-- `L` with the registers `drop f` of each function `f` tagged. -/
def withoutVars (L : Raw.ArrLayout) (drop : Src.NatMap Src.NatSet) : Raw.ArrLayout :=
  { L with
    vars := Src.NatMap.ofList (L.vars.toList.map fun (f, m) =>
      (f, Src.NatMap.ofList (m.toList.filter fun (x, _) => !(drop.getD f .leaf).contains x))) }

/-- The cell tables of a consumed program: `ArrayNative.rawTables` over `cellsLayout`, the slow
entries `slow`, the tagged registers each function knows to be immediates, and the `.packed .w64`
allocator leaf cells come from. -/
def cellTables (l : Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) :
    Rt.NatCells.CellTables :=
  let R := rawTables l L consumed
  let imm : Src.NatMap Src.NatSet := Src.NatMap.ofList (consumed.funs.toList.map fun (f, fd) =>
    (f, Rt.NatCells.immVarsOf (R.varWidth f) fd))
  { R with
    slow
    immVar := (fun f x => (imm.getD f .leaf).contains x)
    leafAlloc := some (packedOpsFns l .w64).alloc }

/-- `ArrayInline.lowerNative` with cells. -/
def lowerNative (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (slow : Rt.NatCells.NatSlow := {}) (twoCopy : Bool := false) : Except String Rt.Lowered := do
  unless checkScopedProgram F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
  unless !P.base.ctors.any (·.key == .arr) do
    throw "constructor table must not contain the reserved array key"
  unless P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr do
    throw "known Nat constructors must not use the reserved array key"
  unless ll.ok do
    throw "list layout tags exceed physical header"
  unless (!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
      listLayoutMatches P.base.ctors P.base.known ll do
    throw "list constructor pins must match list layout when toList or pinned List is used"
  (Rt.checkSwitches P.base).mapError (·.render)
  let some main := P.base.exports.head? | throw "no exports"
  let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  unless l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
    throw "constructor table has a layout the counted heap does not allocate"
  let arrL := verifiedArrLayout F
  unless Raw.arrLayoutOk F arrL do
    throw "verified array layout check declined"
  let uniqSets := DropUniq.collectAll F bodies borrows uniqs
  let pairs ← consumeAll P arrL uniqSets true true
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let RG := cellTables l (cellsLayout arrL) consumed slow
  let lowered : Except Rt.Error (List Lir.Func × List Lir.Func) :=
    if twoCopy then
      let rawL : Raw.ArrLayout := { arrL with rets := (cellsLayout arrL).rets }
      let fastL := withoutVars rawL
        (Rt.NatCells.Generic.keptTagged (cellTables l rawL consumed slow) RG consumed
          (List.range P.base.size) fun f => P.base.exports.contains f)
      let genBase := (rawProgram l [] main ll).funcs.size + P.base.size
      Rt.NatCells.Generic.functionsTwo (cellTables l fastL consumed slow) RG consumed roots
        (List.range P.base.size) genBase
    else
      (·, []) <$> Rt.NatCells.functions RG consumed roots (List.range P.base.size)
  let (funcs, gens) ← lowered.mapError Rt.Error.render
  let fastP := inlineProgram l (rawProgram l funcs main ll)
  let program : Lir.Program :=
    { fastP with funcs := fastP.funcs ++ (gens.map (inlineFunc l)).toArray }.splitCriticalEdges
  program.check
  return {
    program
    init := l.init
    natPow := l.init + 1
    natGcd := l.init + 2
    roots }

/-- `ArrayInline.lowerPublic` with cells. -/
def lowerPublic (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (slow : Rt.NatCells.NatSlow := {}) (twoCopy : Bool := false) :
    Except String Public.Lowered := do
  let original ← lowerNative config F bodies P borrows uniqs ll slow twoCopy
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (Public.dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

end IxCC.Cfg.Rc.NatCells
