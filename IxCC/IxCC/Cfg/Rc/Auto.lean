import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Certificate
import IxCC.Cfg.Rc.Check
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.Native
import IxCC.Cfg.Rc.Public
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.StaticFree

/-! # Auto-Dispatched RC Program Gate & Native Lowering (O2 Live Wiring)

Extends RC program checking and public/native lowering so array-free programs may pass either the
shallow ownership checker (`Own.Plain.checkOwned`) OR the deep-uniqueness ownership checker
(`Own.Plain.checkDeepOwned`) via `Own.Plain.checkOwnedAuto`, without altering the
`ixcc/own-plain/3` JSON certificate format, `RcRawCert`, or any existing `Cfg.Rc.checkProgram` /
`Cfg.Rc.Public.lower` API or proof. Array-using programs (`F.hasArrPrim = true`) behave identically
to the existing path.

When `useDeepStaticFree` holds (array-free programs accepted by `Own.Plain.checkDeepOwned` under
`Own.Plain.inferDeepAuto`), `Native.lowerAuto` lowers `dun`-proved `.dec`, `.dropSlot`, and `dun`
static-unique `.reset` dead-field drops through count-free static-free procedures (`freeDeep`,
`freeLeaf`, `resetDWrapper`), inlines them (`StaticFree.inlineProgram`), and prunes unused
static-free runtime procedures (`StaticFree.pruneDeadStaticFree`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc

/-- Program gate using `Own.Plain.checkOwnedAuto` (accepts shallow `checkOwned` OR array-free
`checkDeepOwned` under `inferDeepAuto`). -/
def checkProgramAuto (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (candidate : Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  Own.Plain.checkOwnedAuto F bodies borrows uniqs &&
    match generate F bodies candidate.raw with
    | none => false
    | some expected => programEq expected candidate

/-- Scoped dense-source program gate using `checkProgramAuto`. -/
def checkScopedProgramAuto (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  checkProgramAuto F bodies P borrows uniqs && programNames F bodies && sourceDense F

/-- Whether an array-free program is eligible for deep-uniqueness count-free static-free lowering. -/
def useDeepStaticFree (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  !Own.Plain.firHasArrPrim F &&
    Own.Plain.programDomain F &&
    let (duns, jUniqsMap, jDunsMap) := Own.Plain.inferDeepAuto F bodies borrows uniqs
    Own.Plain.checkDeepOwned F bodies borrows uniqs duns jUniqsMap jDunsMap

namespace Native

/-- Native RC lowering accepting any program admitted by `checkProgramAuto` (shallow `checkOwned`
or array-free deep-uniqueness `checkDeepOwned`). When `useDeepStaticFree` holds, emits count-free
static-free lowering for `dun`-proved `.dec`, `.dropSlot`, and `dun` static-unique `.reset`. -/
def lowerAuto (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : Except String Rt.Lowered := do
  unless checkProgramAuto F bodies P borrows uniqs do throw "unchecked RC Cfg candidate"
  if useDeepStaticFree F bodies borrows uniqs then
    (Rt.checkSwitches P.base).mapError (·.render)
    let some main := P.base.exports.head? | throw "no exports"
    let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
    unless l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
      throw "constructor table has a layout the counted heap does not allocate"
    let (duns, jUniqsMap, jDunsMap) := Own.Plain.inferDeepAuto F bodies borrows uniqs
    let sites := DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
    let pairs ← (List.range P.base.size).mapM fun f => do
      let some fd := P.base.fun? f | throw "missing admitted source function"
      let lowered ← consumeFunction P l fd
      pure (f, lowered)
    let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
    unless Raw.rawOk P.raw consumed do
      throw "the raw word layout fails the native flow check"
    let named := P.base.exports.zipIdx.map fun (f, i) =>
      (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
    let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
    let tables := Raw.rawTables P.raw consumed { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 }
    let funcs ← (Rt.Lower.functions tables consumed roots (List.range P.base.size)).mapError Rt.Error.render
    let wrappers := [incrementWrapper l.incProc, decrementWrapper l.decProc] ++
      l.ctors.zipIdx.map (fun (c, i) => allocationWrapper (l.allocProc i) c.arity)
    let procedures := [Rt.Rc.Procs.inc, Rt.Rc.Gen.dec] ++
      l.ctors.map (fun c => Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))
    let resetWrappers := l.ctors.map fun c =>
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      mkResetWrapper l.isUniqueProc l.incProc l.decProc lay (lay.cls?.getD 0)
    let resetUWrappers := l.ctors.map fun c =>
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      mkResetUWrapper l.decProc lay (lay.cls?.getD 0)
    let reuseWrappers := l.ctors.zipIdx.map fun (c, i) =>
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      mkReuseWrapper (l.allocProc i) lay (lay.cls?.getD 0)
    let reuseUWrappers := l.ctors.map fun c =>
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      mkReuseUWrapper lay (lay.cls?.getD 0)
    let reuseProcs := [Rt.Rc.Gen.isUnique] ++ resetWrappers ++ resetUWrappers ++
      reuseWrappers ++ reuseUWrappers
    let raw : Lir.Program := StaticFree.rewriteProgram l sites
      { funcs := (funcs ++ wrappers ++ procedures ++
          [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++ reuseProcs ++
          staticFreeProcs l).toArray, main }
    let program : Lir.Program :=
      (StaticFree.pruneDeadStaticFree l (Prune.pruneDeadRuntime l
        (StaticFree.inlineProgram l (FastDec.install l (InlineWrappers.inlineProgram l
          (Prune.pruneUnusedReuse l (Inline.inlineProgram l raw))))))).splitCriticalEdges
    program.check
    return {
      program
      init := l.init
      natPow := l.init + 1
      natGcd := l.init + 2
      roots }
  else
    Native.lower config F bodies P borrows uniqs

end Native

namespace Public

/-- Public plain-RC lowering accepting `checkProgramAuto` (shallow or array-free deep uniqueness). -/
def lowerAuto (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : Except String Lowered := do
  let original ← Native.lowerAuto config F bodies P borrows uniqs
  let layout : Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

/-- Unified certified plain-RC public lowering with O2 deep-uniqueness support:
* array-using programs (`F.hasArrPrim = true`) run the exact unchanged `ArrayPublic.lower`;
* array-free programs run `Public.lowerAuto` (using count-free static-free lowering whenever
  `useDeepStaticFree` holds, and otherwise falling back identically to `Public.lower`). -/
def lowerUnifiedAuto (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except String Lowered :=
  if F.hasArrPrim then
    ArrayPublic.lower config F bodies P borrows uniqs ll
  else
    Public.lowerAuto config F bodies P borrows uniqs

theorem lowerUnifiedAuto_arrayFree_eq (config : Rt.Config) (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (hfree : F.hasArrPrim = false) :
    lowerUnifiedAuto config F bodies P borrows uniqs ll =
      Public.lowerAuto config F bodies P borrows uniqs := by
  simp [lowerUnifiedAuto, hfree]

end Public
end IxCC.Cfg.Rc
