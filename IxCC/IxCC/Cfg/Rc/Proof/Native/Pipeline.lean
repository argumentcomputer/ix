import IxCC.Cfg.Rc.Native
import IxCC.Cfg.Rc.Proof.PublicApi
import IxCC.Rt.Proof.Program

/-! Read actual native admission off without changing its execution. Runtime
procedure proofs apply to the concrete program before the final edge split;
the split is explicit here and must be composed using Lir's relabelling proof. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

def layoutOf (P : Program) : Layout :=
  ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩

def consumeAll (P : Program) : Except String (List (Nat × Cfg.Fun)) :=
  (List.range P.base.size).mapM fun f => do
    let some fd := P.base.fun? f | throw "missing admitted source function"
    let lowered ← consumeFunction P (layoutOf P) fd
    pure (f, lowered)

def consumed (P : Program) (pairs : List (Nat × Cfg.Fun)) : Cfg.Program :=
  { P.base with funs := Src.NatMap.ofList pairs }

def rootsOf (config : Rt.Config) (P : Program) : List (Nat × String) :=
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)

def tablesOf (P : Program) (pairs : List (Nat × Cfg.Fun)) : Rt.Lower.Tables :=
  Raw.rawTables P.raw (consumed P pairs)
    { Rt.Lower.tables (consumed P pairs) with
      natPow := (layoutOf P).init + 1, natGcd := (layoutOf P).init + 2 }

def wrappers (l : Layout) : List Lir.Func :=
  [incrementWrapper l.incProc, decrementWrapper l.decProc] ++
    l.ctors.zipIdx.map (fun (c, i) => allocationWrapper (l.allocProc i) c.arity)

def procedures (l : Layout) : List Lir.Func :=
  [Rt.Rc.Procs.inc, Rt.Rc.Gen.dec] ++
    l.ctors.map (fun c => Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))

def resetWrappers (l : Layout) : List Lir.Func :=
  l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkResetWrapper l.isUniqueProc l.incProc l.decProc lay (lay.cls?.getD 0)

def resetUWrappers (l : Layout) : List Lir.Func :=
  l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkResetUWrapper l.decProc lay (lay.cls?.getD 0)

def reuseWrappers (l : Layout) : List Lir.Func :=
  l.ctors.zipIdx.map fun (c, i) =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkReuseWrapper (l.allocProc i) lay (lay.cls?.getD 0)

def reuseUWrappers (l : Layout) : List Lir.Func :=
  l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkReuseUWrapper lay (lay.cls?.getD 0)

def reuseProcs (l : Layout) : List Lir.Func :=
  [Rt.Rc.Gen.isUnique] ++ resetWrappers l ++ resetUWrappers l ++ reuseWrappers l ++ reuseUWrappers l

def rawProgram (l : Layout) (funcs : List Lir.Func) (main : Nat) : Lir.Program :=
  { funcs := (funcs ++ wrappers l ++ procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++ reuseProcs l).toArray
    main }

end IxCC.Cfg.Rc.Native.Spec
