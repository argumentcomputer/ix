import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.NatLower

/-! # Unified RC Arbitrary-Precision `Nat` Lowering (`IxCC.Cfg.Rc.ArrayNatLower`)

Lowers checked `Cfg.Rc.Program`s to `Lir.Program` on the unified counted heap (`Gen.decArr` +
`Rt.Rc.Array.Ops` + `Rt.Rc.Array.Wrappers`) with arbitrary-precision `Nat` slow-path entries
`E : NatLower.Entries` (`Rt.BigNat.BigNatProcs`):

* keeps `ArrayNative.lower`, `ArrayPublic.lower`, `Native.lower`, `Public.lower`, and
  `NatLower.lower` completely unchanged;
* wires `Rt.Lower.Tables.natSlow := NatLower.slowOf E` (for the 14 inline `Nat` primitives) and
  places `Rt.Procs.natPowBig E.pow` / `Rt.Procs.natGcdBig E.gcd` at `l.init + 1` / `l.init + 2`
  (identical function IDs to `ArrayNative.rawProgram`);
* enforces the fail-closed `NatLower.noSuccProj consumed` gate (O9: no `Nat.succ` projection on
  natural limb cells);
* appends `Public.dropWrapper l.decProc` (calling unified `Gen.decArr`) in `lowerPublic`.

Note: `lower` / `lowerPublic` produce the lowered program referencing slow-path function IDs in
`E` (matching `NatLower.lower`). In the linked pipeline (lane N3), the library unit's functions
live in the same `P` (so `E` points into `0 .. P.base.size - 1`) or are linked into the surrounding
`Lir.Program` satisfying `SlowEntriesRc`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayNatLower

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Public
open IxCC.Rt.Rc.Array

/-- Unsplit lowered `Lir.Program` for the unified arbitrary-precision `Nat` RC route.
Identical layout indices to `ArrayNative.rawProgram`, with `Rt.Procs.natPowBig E.pow` at
`l.init + 1` and `Rt.Procs.natGcdBig E.gcd` at `l.init + 2`. -/
def rawProgram (l : Layout) (E : NatLower.Entries) (funcs : List Lir.Func) (main : Nat)
    (ll : ListLayout := {}) : Lir.Program :=
  { funcs := (funcs ++ ArrayNative.wrappers l ++ ArrayNative.procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPowBig E.pow, Rt.Procs.natGcdBig E.gcd] ++
      ArrayNative.arrayProcs l ll).toArray
    main }

/-- Lower a checked `Cfg.Rc.Program` on the unified arbitrary-precision `Nat` RC route with
slow-path library entries `E : NatLower.Entries`. -/
def lower (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (E : NatLower.Entries)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : ListLayout := {}) : Except String Rt.Lowered := do
  unless checkScopedProgram F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
  unless P.raw.vars.toList.isEmpty && P.raw.rets.isEmpty do
    throw "unified BigNat RC lowering requires tagged registers (empty raw layout)"
  unless !P.base.ctors.any (·.key == .arr) do
    throw "constructor table must not contain the reserved array key"
  unless P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr do
    throw "known Nat constructors must not use the reserved array key"
  unless ll.ok do
    throw "list layout tags exceed physical header"
  (Rt.checkSwitches P.base).mapError (·.render)
  let some main := P.base.exports.head? | throw "no exports"
  let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  unless l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) do
    throw "constructor table has a layout the counted heap does not allocate"
  let pairs ← ArrayNative.consumeAll P
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  unless NatLower.noSuccProj consumed do
    throw "a Nat successor projection on the arbitrary-precision route (the front end peels with natPred)"
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let tables : Rt.Lower.Tables :=
    NatLower.tablesWith (some E)
      { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 }
  let funcs ← (Rt.Lower.functions tables consumed roots (List.range P.base.size)).mapError
    Rt.Error.render
  let program : Lir.Program := (rawProgram l E funcs main ll).splitCriticalEdges
  program.check
  return {
    program
    init := l.init
    natPow := l.init + 1
    natGcd := l.init + 2
    roots }

/-- Public lowering on the unified arbitrary-precision `Nat` RC route: appends `cx_drop` calling
unified `Gen.decArr`. -/
def lowerPublic (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (E : NatLower.Entries)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : ListLayout := {}) : Except String Public.Lowered := do
  let original ← lower config F bodies P E borrows uniqs ll
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

/-- Whether a `Fir.Rhs` is a non-`Nat` primitive (an array or fixed-width word primitive). -/
def rhsHasNonNatPrim : Fir.Rhs → Bool
  | .prim (.arr _) _ => true
  | .prim (.word _ _) _ => true
  | _ => false

mutual
/-- Whether a `Fir.Code` term contains any non-`Nat` primitive (`Lam.Prim.arr` or
`Lam.Prim.word`). Array index untagging for big `Nat`s (`Wrappers.lean`) and word ops on big
`Nat`s (O14, EP1 L5) are tracked as separate seams. -/
def codeHasNonNatPrim : Fir.Code → Bool
  | .bind _ rhs k => rhsHasNonNatPrim rhs || codeHasNonNatPrim k
  | .jp _ _ _ b k => codeHasNonNatPrim b || codeHasNonNatPrim k
  | .case _ alts d => altsHaveNonNatPrim alts || optHasNonNatPrim d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHaveNonNatPrim : List Fir.Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeHasNonNatPrim b || altsHaveNonNatPrim rest

def optHasNonNatPrim : Option Fir.Code → Bool
  | none => false
  | some c => codeHasNonNatPrim c
end

/-- Whether any function in `F` contains a non-`Nat` primitive (`Lam.Prim.arr` or
`Lam.Prim.word`). -/
def progHasNonNatPrim (F : Fir.Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => codeHasNonNatPrim fd.body
    | none => false

end IxCC.Cfg.Rc.ArrayNatLower
