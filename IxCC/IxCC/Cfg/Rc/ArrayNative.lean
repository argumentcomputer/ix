import IxCC.Cfg.Rc.Check
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.Layout
import IxCC.Rt.Lower
import IxCC.Rt.Switches
import IxCC.Rt.Rc.Array.Wrappers
import IxCC.Lir.WellFormed

/-! # Certified RC Array Lowering (`IxCC.Cfg.Rc.ArrayNative`)

Lowers checked `Cfg.Rc.Program`s containing array primitives (`Lam.Prim.arr op`) to `Lir.Program`
over the unified counted heap (`Gen.decArr` + `Rt.Rc.Array.Ops` + `Rt.Rc.Array.Wrappers`), while
keeping the existing array-free `Cfg.Rc.Native.lower` completely unchanged for 100% byte-identity.

Explicit, fail-closed admission gates:
* `checkScopedProgram F bodies P borrows uniqs = true`
* `Rt.checkSwitches P.base = .ok ()`
* `P.raw.vars.isEmpty && P.raw.rets.isEmpty` (all registers tagged on the certified RC array route)
* `!P.base.ctors.any (·.key == .arr)` (the reserved array constructor key is never a user ctor)
* `ll.ok = true` (the configured `List` constructor tags fit in the physical header)
* No reset/reuse markers (`!isReuseOp`)
* All 12 `Src.ArrOp`s (`empty`, `replicate`, `size`, `get`, `set`, `push`, `pop`, `append`,
  `extract`, `copySlice`, `ofList`, `toList`) with exact arity checking. -/

set_option autoImplicit false

namespace IxCC.Fir

mutual
/-- Whether a `Fir.Code` term contains any array primitive (`Lam.Prim.arr`). -/
def Code.hasArrPrim : Code → Bool
  | .bind _ rhs k => rhs.isArrPrim || k.hasArrPrim
  | .jp _ _ _ b k => b.hasArrPrim || k.hasArrPrim
  | .case _ alts d => altsHaveArrPrim alts || optHasArrPrim d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHaveArrPrim : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => b.hasArrPrim || altsHaveArrPrim rest

def optHasArrPrim : Option Code → Bool
  | none => false
  | some c => c.hasArrPrim
end

/-- Whether any function in `F` contains an array primitive (`Lam.Prim.arr`). -/
def Program.hasArrPrim (F : Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => fd.body.hasArrPrim
    | none => false

/-- Whether a `Fir.Rhs` is a `toList` array primitive. -/
def Rhs.isToListPrim : Rhs → Bool
  | .prim (.arr .toList) _ => true
  | _ => false

mutual
/-- Whether a `Fir.Code` term contains a `toList` array primitive (`Lam.Prim.arr .toList`). -/
def Code.hasToList : Code → Bool
  | .bind _ rhs k => rhs.isToListPrim || k.hasToList
  | .jp _ _ _ b k => b.hasToList || k.hasToList
  | .case _ alts d => altsHaveToList alts || optHasToList d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHaveToList : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => b.hasToList || altsHaveToList rest

def optHasToList : Option Code → Bool
  | none => false
  | some c => c.hasToList
end

/-- Whether any function in `F` contains a `toList` array primitive (`Lam.Prim.arr .toList`). -/
def Program.hasToList (F : Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => fd.body.hasToList
    | none => false

end IxCC.Fir

namespace IxCC.Cfg.Rc.ArrayNative

open IxCC.Cfg.Rc.Native
open IxCC.Rt.Rc.Array

/-- Base `FunId` where the 15 `Ops` procedures and 12 array wrappers start in the lowered
`Lir.Program` (immediately after `[cxInit, natPow, natGcd]`). -/
def arrBase (l : Layout) : Nat := l.init + 3

/-- The `Ops.Fns` table pointing into the lowered `Lir.Program` for layout `l`. -/
def opsFns (l : Layout) : Ops.Fns where
  inc := l.incProc
  dec := l.decProc
  classFor := arrBase l + 0
  classWords := arrBase l + 1
  alloc := arrBase l + 2
  copy := arrBase l + 3
  incs := arrBase l + 4

/-- The `ArrWrapperFns` table pointing into the lowered `Lir.Program` for layout `l`. -/
def wrapperFns (l : Layout) : ArrWrapperFns where
  ops := opsFns l
  size := arrBase l + 5
  get := arrBase l + 6
  set := arrBase l + 7
  push := arrBase l + 8
  pop := arrBase l + 9
  extract := arrBase l + 10
  copySlice := arrBase l + 11
  ofList := arrBase l + 12
  consCell := arrBase l + 13
  toList := arrBase l + 14

/-- `FunId` of the wrapper for array operation `op` (indexed by `arrOpIndex`). -/
def arrOpWrapperId (l : Layout) (idx : Nat) : Nat := arrBase l + 15 + idx

/-- The `.packed .w8` `Ops.Fns` table pointing into the lowered `Lir.Program` for layout `l`. -/
def u8OpsFns (l : Layout) : Ops.Fns where
  inc := l.incProc
  dec := l.decProc
  classFor := arrBase l + 0
  classWords := arrBase l + 1
  alloc := arrBase l + 27
  copy := arrBase l + 28
  incs := arrBase l + 4

/-- The `.packed .w8` `PackedKindFns` table pointing into the lowered `Lir.Program`. -/
def u8KindFns (l : Layout) : PackedKindFns where
  ops := u8OpsFns l
  get := arrBase l + 29
  set := arrBase l + 30
  push := arrBase l + 31
  pop := arrBase l + 32
  extract := arrBase l + 33
  copySlice := arrBase l + 34
  ofList := arrBase l + 35
  toList := arrBase l + 36

/-- The `.packed .w32` `Ops.Fns` table pointing into the lowered `Lir.Program` for layout `l`. -/
def u32OpsFns (l : Layout) : Ops.Fns where
  inc := l.incProc
  dec := l.decProc
  classFor := arrBase l + 0
  classWords := arrBase l + 1
  alloc := arrBase l + 37
  copy := arrBase l + 38
  incs := arrBase l + 4

/-- The `.packed .w32` `PackedKindFns` table pointing into the lowered `Lir.Program`. -/
def u32KindFns (l : Layout) : PackedKindFns where
  ops := u32OpsFns l
  get := arrBase l + 39
  set := arrBase l + 40
  push := arrBase l + 41
  pop := arrBase l + 42
  extract := arrBase l + 43
  copySlice := arrBase l + 44
  ofList := arrBase l + 45
  toList := arrBase l + 46

/-- Full adaptive packed + boxed `ArrAdaptiveFns` table pointing into the lowered `Lir.Program`. -/
def adaptiveFns (l : Layout) : ArrAdaptiveFns where
  boxed := wrapperFns l
  u8 := u8KindFns l
  u32 := u32KindFns l
  widenU8ToU32 := arrBase l + 47
  widenU8ToBoxed := arrBase l + 48
  widenU32ToBoxed := arrBase l + 49
  promoteU8ToU32 := arrBase l + 50
  promoteU8ToBoxed := arrBase l + 51
  promoteU32ToBoxed := arrBase l + 52
  copySliceU8U32 := arrBase l + 53
  copySliceU8Boxed := arrBase l + 54
  copySliceU32U8 := arrBase l + 55
  copySliceU32Boxed := arrBase l + 56
  copySliceBoxedU8 := arrBase l + 57
  copySliceBoxedU32 := arrBase l + 58
  extractAny := arrBase l + 59
  copySliceAny := arrBase l + 60

/-- Consume one `Cfg.Rc` instruction on the certified RC array route:
* `inc1`/`dec` markers remain as reserved calls for `Rt.Lower`;
* reset/reuse markers are explicitly rejected;
* non-fieldless constructor allocations rewrite to `l.allocWrapper index`;
* supported array primitives rewrite to `l.arrOpWrapperId idx` (explicitly rejecting unsupported ops). -/
def consume (P : Program) (l : Layout) (i : Instr) : Except String Instr := do
  if reserved P.base.size i then
    match decode P.base.size i with
    | some (_, .inc _ 1) | some (_, .dec _) => return i
    | _ => throw "certified RC array lowering accepts only well-formed inc1/dec markers"
  if isReuseOp P.base.size i then
    throw "certified RC array lowering does not admit reset/reuse markers"
  match i with
  | .bind x (.alloc c args kind) =>
    unless kind == .shared && c.fieldKinds.length == c.nobj &&
        c.fieldKinds.all (· == .shared) && args.length == c.arity &&
        Fir.CtorInfo.ofKey P.base.ctors c.key == some c do
      throw "allocation is not a table-bound shared constructor"
    if c.key == .arr then throw "reserved array constructor key cannot be allocated directly"
    if c.tag > Rt.maxTag then throw "constructor tag exceeds physical header"
    if P.base.known.natZero == some c.key || P.base.known.natSucc == some c.key then
      throw "Nat constructor allocation is not admitted"
    if c.fieldless then return i
    if args.contains (.var x) then throw "allocation overwrites an input field"
    if c.arity > Rt.maxFields then throw "constructor exceeds the counted heap's scanned fields"
    let some index := ctorIndex l c.key | throw "missing allocation wrapper"
    return .bind x (.fir (.call (l.allocWrapper index) args))
  | .bind x (.fir (.prim (.arr op) args)) =>
    let some idx := arrOpIndex op |
      throw s!"array primitive '{op.name}' is not supported on the certified RC array route"
    unless args.length == op.arity do
      throw s!"array primitive '{op.name}' arity mismatch"
    return .bind x (.fir (.call (arrOpWrapperId l idx) args))
  | _ => return i

def consumeFunction (P : Program) (l : Layout) (fd : Cfg.Fun) : Except String Cfg.Fun := do
  let blocks ← fd.blocks.mapM fun b => do
    let body ← b.body.mapM (consume P l)
    pure { b with body }
  return { fd with blocks }

def consumeAll (P : Program) : Except String (List (Nat × Cfg.Fun)) :=
  let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  (List.range P.base.size).mapM fun f => do
    let some fd := P.base.fun? f | throw "missing admitted source function"
    let lowered ← consumeFunction P l fd
    pure (f, lowered)

/-- Runtime wrapper list (`incWrapper`, `decWrapper`, `allocWrapper 0..k-1`). -/
def wrappers (l : Layout) : List Lir.Func :=
  [incrementWrapper l.incProc, decrementWrapper l.decProc] ++
    l.ctors.zipIdx.map (fun (c, i) => allocationWrapper (l.allocProc i) c.arity)

/-- Core RC runtime procedures using unified `Gen.decArr` at `l.decProc`. -/
def procedures (l : Layout) : List Lir.Func :=
  [Rt.Rc.Procs.inc, Rt.Rc.Gen.decArr] ++
    l.ctors.map (fun c => Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))

/-- Array runtime procedures (15 boxed `Ops` + 12 adaptive tagged-ABI wrappers + 25 packed/promotion procs). -/
def arrayProcs (l : Layout) (ll : ListLayout := {}) : List Lir.Func :=
  arrBaseProcs (opsFns l) (arrBase l + 13) ll ++
  arrWrapperFuncsAdaptive (adaptiveFns l) ll ++
  arrExtraProcsAdaptive (adaptiveFns l) ll

/-- Unsplit lowered `Lir.Program` for the certified RC array route. -/
def rawProgram (l : Layout) (funcs : List Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    Lir.Program :=
  { funcs := (funcs ++ wrappers l ++ procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++ arrayProcs l ll).toArray
    main }

/-- Check that the pinned `List` constructors (`known.listNil` / `known.listCons`) resolve to
a 0-arity `nil` constructor and a 2-object-field shared `cons` constructor whose tags match `ll`
and which do not collide with `.arr` or `Nat` keys. -/
def listLayoutMatches (ctors : List Lam.CtorInfo) (known : Lam.Known) (ll : ListLayout) : Bool :=
  match Fir.listCtors ctors known with
  | some (nilC, consC) =>
    nilC.key != .arr && consC.key != .arr &&
    nilC.nobj == 0 && nilC.nscalar == 0 && nilC.tag == ll.nilTag &&
    consC.nobj == 2 && consC.nscalar == 0 && consC.tag == ll.consTag &&
    consC.fieldKinds == [.shared, .shared] &&
    known.natZero != some nilC.key && known.natSucc != some nilC.key &&
    known.natZero != some consC.key && known.natSucc != some consC.key
  | none => false

/-- Lower a checked `Cfg.Rc.Program` (potentially containing any of the 12 `Src.ArrOp`s) to a
checked `Rt.Lowered` program using unified `Gen.decArr` and the verified `Rt.Rc.Array.Ops`
procedures. -/
def lower (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : ListLayout := {}) : Except String Rt.Lowered := do
  unless checkScopedProgram F bodies P borrows uniqs do
    throw "unchecked RC Cfg candidate"
  unless P.raw.vars.toList.isEmpty && P.raw.rets.isEmpty do
    throw "certified RC array lowering requires tagged registers (empty raw layout)"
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
  let pairs ← consumeAll P
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let tables : Rt.Lower.Tables :=
    { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 }
  let funcs ← (Rt.Lower.functions tables consumed roots (List.range P.base.size)).mapError
    Rt.Error.render
  let program : Lir.Program := (rawProgram l funcs main ll).splitCriticalEdges
  program.check
  return {
    program
    init := l.init
    natPow := l.init + 1
    natGcd := l.init + 2
    roots }

end IxCC.Cfg.Rc.ArrayNative
