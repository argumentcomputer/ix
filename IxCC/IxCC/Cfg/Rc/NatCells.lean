import IxCC.Cfg.Rc.ArrayInline
import IxCC.Rt.NatCells.LowerRaw

/-! # The RC array lowering with naturals' leaf cells (`IxCC.Cfg.Rc.NatCells`)

Staging twins of `ArrayInline.lowerNative` and `lowerPublic` for the big-`Nat` switch `natCells`
(design `plans/onerc/design.md` §10.2.4): the array consumption runs with `natCells := true` and
every function lowers once through `Rt.NatCells` (tag tests, slow edges) over `cellsLayout`: only
registers and returns whose certificate bounds them below their width stay raw.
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

/-! ## The library's own `Nat` arithmetic

The slow edge of a program's `Nat` primitive calls the primitive's library entry
(`IxCC.BigNat.NatEntry.<op>`, a root of the program). The library's own functions take no slow
edge: lowered with `Rt.NatCells.NatSlow.library`, each of their `Nat` overflows is the resource
stop `.heap`. Three checks, all by function, keep this sound and keep that stop to operands that
cannot be in memory:
* `librarySharing`: no function is reached both from the entries and from the program's other
  roots, so no function of the program is lowered as the library's;
* `libraryWordRefusal`: no library function applies a growing `Nat` operation (`growing`) to a
  limb read as a natural (`UInt64.toNat`) unless the certified shape of the result is below
  `2^64`. A limb's natural is below `2^64` but not below `2^63`, so such arithmetic would stop
  for ordinary operands; the library computes it with the word-only limb primitives of
  `IxCC.BigNat.LimbOps` instead. What is left is index arithmetic (sizes, positions, bit counts
  and fuels), whose values are at most a limb count times 64 plus a constant;
* `libraryCellRefusal`: no library function applies a `Nat` primitive that is lowered tagged to
  an operand that may be a limb cell: a word not bounded below `2^63` (a cell from `2^63` on,
  whether its register is tagged or a raw 64-bit one delivered tagged) or a literal from `2^63`
  on. Such a primitive, a comparison of two limbs included, would take its slow edge for ordinary
  operands; lowered raw (`rawLowered`) it is a plain machine operation. -/

/-- The functions reachable by calls from `roots`, the roots included (breadth first, one round
per call depth). -/
def reachFrom (F : Fir.Program) (roots : List Fir.FunId) : Src.NatSet :=
  go (F.size + 1) roots (Src.NatSet.ofList roots)
where
  go : Nat → List Fir.FunId → Src.NatSet → Src.NatSet
    | 0, _, seen => seen
    | _ + 1, [], seen => seen
    | fuel + 1, frontier, seen =>
      let next := frontier.foldl (init := (([] : List Fir.FunId), seen)) fun (acc, s) f =>
        match F.fun? f with
        | some fd => (Raw.calleesCode fd.body).foldl (init := (acc, s)) fun (acc, s) g =>
            if s.contains g then (acc, s) else (g :: acc, Src.NatSet.insert s g)
        | none => (acc, s)
      go fuel next.1 next.2

/-- A function's name in a refusal: its id and its key's constant. -/
def funLabel (F : Fir.Program) (f : Fir.FunId) : String :=
  match ((F.fun? f).map (·.key) : Option Key.GKey) with
  | some (.const c _) | some (.byName c _) | some (.recStar c _) => s!"f{f} (constant c{c})"
  | _ => s!"f{f}"

/-- The refusal of a function reached both from the library `lib` (reached from `entries`) and
from the program's other roots. -/
def librarySharing (F : Fir.Program) (lib : Src.NatSet) (entries : List Fir.FunId) :
    Option String :=
  let users := reachFrom F (F.exports.filter fun f => !entries.contains f)
  ((users.toList.map (·.1)).find? lib.contains).map fun f =>
    s!"natRep.librarySharing: {funLabel F f} is reached both from the program and from the Nat library"

/-- The variables of each library function that hold a limb read as a natural. -/
abbrev Taint := Src.NatMap Src.NatSet

def Taint.has (t : Taint) (f : Fir.FunId) : Fir.Arg → Bool
  | .var x => (t.getD f .leaf).contains x
  | _ => false

def Taint.add (t : Taint) (f : Fir.FunId) (x : Fir.Var) : Taint :=
  t.insert f (Src.NatSet.insert (t.getD f .leaf) x)

def Taint.count (t : Taint) : Nat :=
  t.toList.foldl (fun n e => n + e.2.size) 0

/-- Arguments `as` of `f` passed to parameters `ps` of `g`. -/
def taintArgs (t : Taint) (f g : Fir.FunId) (ps : List Fir.Var) (as : List Fir.Arg) : Taint :=
  (ps.zip as).foldl (fun t (p, a) => if t.has f a then t.add g p else t) t

def taintCall (F : Fir.Program) (t : Taint) (f g : Fir.FunId) (as : List Fir.Arg) : Taint :=
  match F.fun? g with
  | some gd => taintArgs t f g (gd.params.map (·.1)) as
  | none => t

def taintRhs (F : Fir.Program) (f : Fir.FunId) (t : Taint) (x : Fir.Var) : Fir.Rhs → Taint
  | .prim (.word _ .toNat) _ => t.add f x
  | .arg a => if t.has f a then t.add f x else t
  | .call g as => taintCall F t f g as
  | _ => t

mutual
/-- One forward pass of the taint over a body of `f`: a `UInt64.toNat` result, its copies, and
the join-point and callee parameters it is passed to (`jps`: the join points in scope). -/
def taintCode (F : Fir.Program) (f : Fir.FunId) (jps : List (Fir.JoinId × List Fir.Var)) :
    Taint → Fir.Code → Taint
  | t, .bind x rhs k => taintCode F f jps (taintRhs F f t x rhs) k
  | t, .jp j ps _ b k =>
    taintCode F f ((j, ps) :: jps) (taintCode F f ((j, ps) :: jps) t b) k
  | t, .jmp j as =>
    match jps.lookup j with
    | some ps => taintArgs t f f ps as
    | none => t
  | t, .case _ alts d => taintOpt F f jps (taintAlts F f jps t alts) d
  | t, .tcall g as => taintCall F t f g as
  | t, .ret _ => t
  | t, .trap => t
def taintAlts (F : Fir.Program) (f : Fir.FunId) (jps : List (Fir.JoinId × List Fir.Var)) :
    Taint → List Fir.Alt → Taint
  | t, [] => t
  | t, .mk _ b :: rest => taintAlts F f jps (taintCode F f jps t b) rest
def taintOpt (F : Fir.Program) (f : Fir.FunId) (jps : List (Fir.JoinId × List Fir.Var)) :
    Taint → Option Fir.Code → Taint
  | t, none => t
  | t, some c => taintCode F f jps t c
end

/-- The taint of the library functions `lib`, to its fixed point (each pass that changes it adds
a variable, so the number of variables bounds the passes). -/
def libraryTaint (F : Fir.Program) (lib : List Fir.FunId) : Taint :=
  go (lib.foldl (fun n f => n + ((F.fun? f).map (·.vars)).getD 0) 1) .leaf
where
  go : Nat → Taint → Taint
    | 0, t => t
    | fuel + 1, t =>
      let t' := lib.foldl (init := t) fun t f =>
        match F.fun? f with
        | some fd => taintCode F f [] t fd.body
        | none => t
      if t'.count == t.count then t' else go fuel t'

/-- The `Nat` operations whose result can exceed both operands. -/
def growing : Lam.Prim → Bool
  | .natAdd | .natMul | .natPow | .natShl => true
  | _ => false

mutual
/-- The first binding of a body of `f` that `libraryWordRefusal` refuses. -/
def wordRefusedCode (fs : Fir.Shape.FunShapes) (t : Taint) (f : Fir.FunId) :
    Fir.Code → Option (Fir.Var × Lam.Prim)
  | .bind x (.prim op as) k =>
    if growing op && as.any (t.has f) && !(fs.var x).le (.natLt (2 ^ 64)) then some (x, op)
    else wordRefusedCode fs t f k
  | .bind _ _ k => wordRefusedCode fs t f k
  | .jp _ _ _ b k => (wordRefusedCode fs t f b).orElse fun _ => wordRefusedCode fs t f k
  | .case _ alts d => (wordRefusedAlts fs t f alts).orElse fun _ => wordRefusedOpt fs t f d
  | .jmp .. | .ret _ | .tcall .. | .trap => none
def wordRefusedAlts (fs : Fir.Shape.FunShapes) (t : Taint) (f : Fir.FunId) :
    List Fir.Alt → Option (Fir.Var × Lam.Prim)
  | [] => none
  | .mk _ b :: rest => (wordRefusedCode fs t f b).orElse fun _ => wordRefusedAlts fs t f rest
def wordRefusedOpt (fs : Fir.Shape.FunShapes) (t : Taint) (f : Fir.FunId) :
    Option Fir.Code → Option (Fir.Var × Lam.Prim)
  | none => none
  | some c => wordRefusedCode fs t f c
end

/-- The refusal of a library function that computes a growing `Nat` operation on a limb read as
a natural, with a result the certificate `cert` does not bound below `2^64`. -/
def libraryWordRefusal (F : Fir.Program) (cert : Fir.Shape.ShapeCert) (lib : List Fir.FunId) :
    Option String :=
  let t := libraryTaint F lib
  lib.findSome? fun f => (F.fun? f).bind fun fd =>
    (wordRefusedCode (cert.fn f) t f fd.body).map fun (x, op) =>
      s!"natRep.libraryOverflow: {funLabel F f}: x{x} := {op.name} of a limb read as a natural \
        (UInt64.toNat), with a result not bounded below 2^64"

/-- Whether operand `a` of a `Nat` primitive in `f` is a raw register of the layout `L`. -/
def rawOperand (L : Raw.ArrLayout) (f : Fir.FunId) : Fir.Arg → Bool
  | .var y => ((L.vars.getD f .leaf).get? y).isSome
  | _ => false

/-- The certified shape of each register of `fd`, the function `f`: its parameters and variables,
and its join points' parameters by position (`FunShapes.var` lists no join parameter). -/
def regShapes (L : Raw.ArrLayout) (f : Fir.FunId) (fd : Fir.Fun) : Src.NatMap IxCC.Shape.Shape :=
  let fs := L.cert.fn f
  (Raw.joinParams fd.body).foldl (init := fs.vars) fun m (j, xs) =>
    (xs.zip (fs.join j)).foldl (init := m) fun m (x, σ) => m.insert x σ

/-- Whether an operand, passed tagged, may be a limb cell: a register whose certified shape (in
`shapes`) is a word's range, below `2^64` but not below `2^63` (tagged, its value is a cell from
`2^63` on; raw at width 64, `checked64Cells` puts it in one), or a literal from `2^63` on. -/
def cellOperand (shapes : Src.NatMap IxCC.Shape.Shape) : Fir.Arg → Bool
  | .var y =>
    let σ := shapes.getD y .any
    σ.le (.natLt (2 ^ 64)) && !σ.le (.natLt (2 ^ 63))
  | .lit (.nat n) => 2 ^ 63 ≤ n
  | _ => false

/-- Whether `Rt.NatCells.instrRaw` lowers `x := op as` of `f` as a raw machine operation: a
comparison of two operands one of which is a raw register, or a `Nat.*` operation of
`isNatRaw64` into a raw register. Its operands are then raw words (`toRaw`: a one-limb cell gives
its limb), and no cell reaches it. -/
def rawLowered (L : Raw.ArrLayout) (f : Fir.FunId) (x : Fir.Var) (op : Lam.Prim)
    (as : List Fir.Arg) : Bool :=
  match Rt.Lower.compareOf op, as with
  | some _, [a, b] => rawOperand L f a || rawOperand L f b
  | _, _ => ((L.vars.getD f .leaf).get? x).isSome && Rt.LowerRaw.isNatRaw64 op as

/-- Whether the `Nat` primitive `x := op as` of `f` may meet a limb cell: lowered tagged
(`rawLowered` fails) with an operand that may be a cell (`cellOperand`). In a library function
such a primitive's slow edge is a stop. -/
def cellRefused (L : Raw.ArrLayout) (shapes : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId)
    (x : Fir.Var) (op : Lam.Prim) (as : List Fir.Arg) : Bool :=
  Rt.NatCells.natPrims.contains op && !rawLowered L f x op as && as.any (cellOperand shapes)

mutual
/-- The first binding of a body of `f` (register shapes `S`) that `libraryCellRefusal` refuses. -/
def cellRefusedCode (L : Raw.ArrLayout) (S : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId) :
    Fir.Code → Option (Fir.Var × Lam.Prim)
  | .bind x (.prim op as) k =>
    if cellRefused L S f x op as then some (x, op) else cellRefusedCode L S f k
  | .bind _ _ k => cellRefusedCode L S f k
  | .jp _ _ _ b k => (cellRefusedCode L S f b).orElse fun _ => cellRefusedCode L S f k
  | .case _ alts d => (cellRefusedAlts L S f alts).orElse fun _ => cellRefusedOpt L S f d
  | .jmp .. | .ret _ | .tcall .. | .trap => none
def cellRefusedAlts (L : Raw.ArrLayout) (S : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId) :
    List Fir.Alt → Option (Fir.Var × Lam.Prim)
  | [] => none
  | .mk _ b :: rest => (cellRefusedCode L S f b).orElse fun _ => cellRefusedAlts L S f rest
def cellRefusedOpt (L : Raw.ArrLayout) (S : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId) :
    Option Fir.Code → Option (Fir.Var × Lam.Prim)
  | none => none
  | some c => cellRefusedCode L S f c
end

/-- The refusal of a library function with a `Nat` primitive that may meet a limb cell
(`cellRefused`) under the cells layout `L`. Such a primitive would take its slow edge, the stop
`.heap`, on ordinary operands. -/
def libraryCellRefusal (F : Fir.Program) (L : Raw.ArrLayout) (lib : List Fir.FunId) :
    Option String :=
  lib.findSome? fun f => (F.fun? f).bind fun fd =>
    (cellRefusedCode L (regShapes L f fd) f fd.body).map fun (x, op) =>
      s!"natRep.libraryOverflow: {funLabel F f}: x{x} := {op.name} lowered tagged on an operand \
        that may be a limb cell (a word not bounded below 2^63, or a literal from 2^63 on)"

/-- `ArrayInline.lowerNative` with cells. -/
def lowerNative (config : Rt.Config) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (ll : Rt.Rc.Array.ListLayout := {})
    (slow : Rt.NatCells.NatSlow := {}) : Except String Rt.Lowered := do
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
    throw (Raw.arrLayoutRefusal F arrL)
  let entries := Rt.NatCells.natPrims.filterMap slow.entry
  let lib := reachFrom F entries
  if !entries.isEmpty then
    if let some why := librarySharing F lib entries then throw why
    if let some why := libraryWordRefusal F arrL.cert (lib.toList.map (·.1)) then throw why
    if let some why := libraryCellRefusal F (cellsLayout arrL) (lib.toList.map (·.1)) then
      throw why
  let slow := { slow with library := lib.contains }
  let uniqSets :=
    DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs)
  let pairs ← consumeAll P arrL uniqSets true true
  let consumed : Cfg.Program := { P.base with funs := Src.NatMap.ofList pairs }
  let named := P.base.exports.zipIdx.map fun (f, i) =>
    (f, Rt.Lower.symbolOf ((config.names[i]?).getD s!"root{i}"))
  let roots := named.map fun (f, symbol) => (f, (named.lookup f).getD symbol)
  let RG := cellTables l (cellsLayout arrL) consumed slow
  for op in Rt.NatCells.natPrims do
    if let some g := slow.entry op then
      unless (RG.paramWidths g 0).all (·.isNone) && (RG.retWidth g).isNone do
        throw s!"the library entry f{g} of a Nat primitive has a raw parameter or result"
  let funcs ← (Rt.NatCells.functions RG consumed roots (List.range P.base.size)).mapError
    Rt.Error.render
  let program : Lir.Program := (finishProgram l (rawProgram l funcs main ll)).splitCriticalEdges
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
    (slow : Rt.NatCells.NatSlow := {}) :
    Except String Public.Lowered := do
  let original ← lowerNative config F bodies P borrows uniqs ll slow
  let layout : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let drop := original.program.funcs.size
  let program : Lir.Program :=
    { original.program with funcs := original.program.funcs.push (Public.dropWrapper layout.decProc) }
  program.check
  return { runtime := { original with program }, drop }

end IxCC.Cfg.Rc.NatCells
