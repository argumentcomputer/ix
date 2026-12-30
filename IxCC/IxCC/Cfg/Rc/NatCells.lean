import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.WordDefs
import IxCC.Rt.NatCells.LowerRaw
import IxCC.Fir.Descent
import IxCC.Src.NatMapInv

/-! # The RC array lowering's cell parts (`IxCC.Cfg.Rc.NatCells`)

What `ArrayInline.lowerNative` uses under `natCells := true`: the layout `cellsLayout`, in which
only registers and returns whose certificate bounds them below their width stay raw, the 64-bit
ones only below `2^63` or when word-defined; the tables
`cellTables` over it; the static refusals of the `Nat` library (`libraryRefusal`); the refusal of
a big literal at a tagged position (`bigLitRefusal`); and
`lowerFunctions`, which lowers every function once through `Rt.NatCells` (tag tests, slow
edges). Nothing is proved about the lowering under `natCells := true` yet. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative

/-- Whether a raw register or return of width `w`, certified shape `σ`, stays raw with cells: `σ`
is bounded by the width (a raw slot cannot hold a cell, which an unbounded natural may need, so
`natRaw64`'s overflow-checked form is never reached), and at 64 bits `σ` is below `2^63` or the
register is word-defined (`word`). Any other natural from `2^63` on is a counted cell, which only
a tagged register holds; a word-defined one holds a literal and never reaches a tagged position
(`wordBoxingRefusal`: the producer coerces such a use by `UInt64.toNat`). -/
def keepsRaw (w : Src.Width) (σ : IxCC.Shape.Shape) (word : Bool) : Bool :=
  σ.le (.natLt w.size) && (w != .w64 || σ.le (.natLt (2 ^ 63)) || word)

/-- The raw layout with cells over the word-defined registers `W`: the registers and returns of
`L` that `keepsRaw` keeps. -/
def cellsLayout (W : WordDefs.WordDefs) (L : Raw.ArrLayout) : Raw.ArrLayout :=
  { L with
    vars := Src.NatMap.ofList (L.vars.toList.map fun (f, m) =>
      (f, Src.NatMap.ofList (m.toList.filter fun (x, w) =>
        keepsRaw w ((L.cert.fn f).var x) (W.mem f x))))
    rets := Src.NatMap.ofList (L.rets.toList.filter fun (f, w) =>
      keepsRaw w (L.cert.fn f).ret (W.ret f)) }


/-- The cell tables of a consumed program: `ArrayNative.rawTables` over `cellsLayout`, the slow
entries `slow`, the tagged registers each function knows to be immediates, the registers of each
function certified below `2^64` (`bounded`) and below `2^63` (`bounded63`), and the `.packed .w64`
allocator leaf cells come from. -/
def cellTables (l : Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program)
    (slow : Rt.NatCells.NatSlow) (bounded : Src.NatMap Src.NatSet)
    (bounded63 : Src.NatMap Src.NatSet := .leaf) : Rt.NatCells.CellTables :=
  let R := rawTables l L consumed
  let sizeId := some (ArrayNative.arrOpWrapperId l 2)
  let imm : Src.NatMap Src.NatSet := Src.NatMap.ofList (consumed.funs.toList.map fun (f, fd) =>
    (f, Rt.NatCells.immVarsOf (R.varWidth f) fd sizeId))
  { R with
    slow
    immVar := (fun f x => (imm.getD f .leaf).contains x)
    leafAlloc := some (packedOpsFns l .w64).alloc
    below64 := fun f x => (bounded.getD f .leaf).contains x
    below63 := fun f x => (bounded63.getD f .leaf).contains x
    satParams := fun g => if g < l.sourceCount then [] else runtimeSatParams l g
    wrapSizeId := sizeId }

/-! ## The library's own `Nat` arithmetic

The slow edge of a program's `Nat` primitive calls the primitive's library entry
(`IxCC.NatEntry.<op>`, a root of the program). The library's own functions take no slow
edge: lowered with `Rt.NatCells.NatSlow.library`, each of their `Nat` overflows is the resource
stop `.heap`. Four checks, all by function, keep this sound and keep that stop to operands that
cannot be in memory:
* `librarySharing`: no function is reached both from the entries and from the program's other
  roots, so no function of the program is lowered as the library's;
* `libraryWordRefusal`: no library function applies a growing `Nat` operation (`growing`) to a
  limb read as a natural (`UInt64.toNat`) unless the certified shape of the result is below
  `2^64`. A limb's natural is below `2^64` but not below `2^63`, so such arithmetic would stop
  for ordinary operands; the library computes it with the word-only limb primitives of
  `IxCC.Nat.LimbOps` instead. What is left is index arithmetic (sizes, positions, bit counts
  and fuels), whose values are at most a limb count times 64 plus a constant;
* `libraryCellRefusal`: no library function applies a `Nat` primitive that is lowered tagged to
  an operand that may be a limb cell: a word not bounded below `2^63` (a cell from `2^63` on,
  whether its register is tagged or a raw 64-bit one delivered tagged) or a literal from `2^63`
  on. Such a primitive would take its slow edge for ordinary operands; lowered raw (`rawLowered`,
  which includes every comparison of operands below `2^64`) it is a plain machine operation;
* `libraryPrimRefusal`: no library function applies `natPow` or `natGcd`, whose runtime
  procedures stop with `natOverflow` from inside the procedure, where `libraryStops` does not
  rewrite it to `.heap`. -/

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

private def keyBase : Key.GKey → Key.GKey
  | .spec g _ | .worker g _ => keyBase g
  | g => g

/-- A function's name in a refusal: its id and its key's constant. -/
def funLabel (F : Fir.Program) (f : Fir.FunId) : String :=
  match ((F.fun? f).map (·.key) : Option Key.GKey) with
  | some k =>
    match keyBase k with
    | .const c _ | .byName c _ | .recStar c _ => s!"f{f} (constant c{c})"
    | _ => s!"f{f} ({reprStr k})"
  | none => s!"f{f}"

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

/-- The certified shape of each register of `fd`, the function `f`: its parameters and variables,
and its join points' parameters by position (`FunShapes.var` lists no join parameter). -/
def regShapes (L : Raw.ArrLayout) (f : Fir.FunId) (fd : Fir.Fun) : Src.NatMap IxCC.Shape.Shape :=
  let fs := L.cert.fn f
  (Raw.joinParams fd.body).foldl (init := fs.vars) fun m (j, xs) =>
    (xs.zip (fs.join j)).foldl (init := m) fun m (x, σ) => m.insert x σ

/-- Whether register `y` is certified below `2^64` in `shapes`. -/
def below64 (shapes : Src.NatMap IxCC.Shape.Shape) (y : Fir.Var) : Bool :=
  (shapes.getD y .any).le (.natLt (2 ^ 64))

/-- The registers of each function of `F` certified below `2^64` (`below64` of `regShapes`). -/
def boundedRegs (L : Raw.ArrLayout) (F : Fir.Program) : Src.NatMap Src.NatSet :=
  Src.NatMap.ofList (F.funs.toList.map fun (f, fd) =>
    let S := regShapes L f fd
    (f, Src.NatSet.ofList ((S.toList.filter fun (y, _) => below64 S y).map (·.1))))

/-- The registers of each function of `F` whose certified variable shape in `L.cert` is strictly
below `2^63` (hence always tagged immediates, never heap-allocated leaf cells). -/
def boundedRegs63 (L : Raw.ArrLayout) (F : Fir.Program) : Src.NatMap Src.NatSet :=
  Src.NatMap.ofList (F.funs.toList.map fun (f, _) =>
    let fs := L.cert.fn f
    (f, Src.NatSet.ofList ((fs.vars.toList.filter fun (y, _) =>
      (fs.var y).le (.natLt (2 ^ 63))).map (·.1))))

/-- Whether an operand, passed tagged, may be a limb cell: a register whose certified shape (in
`shapes`) is a word's range, below `2^64` but not below `2^63` (tagged, its value is a cell from
`2^63` on; raw at width 64 it is word-defined, and `UInt64.toNat` puts it in one), or a literal
from `2^63` on. -/
def cellOperand (shapes : Src.NatMap IxCC.Shape.Shape) : Fir.Arg → Bool
  | .var y =>
    let σ := shapes.getD y .any
    σ.le (.natLt (2 ^ 64)) && !σ.le (.natLt (2 ^ 63))
  | .lit (.nat n) => 2 ^ 63 ≤ n
  | _ => false

/-- Whether an operand of `f` may denote a natural from `2^64` on, read off the layout `L` and the
register shapes: a register that is not raw and not certified below `2^64`, or a literal from
`2^64` on. It holds of every operand `Rt.NatCells.CellTables.wideOperand` flags (which also
exempts the registers known to be immediates). -/
def wideArg (L : Raw.ArrLayout) (shapes : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId) :
    Fir.Arg → Bool
  | .var y => !((L.vars.getD f .leaf).get? y).isSome && !below64 shapes y
  | .lit (.nat n) => 2 ^ 64 ≤ n
  | _ => false

/-- Whether `Rt.NatCells.instrRaw` lowers `x := op as` of `f` (register shapes `shapes`) as a raw
machine operation: a comparison whose operands `Rt.NatCells.compareReadsRaw` reads raw, or a
`Nat.*` operation of `isNatRaw64` into a raw register with no operand that may be from `2^64` on
(`wideArg`; the lowering sends such a primitive through its tagged path). Its operands are then
raw words (`toRaw`: a one-limb cell gives its limb), and no cell reaches it. -/
def rawLowered (L : Raw.ArrLayout) (shapes : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId)
    (x : Fir.Var) (op : Lam.Prim) (as : List Fir.Arg) : Bool :=
  match Rt.Lower.compareOf op, as with
  | some _, [a, b] =>
    Rt.NatCells.compareReadsRaw (fun y => ((L.vars.getD f .leaf).get? y).isSome) (below64 shapes)
      a b
  | _, _ =>
    ((L.vars.getD f .leaf).get? x).isSome && Rt.LowerRaw.isNatRaw64 op as &&
      !as.any (wideArg L shapes f)

/-- Whether the `Nat` primitive `x := op as` of `f` may meet a limb cell: lowered tagged
(`rawLowered` fails), not folded at compile time (`Rt.NatCells.litFold`: all operands literals,
lowered to the result's immediate or counted leaf cell with no slow edge), with an operand that
may be a cell (`cellOperand`). In a library function such a primitive's slow edge is a stop. -/
def cellRefused (L : Raw.ArrLayout) (shapes : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId)
    (x : Fir.Var) (op : Lam.Prim) (as : List Fir.Arg) : Bool :=
  Rt.NatCells.natPrims.contains op && !rawLowered L shapes f x op as &&
    (Rt.NatCells.litFold op as).isNone && as.any (cellOperand shapes)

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

/-- Whether `op` lowers to a runtime procedure (`Procs.natPow`, `Procs.natGcd`) whose own
`natOverflow` stop is out of reach of `Rt.NatCells.libraryStops`, which rewrites only the stops in
a library function's own blocks, or `Array.toList`, whose packed-`w64` procedure stops with
`natOverflow` on an element from `2^63` on. -/
def procPrim : Lam.Prim → Bool
  | .natPow | .natGcd | .arr .toList => true
  | _ => false

mutual
/-- The first binding of a body that `libraryPrimRefusal` refuses: a `procPrim` primitive. -/
def primRefusedCode : Fir.Code → Option (Fir.Var × Lam.Prim)
  | .bind x (.prim op _) k => if procPrim op then some (x, op) else primRefusedCode k
  | .bind _ _ k => primRefusedCode k
  | .jp _ _ _ b k => (primRefusedCode b).orElse fun _ => primRefusedCode k
  | .case _ alts d => (primRefusedAlts alts).orElse fun _ => primRefusedOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => none
def primRefusedAlts : List Fir.Alt → Option (Fir.Var × Lam.Prim)
  | [] => none
  | .mk _ b :: rest => (primRefusedCode b).orElse fun _ => primRefusedAlts rest
def primRefusedOpt : Option Fir.Code → Option (Fir.Var × Lam.Prim)
  | none => none
  | some c => primRefusedCode c
end

/-- The refusal of a library function that applies `natPow` or `natGcd` (`procPrim`). Inside the
library the stop of such a primitive's procedure would stay a `natOverflow` stop, where every other
`Nat` overflow of the library is the resource stop `.heap`. -/
def libraryPrimRefusal (F : Fir.Program) (lib : List Fir.FunId) : Option String :=
  lib.findSome? fun f => (F.fun? f).bind fun fd =>
    (primRefusedCode fd.body).map fun (x, op) =>
      s!"natRep.libraryPrim: {funLabel F f}: x{x} := {op.name} in a library function"

/-- The static refusals of the library reached from the slow entries of `slow` under the verified
layout `arrL` and the word-defined registers `W`: `librarySharing`, `libraryWordRefusal`,
`libraryCellRefusal` (over `cellsLayout W arrL`), `libraryPrimRefusal`, in that order; none when
no primitive has an entry. -/
def libraryRefusal (F : Fir.Program) (arrL : Raw.ArrLayout) (W : WordDefs.WordDefs)
    (slow : Rt.NatCells.NatSlow) : Option String :=
  let entries := Rt.NatCells.natPrims.filterMap slow.entry
  let lib := reachFrom F entries
  if entries.isEmpty then none
  else (librarySharing F lib entries).orElse fun _ =>
    (libraryWordRefusal F arrL.cert (lib.toList.map (·.1))).orElse fun _ =>
      (libraryCellRefusal F (cellsLayout W arrL) (lib.toList.map (·.1))).orElse fun _ =>
        libraryPrimRefusal F (lib.toList.map (·.1))

/-! ## Word boxing

A word-defined register (`WordDefs`) holds a raw word whose source value is a literal below
`2^64`. Delivered to a tagged position, a word from `2^63` on would need a cell where the model
holds a literal, so no tagged position receives one: the producer coerces each such use by
`UInt64.toNat` (`NatCells.Box`), whose result the model places as a counted natural. -/

/-- The refusal of one instruction of `f` (`shapes`: its registers' certified shapes) under the
tables `R` of the cells layout `L` over `W`: a 64-bit word result bound tagged whose certified
shape is not below `2^63` (`natRep.wordTagged`; below `2^63` it is delivered as an immediate), or
a word-defined operand at a tagged position (`natRep.wordBoxing`; a call's operand past the
callee's parameter widths is at a tagged position). Literals, `UInt64.toNat`
results and the predecessor of a raw successor are exempt: the first are program literals, the
others naturals the source owns, delivered in counted cells. -/
def boxingRefusedInstr (R : Rt.LowerRaw.RawTables) (L : Raw.ArrLayout)
    (shapes : Src.NatMap IxCC.Shape.Shape) (W : WordDefs.WordDefs) (f : Fir.FunId) :
    Cfg.Instr → Option String
  | .bind x r =>
    let tagged := (R.varWidth f x).isNone
    let isW : Fir.Arg → Bool := fun
      | .var y => W.mem f y
      | _ => false
    let bad := fun (what : String) => some s!"natRep.wordBoxing: x{x}: {what}"
    match r with
    | .fir (.prim (.word w op) _) =>
      if WordDefs.wordResult op && op.resultWidth w == .w64 && tagged &&
          !(shapes.getD x .any).le (.natLt (2 ^ 63)) then
        some s!"natRep.wordTagged: x{x}: a 64-bit word result bound to a tagged register"
      else none
    | .fir (.arg a) => if tagged && isW a then bad "a copy of a word-defined register" else none
    | .alloc _ as _ =>
      if as.any isW then bad "a word-defined constructor argument" else none
    | .fir (.call g as) =>
      if as.zipIdx.any (fun (a, i) => ((R.paramWidths g 0).getD i none).isNone && isW a) then
        bad s!"a word-defined argument at a tagged parameter of f{g}"
      else if tagged && W.ret g then bad s!"the word result of f{g} bound tagged"
      else none
    | .fir (.prim op as) =>
      if Rt.NatCells.isNatPrim op && !rawLowered L shapes f x op as && as.any isW then
        bad s!"a word-defined operand of {op.name} lowered tagged"
      else none
    | _ => none

/-- The refusal of the terminator of a block of `fd`, the function `f`: an edge passing a
word-defined argument to a tagged parameter, a word-defined value returned tagged, or a tail call
passing one to a tagged parameter (or past the callee's parameter widths) or returning a word
result tagged. -/
def boxingRefusedTerm (R : Rt.LowerRaw.RawTables) (W : WordDefs.WordDefs) (f : Fir.FunId)
    (fd : Cfg.Fun) (t : Cfg.Term) : Option String :=
  let isW : Fir.Arg → Bool := fun
    | .var y => W.mem f y
    | _ => false
  let edgeBad := t.edges.any fun e =>
    match fd.block? e.target with
    | some b => (b.params.zip e.args).any fun (p, a) => (R.varWidth f p.1).isNone && isW a
    | none => false
  if edgeBad then some "natRep.wordBoxing: a word-defined argument at a tagged block parameter"
  else match t with
    | .ret a =>
      if (R.retWidth f).isNone && isW a then some "natRep.wordBoxing: a word-defined value returned tagged"
      else none
    | .tcall g as =>
      if as.zipIdx.any (fun (a, i) => ((R.paramWidths g 0).getD i none).isNone && isW a) then
        some s!"natRep.wordBoxing: a word-defined argument at a tagged parameter of f{g}"
      else if (R.retWidth f).isNone && W.ret g then
        some s!"natRep.wordBoxing: the word result of f{g} returned tagged"
      else none
    | _ => none

/-- The first refusal of the word-boxing check on the consumed program `P` (functions below `n`,
with the `Fir` program `F` for the certified register shapes) under the tables `R` of the cells
layout `L` over `W`, labelled with its function. -/
def wordBoxingRefusal (F : Fir.Program) (R : Rt.LowerRaw.RawTables) (L : Raw.ArrLayout)
    (W : WordDefs.WordDefs) (P : Cfg.Program) (n : Nat) : Option String :=
  (List.range n).findSome? fun f =>
    match P.fun? f, F.fun? f with
    | some fd, some ffd =>
      let shapes := regShapes L f ffd
      (fd.blocks.findSome? fun b =>
        (b.body.findSome? (boxingRefusedInstr R L shapes W f)).orElse fun _ =>
          boxingRefusedTerm R W f fd b.term).map fun why => s!"{funLabel F f}: {why}"
    | _, _ => none

/-! ## Big literals

A `Nat` literal from `2^63` on has no immediate word. At a position the lowering coerces tagged
(`Rt.NatCells.toTagged`) it has no operand form, and the lowering fails on it
(`Rt.NatCells.natLitCells`). So no such position receives one: the producer
(`NatCells.Box`) binds each to a fresh register by an all-literal primitive, which the lowering
folds into a counted cell (`Rt.NatCells.litFold`), and this check refuses any that is left. The
positions and their widths are the lowering's own (`Rt.NatCells.bigLitTagged` over the width
list `instrRaw`, `termRaw` and `edgeRaw` coerce with). An operand the lowering reads raw (a
comparison `rawCompare` reads raw, a primitive `rawNat64` lowers raw) and the operands of a
folded primitive are not coerced tagged and are exempt. A fused comparison's operands are
coerced as the comparison's own (`fusedEndRaw`), so its instruction covers them. -/

/-- The operands of the primitive `x := op as` of `f` that `Rt.NatCells.instrRaw` coerces tagged
under the cell tables `R`: a comparison's two operands unless it reads them raw (`rawCompare`);
any other primitive's operands unless it is lowered raw (`rawNat64`) or folded (`litFold`). -/
def primTagged (R : Rt.NatCells.CellTables) (f : Fir.FunId) (x : Fir.Var) (op : Lam.Prim)
    (as : List Fir.Arg) : List Fir.Arg :=
  match Rt.Lower.compareOf op, as with
  | some _, [a, b] => if R.rawCompare f a b then [] else [a, b]
  | _, _ => if R.rawNat64 f x op as || (Rt.NatCells.litFold op as).isSome then [] else as

/-- The operands of instruction `i` of `f` that `Rt.NatCells.instrRaw` coerces, with the widths it
coerces them to (`none`: tagged). Word primitives coerce raw and projections take no operand
that is a literal, so they contribute none. -/
def instrSites (R : Rt.NatCells.CellTables) (f : Fir.FunId) :
    Cfg.Instr → List (Option Src.Width) × List Fir.Arg
  | .bind x (.fir (.arg a)) => ([R.varWidth f x], [a])
  | .bind _ (.fir (.prim (.word _ _) _)) => ([], [])
  | .bind x (.fir (.prim op as)) =>
    let ts := primTagged R f x op as
    (List.replicate ts.length none, ts)
  | .bind _ (.fir (.call g as)) => (R.paramWidths g 0, as)
  | .bind _ (.alloc _ as _) => (List.replicate as.length none, as)
  | _ => ([], [])

/-- The operands the terminator `t` of a block of `f` coerces, with their widths, one list per
coercion: each edge's arguments at its target's parameters (`termRaw`, `edgeRaw`), a returned
value at the result, a tail call's arguments at the callee's parameters. -/
def termSites (R : Rt.NatCells.CellTables) (f : Fir.FunId) (t : Cfg.Term) :
    List (List (Option Src.Width) × List Fir.Arg) :=
  t.edges.map (fun e => (R.paramWidths f e.target, e.args)) ++
    match t with
    | .ret a => [([R.retWidth f], [a])]
    | .tcall g as => [(R.paramWidths g 0, as)]
    | _ => []

/-- The refusal of one instruction of `f` under the cell tables `R`: a literal from `2^63` on at
a position `Rt.NatCells.instrRaw` coerces tagged (`instrSites`). -/
def bigLitRefusedInstr (R : Rt.NatCells.CellTables) (f : Fir.FunId) (i : Cfg.Instr) :
    Option String :=
  if Rt.NatCells.bigLitTagged (instrSites R f i).1 (instrSites R f i).2 then
    match i with
    | .bind x _ => some s!"natRep.bigLit: x{x}: a Nat literal from 2^63 on at a tagged position"
  else none

/-- The refusal of the terminator `t` of a block of `f`: a literal from `2^63` on passed to a
tagged block parameter, returned tagged, or passed by a tail call to a tagged parameter
(`termSites`). -/
def bigLitRefusedTerm (R : Rt.NatCells.CellTables) (f : Fir.FunId) (t : Cfg.Term) :
    Option String :=
  if (termSites R f t).any fun s => Rt.NatCells.bigLitTagged s.1 s.2 then
    some "natRep.bigLit: a Nat literal from 2^63 on passed, returned or jumped with tagged"
  else none

/-- The first refusal of the big-literal check on the consumed program `P` (functions below `n`)
under the cell tables `R` the lowering uses, labelled with its function (named after `F`). -/
def bigLitRefusal (F : Fir.Program) (R : Rt.NatCells.CellTables) (P : Cfg.Program) (n : Nat) :
    Option String :=
  (List.range n).findSome? fun f =>
    match P.fun? f with
    | some fd =>
      (fd.blocks.findSome? fun b =>
        (b.body.findSome? (bigLitRefusedInstr R f)).orElse fun _ =>
          bigLitRefusedTerm R f b.term).map fun why => s!"{funLabel F f}: {why}"
    | none => none

/-! ## Raw results bound tagged

`Rt.NatCells.instrRaw` binds a call's raw 64-bit result to a tagged register by `checked64`,
which stops on a word from `2^63` on where the model binds the natural. A source callee's raw
64-bit result is certified below `2^63` or word-defined (`cellsLayout`), but a runtime wrapper's
is raw whatever its value (the packed 64-bit `get`). So no such call is bound to a tagged
register unless that register's certified shape is below `2^63`. -/

/-- The refusal of one instruction of `f` under the tables `R` and the certificate of `L`: a call
whose callee's result is raw at 64 bits, bound to a tagged register whose certified shape is not
below `2^63`. -/
def rawResultRefusedInstr (R : Rt.LowerRaw.RawTables) (L : Raw.ArrLayout) (f : Fir.FunId) :
    Cfg.Instr → Option String
  | .bind x (.fir (.call g _)) =>
    if R.retWidth g == some .w64 && (R.varWidth f x).isNone &&
        !((L.cert.fn f).var x).le (.natLt (2 ^ 63)) then
      some s!"natRep.rawResult: x{x}: the raw 64-bit result of f{g} bound to a tagged register \
        not certified below 2^63"
    else none
  | _ => none

/-- The first refusal of the raw-result check on every function of the consumed program `P`,
labelled with its function (named after `F`). -/
def rawResultRefusal (F : Fir.Program) (R : Rt.LowerRaw.RawTables) (L : Raw.ArrLayout)
    (P : Cfg.Program) : Option String :=
  P.funs.toList.findSome? fun (f, fd) =>
    (fd.blocks.findSome? fun b => b.body.findSome? (rawResultRefusedInstr R L f)).map
      fun why => s!"{funLabel F f}: {why}"

/-- The refusal of a function table of `F` or a register map of the layout `L` (outer or inner)
that is not a trie `insert` builds (`Src.NatMap.invB`): on such a trie a listed entry need not be
the value `get?` returns. -/
def mapInvRefusal (F : Fir.Program) (L : Raw.ArrLayout) : Option String :=
  if Src.NatMap.invB F.funs && Src.NatMap.invNestedB L.vars then none
  else some "natRep.mapInv: the function table or a register map of the raw layout is not a \
    trie that insertions build"

/-- The refusal of a layout `L` that gives a width to a register of a function of `F` that is
not one of its variables (`(x, _)` with `fd.vars ≤ x`). -/
def layoutKeysRefusal (F : Fir.Program) (L : Raw.ArrLayout) : Option String :=
  (F.funs.toList.find? fun (f, fd) =>
      !(L.vars.getD f .leaf).toList.all fun e => decide (e.1 < fd.vars)).map fun (f, _) =>
    s!"natRep.layoutKeys: {funLabel F f}: the raw layout gives a width to a register that is \
      not a variable of the function"

/-- The refusal of a function of `F` with a register that `regShapes L` bounds below `2^64` (a
join parameter takes its join point's shape there) and the certificate of `L` does not. -/
def regBoundRefusal (F : Fir.Program) (L : Raw.ArrLayout) : Option String :=
  (F.funs.toList.find? fun (f, fd) =>
      !(regShapes L f fd).toList.all fun (y, σ) =>
        !σ.le (.natLt (2 ^ 64)) || ((L.cert.fn f).var y).le (.natLt (2 ^ 64))).map fun (f, _) =>
    s!"natRep.regBound: {funLabel F f}: a register bounded below 2^64 by its join point's shape \
      is not so certified"

/-! ## Slow entries consulted

Outside the library, `Rt.NatCells.instrRaw` lowers a `Nat` primitive it reads tagged, neither
lowered raw nor folded, through `primCells`, and the `natSucc` field of a tagged register that is
not known to be an immediate through `projCells`; both consult the primitive's slow entry
(`guarded`; `natPred` for the projection). A fused comparison consults its own instruction's entry
(`blockCodeRaw`). With no entry `guarded` sends the slow edge to a failure where the model goes on,
so no such instruction is accepted without its entry. -/

/-- The primitive whose slow entry `Rt.NatCells.instrRaw` consults at instruction `i` of `f` under
the tables `R`, if any. -/
def consultedEntry (R : Rt.NatCells.CellTables) (f : Fir.FunId) : Cfg.Instr → Option Lam.Prim
  | .bind x (.fir (.prim op as)) =>
    if !Rt.NatCells.isNatPrim op then none
    else
      match Rt.Lower.compareOf op, as with
      | some _, [a, b] => if R.rawCompare f a b then none else some op
      | _, _ =>
        if R.rawNat64 f x op as || (Rt.NatCells.litFold op as).isSome then none else some op
  | .bind _ (.proj y c _) =>
    if R.base.known.natSucc == some c && (R.varWidth f y).isNone && !R.immVar f y then
      some .natPred
    else none
  | _ => none

/-- The refusal of one instruction of `f`: it consults the slow entry of a primitive that has
none. -/
def missingEntryRefusedInstr (R : Rt.NatCells.CellTables) (f : Fir.FunId) (i : Cfg.Instr) :
    Option String :=
  (consultedEntry R f i).bind fun op =>
    if (R.slow.entry op).isNone then
      match i with
      | .bind x _ => some s!"natRep.missingEntry: x{x}: {op.name} has no slow entry"
    else none

/-- The first refusal of the slow-entry check on the functions of the consumed program `P` outside
the library (`R.slow.library`), labelled with its function (named after `F`). -/
def missingEntryRefusal (F : Fir.Program) (R : Rt.NatCells.CellTables) (P : Cfg.Program) :
    Option String :=
  P.funs.toList.findSome? fun (f, fd) =>
    if R.slow.library f then none
    else
      (fd.blocks.findSome? fun b => b.body.findSome? (missingEntryRefusedInstr R f)).map
        fun why => s!"{funLabel F f}: {why}"

/-- The library reached from the slow entries of `slow`, as a list. -/
def descentLib (F : Fir.Program) (slow : Rt.NatCells.NatSlow) : List Fir.FunId :=
  (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).toList.map (·.1)

/-- The refusal of a library whose recursion `Fir.Descent.check` does not accept under the
certificate `Fir.Descent.produce` builds for it: some library function might not end in the
model, where a primitive is one step. -/
def libraryDescentRefusal (F : Fir.Program) (slow : Rt.NatCells.NatSlow) : Option String :=
  let lib := descentLib F slow
  let cert := Fir.Descent.produce F lib
  if Fir.Descent.check F lib cert then none
  else
    let all := Fir.Descent.allFailures F lib cert
    some <| match all with
      | [] => "natRep.libraryDescent: a library function has no descent certificate"
      | fs =>
        let shown := (fs.take 30).map fun (f, e) => s!"{funLabel F f}: {e.describe}"
        s!"natRep.libraryDescent ({fs.length}): {"; ".intercalate shown}"

/-- The source functions `0, …, n - 1` of the consumed program, lowered with cells: through
`Rt.NatCells.functions` over `cellTables` of `cellsLayout W arrL`, the functions the entries
reach marked as the library's, every one internal (`wrapRoots` exports the roots). Refused: a
consumed program with a register defined twice in a function (`programDefsNodup`; the immediates
`cellTables` reads off definitions need one each), one on which `W` fails `checkWordDefs`, a store
into a packed 64-bit array of a value that may be a cell (`WordDefs.packedStoreRefusal`), a `toList` of
a packed 64-bit array not certified below `2^63` (`ArrayNative.packedToListRefusal`), a library
whose recursion the descent check refuses (`libraryDescentRefusal`), and an
entry with a raw parameter or result (its slow edges pass and take tagged words), a
word-defined register at a tagged position (`wordBoxingRefusal`), a literal from `2^63` on at
a tagged position (`bigLitRefusal`), a raw 64-bit call result bound to a tagged register not
certified below `2^63` (`rawResultRefusal`), a function table or layout register map that
insertions do not build (`mapInvRefusal`), a layout width at a register that is not a
variable of its function (`layoutKeysRefusal`), a register bounded below `2^64` by its join
point's shape but not by the certificate (`regBoundRefusal`), and an instruction outside the
library that consults a slow entry the primitive does not have (`missingEntryRefusal`). -/
def lowerFunctions (F : Fir.Program) (l : Layout) (arrL : Raw.ArrLayout) (W : WordDefs.WordDefs)
    (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) (n : Nat) :
    Except String (List Lir.Func) := do
  unless WordDefs.programDefsNodup consumed do
    throw "natCells: a register of the consumed program is defined twice in one function"
  unless WordDefs.checkWordDefs consumed l arrL W do
    throw "natCells: the word-defined registers fail their check on the consumed program"
  if let some (f, x) := WordDefs.packedStoreRefusal F arrL W then
    throw s!"natRep.packedStore: {funLabel F f}: x{x} stores into a packed 64-bit array a value \
      that may be a natural's cell (neither a word nor certified below 2^63)"
  if let some (f, x) := ArrayNative.packedToListRefusal F arrL then
    throw s!"natRep.packedToList: {funLabel F f}: x{x} lists a packed 64-bit array whose elements \
      may be naturals' cells (not certified below 2^63)"
  if let some why := libraryDescentRefusal F slow then
    throw why
  let slow := { slow with
    library := (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains
    inc := some l.incWrapper
    dec := some l.decWrapper
    freeLeaf := some (ArrayNative.freeLeafId l)
    unique := some (ArrayUniq.ensureUniqId l (.packed .w64)) }
  let RG := cellTables l (cellsLayout W arrL) consumed slow (boundedRegs arrL F)
    (boundedRegs63 arrL F)
  if let some why := (wordBoxingRefusal F RG.toRawTables (cellsLayout W arrL) W consumed n).orElse
      fun _ => (bigLitRefusal F RG consumed n).orElse
      fun _ => (rawResultRefusal F RG.toRawTables arrL consumed).orElse
      fun _ => (mapInvRefusal F arrL).orElse
      fun _ => (layoutKeysRefusal F arrL).orElse
      fun _ => (regBoundRefusal F arrL).orElse
      fun _ => missingEntryRefusal F RG consumed then
    throw why
  for op in Rt.NatCells.natPrims do
    if let some g := slow.entry op then
      unless (RG.paramWidths g 0).all (·.isNone) && (RG.retWidth g).isNone do
        throw s!"the library entry f{g} of a Nat primitive has a raw parameter or result"
  (Rt.NatCells.functions RG consumed (List.range n)).mapError Rt.Error.render

/-- The export symbol of a root's placed export: the root's symbol and `.placed`. `Rt.Lower.symbolOf`
never puts a `.` in a symbol, so no root's or runtime export's symbol is one of these. -/
def placedSymbol (symbol : String) : String := symbol ++ ".placed"

/-- A root's export on words its caller placed (`X86.placeArgs`): each argument is the tagged
natural itself (`2n + 1`, or a counted leaf cell the caller put in the region), passed to the root
unchanged, and the root's result returned. -/
def placedExport (root arity : Nat) (symbol : String) : Lir.Func :=
  { name := placedSymbol symbol, params := List.range arity, results := 1
    blocks := #[{ body := #[.call [arity] root ((List.range arity).map .v)], term := .ret [.v arity] }]
    conv := .sysvExport (placedSymbol symbol) }

/-- The program `p` with one `Rt.NatCells.rootWrapper` per root of `roots` appended, the `i`-th at
`p.funcs.size + i`, and the first of them as `main`; then one `placedExport` per root. A root's
arity is that of its function in `consumed`. -/
def wrapRoots (l : Layout) (consumed : Cfg.Program) (roots : List (Fir.FunId × String))
    (p : Lir.Program) : Lir.Program :=
  let arity (f : Fir.FunId) : Nat := ((consumed.fun? f).map (·.params.length)).getD 0
  { funcs := p.funcs ++ (roots.map fun (f, s) =>
      Rt.NatCells.rootWrapper (packedOpsFns l .w64).alloc f (arity f) s).toArray ++
      (roots.map fun (f, s) => placedExport f (arity f) s).toArray
    main := p.funcs.size }

/-- The exports `wrapRoots` appends to a program of `base` functions: the `i`-th root's symbol at
`base + i`. -/
def wrappedRoots (base : Nat) (roots : List (Fir.FunId × String)) : List (Lir.FunId × String) :=
  roots.zipIdx.map fun ((_, s), i) => (base + i, s)

/-! ## Compiled fast paths for `libraryRefusal` and `lowerFunctions` -/

/-- `libraryRefusal` reusing precomputed `entries`, `lib`, and `effL = cellsLayout W arrL`,
and running the four independent library checks concurrently via `Task.spawn`. -/
def libraryRefusalWith (F : Fir.Program) (arrL effL : Raw.ArrLayout)
    (entries : List Fir.FunId) (lib : Src.NatSet) : Option String :=
  if entries.isEmpty then none
  else
    let libList := lib.toList.map (·.1)
    let tSharing := Task.spawn fun _ => librarySharing F lib entries
    let tWord := Task.spawn fun _ => libraryWordRefusal F arrL.cert libList
    let tCell := Task.spawn fun _ => libraryCellRefusal F effL libList
    let tPrim := Task.spawn fun _ => libraryPrimRefusal F libList
    tSharing.get.orElse fun _ =>
      tWord.get.orElse fun _ =>
        tCell.get.orElse fun _ =>
          tPrim.get

theorem libraryRefusal_eq_with (F : Fir.Program) (arrL : Raw.ArrLayout) (W : WordDefs.WordDefs)
    (slow : Rt.NatCells.NatSlow) :
    libraryRefusal F arrL W slow =
      let entries := Rt.NatCells.natPrims.filterMap slow.entry
      libraryRefusalWith F arrL (cellsLayout W arrL) entries (reachFrom F entries) :=
  rfl

/-- `libraryDescentRefusal` reusing a precomputed library set `lib`. -/
private def libraryDescentRefusalWith (F : Fir.Program) (lib : Src.NatSet) : Option String :=
  let libList := lib.toList.map (·.1)
  let cert := Fir.Descent.produce F libList
  if Fir.Descent.check F libList cert then none
  else
    let all := Fir.Descent.allFailures F libList cert
    some <| match all with
      | [] => "natRep.libraryDescent: a library function has no descent certificate"
      | fs =>
        let shown := (fs.take 30).map fun (f, e) => s!"{funLabel F f}: {e.describe}"
        s!"natRep.libraryDescent ({fs.length}): {"; ".intercalate shown}"

private theorem libraryDescentRefusal_eq_with (F : Fir.Program) (slow : Rt.NatCells.NatSlow) :
    libraryDescentRefusal F slow =
      libraryDescentRefusalWith F (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)) :=
  rfl

private def isNcSpan : List (Nat × Nat) → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | (a, b) :: rest, lo, hi => lo = a ∧ a ≤ b ∧ isNcSpan rest b hi

private theorem isNcSpan_le : ∀ {spans : List (Nat × Nat)} {lo hi : Nat},
    isNcSpan spans lo hi → lo ≤ hi
  | [], _, _, h => by cases h; exact Nat.le_refl _
  | (_, _) :: _, _, _, ⟨rfl, hab, hrest⟩ => Nat.le_trans hab (isNcSpan_le hrest)

private theorem isNcSpan_append {xs ys : List (Nat × Nat)} {a b c : Nat}
    (hx : isNcSpan xs a b) (hy : isNcSpan ys b c) :
    isNcSpan (xs ++ ys) a c := by
  induction xs generalizing a with
  | nil => cases hx; exact hy
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    rcases hx with ⟨rfl, hlr, hrest⟩
    exact ⟨rfl, hlr, ih hrest⟩

private def ncChunksFuel (step : Nat) : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, rem, lo, acc => (if rem > 0 then (lo, lo + rem) :: acc else acc).reverse
  | _ + 1, 0, _, acc => acc.reverse
  | fuel + 1, rem + 1, lo, acc =>
    let take := min (rem + 1) (max step 1)
    ncChunksFuel step fuel (rem + 1 - take) (lo + take) ((lo, lo + take) :: acc)

private theorem ncChunksFuel_partition (step : Nat) :
    ∀ (fuel rem lo : Nat) (acc : List (Nat × Nat)),
      isNcSpan acc.reverse 0 lo →
      isNcSpan (ncChunksFuel step fuel rem lo acc) 0 (lo + rem) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem lo acc hacc
    simp only [ncChunksFuel]
    split
    · rename_i hpos
      rw [List.reverse_cons]
      exact isNcSpan_append hacc ⟨rfl, by omega, rfl⟩
    · rename_i h0
      have hr : rem = 0 := by omega
      subst hr
      simpa using hacc
  | succ fuel ih =>
    intro rem lo acc hacc
    cases rem with
    | zero => simpa [ncChunksFuel] using hacc
    | succ rem =>
      simp only [ncChunksFuel]
      let take := min (rem + 1) (max step 1)
      have hle : take ≤ rem + 1 := Nat.min_le_left _ _
      have hacc' : isNcSpan (((lo, lo + take) :: acc).reverse) 0 (lo + take) := by
        rw [List.reverse_cons]
        exact isNcSpan_append hacc ⟨rfl, by omega, rfl⟩
      have h := ih (rem + 1 - take) (lo + take) ((lo, lo + take) :: acc) hacc'
      rw [show lo + take + (rem + 1 - take) = lo + (rem + 1) by omega] at h
      exact h

private def mapArrSliceGo {α β : Type} (g : α → β) (arr : Array α) :
    Nat → Nat → Array β → Array β
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < arr.size then mapArrSliceGo g arr rem (i + 1) (acc.push (g arr[i]))
    else acc

private theorem mapArrSliceGo_toList {α β : Type} (g : α → β) (arr : Array α) :
    ∀ (rem i : Nat) (acc : Array β), i + rem ≤ arr.size →
      (mapArrSliceGo g arr rem i acc).toList =
        acc.toList ++ ((arr.toList.drop i).take rem).map g := by
  intro rem
  induction rem with
  | zero => intro i acc _; simp [mapArrSliceGo]
  | succ rem ih =>
    intro i acc hle
    have hlt : i < arr.size := by omega
    simp only [mapArrSliceGo, hlt, ↓reduceDIte]
    rw [ih (i + 1) (acc.push (g arr[i])) (by omega)]
    have hdrop : arr.toList.drop i = arr[i] :: arr.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hlt]), Array.getElem_toList]
    rw [hdrop]
    simp [Array.toList_push, List.append_assoc]

private def parMapList {α β : Type} (g : α → β) (xs : List α) : List β :=
  let arr := xs.toArray
  if arr.size < 4 then xs.map g
  else
    let step := max 1 ((arr.size + 31) / 32)
    let spans := ncChunksFuel step 64 arr.size 0 []
    let tasks := spans.map fun (a, b) =>
      Task.spawn fun _ => mapArrSliceGo g arr (b - a) a (Array.mkEmpty (b - a))
    (tasks.foldl (init := Array.mkEmpty arr.size) fun out t => out ++ t.get).toList

private theorem joinParMap_toList {α β : Type} (g : α → β) (arr : Array α) :
    ∀ (spans : List (Nat × Nat)) (lo hi : Nat) (acc : Array β),
      isNcSpan spans lo hi → hi ≤ arr.size →
      ((spans.map fun (a, b) =>
          Task.spawn fun _ => mapArrSliceGo g arr (b - a) a (Array.mkEmpty (b - a))).foldl
        (init := acc) fun out t => out ++ t.get).toList =
        acc.toList ++ ((arr.toList.drop lo).take (hi - lo)).map g := by
  intro spans
  induction spans with
  | nil =>
    intro lo hi acc hpart _
    cases hpart
    simp
  | cons p rest ih =>
    intro lo hi acc hpart hhi
    rcases p with ⟨a, b⟩
    rcases hpart with ⟨rfl, hab, hrest⟩
    have hble : b ≤ hi := isNcSpan_le hrest
    simp only [List.map_cons, List.foldl_cons]
    have hget : (Task.spawn fun _ => mapArrSliceGo g arr (b - lo) lo (Array.mkEmpty (b - lo))).get =
        mapArrSliceGo g arr (b - lo) lo (Array.mkEmpty (b - lo)) := rfl
    rw [hget, ih b hi _ hrest hhi]
    rw [Array.toList_append, mapArrSliceGo_toList g arr (b - lo) lo _ (by omega)]
    have hmk : (Array.mkEmpty (b - lo) : Array β).toList = [] := rfl
    simp only [hmk, List.nil_append, List.append_assoc, ← List.map_append]
    congr 2
    have hsplit : (arr.toList.drop lo).take (hi - lo) =
        (arr.toList.drop lo).take (b - lo) ++ ((arr.toList.drop lo).drop (b - lo)).take (hi - b) := by
      have hlen : hi - lo = (b - lo) + (hi - b) := by omega
      rw [hlen, List.take_add]
    rw [hsplit, List.drop_drop, show lo + (b - lo) = b by omega]

private theorem parMapList_eq {α β : Type} (g : α → β) (xs : List α) :
    parMapList g xs = xs.map g := by
  unfold parMapList
  dsimp only
  split
  · rfl
  · have hpart := ncChunksFuel_partition (max 1 ((xs.toArray.size + 31) / 32)) 64
      xs.toArray.size 0 [] rfl
    simp only [Nat.zero_add] at hpart
    have hjoin := joinParMap_toList g xs.toArray
      (ncChunksFuel (max 1 ((xs.toArray.size + 31) / 32)) 64 xs.toArray.size 0 [])
      0 xs.toArray.size (Array.mkEmpty xs.toArray.size) hpart (Nat.le_refl _)
    simp only [List.drop_zero, Nat.sub_zero, List.size_toArray,
      List.take_of_length_le (Nat.le_refl xs.length)] at hjoin
    exact hjoin

private def findSomeRangeGo (g : Nat → Option String) : Nat → Nat → Option String
  | 0, _ => none
  | rem + 1, i => (g i).orElse fun _ => findSomeRangeGo g rem (i + 1)

private theorem findSomeRangeGo_eq (g : Nat → Option String) :
    ∀ (rem lo : Nat), findSomeRangeGo g rem lo = (List.range' lo rem 1).findSome? g
  | 0, _ => rfl
  | rem + 1, lo => by
    simp only [findSomeRangeGo, List.range', List.findSome?_cons,
      findSomeRangeGo_eq g rem (lo + 1)]
    cases g lo <;> rfl

private theorem list_findSome?_append {α β : Type} (g : α → Option β) :
    ∀ (xs ys : List α), (xs ++ ys).findSome? g = (xs.findSome? g).orElse fun _ => ys.findSome? g
  | [], ys => rfl
  | x :: xs, ys => by
    simp only [List.cons_append, List.findSome?_cons, list_findSome?_append g xs ys]
    cases g x <;> rfl

private def joinFindSomeTasks : List (Task (Option String)) → Option String
  | [] => none
  | t :: rest => t.get.orElse fun _ => joinFindSomeTasks rest

private theorem joinFindSomeTasks_eq (g : Nat → Option String) :
    ∀ (spans : List (Nat × Nat)) (lo hi : Nat),
      isNcSpan spans lo hi →
      joinFindSomeTasks (spans.map fun (a, b) =>
        Task.spawn fun _ => findSomeRangeGo g (b - a) a) =
        (List.range' lo (hi - lo) 1).findSome? g := by
  intro spans
  induction spans with
  | nil =>
    intro lo hi hpart
    cases hpart
    simp [joinFindSomeTasks]
  | cons s rest ih =>
    intro lo hi hpart
    rcases s with ⟨a, b⟩
    rcases hpart with ⟨rfl, hab, hrest⟩
    have hble : b ≤ hi := isNcSpan_le hrest
    simp only [List.map_cons, joinFindSomeTasks]
    have hget : (Task.spawn fun _ => findSomeRangeGo g (b - lo) lo).get =
        findSomeRangeGo g (b - lo) lo := rfl
    rw [hget, findSomeRangeGo_eq, ih b hi hrest, ← list_findSome?_append]
    have hcat : List.range' lo (b - lo) 1 ++ List.range' b (hi - b) 1 = List.range' lo (hi - lo) 1 := by
      have h := List.range'_append (s := lo) (m := b - lo) (n := hi - b) (step := 1)
      simpa [show lo + (b - lo) = b by omega, show (b - lo) + (hi - b) = hi - lo by omega] using h
    rw [hcat]

private def parFindSomeRange (g : Nat → Option String) (n : Nat) : Option String :=
  if n < 4 then findSomeRangeGo g n 0
  else
    let step := max 1 ((n + 31) / 32)
    let spans := ncChunksFuel step 64 n 0 []
    let tasks := spans.map fun (a, b) => Task.spawn fun _ => findSomeRangeGo g (b - a) a
    joinFindSomeTasks tasks

private theorem parFindSomeRange_eq (g : Nat → Option String) (n : Nat) :
    parFindSomeRange g n = (List.range n).findSome? g := by
  unfold parFindSomeRange
  have hrange : List.range n = List.range' 0 n 1 := List.range_eq_range'
  split
  · rw [findSomeRangeGo_eq, hrange]
  · have hpart := ncChunksFuel_partition (max 1 ((n + 31) / 32)) 64 n 0 [] rfl
    simp only [Nat.zero_add] at hpart
    have hjoin := joinFindSomeTasks_eq g
      (ncChunksFuel (max 1 ((n + 31) / 32)) 64 n 0 []) 0 n hpart
    simp only [Nat.sub_zero] at hjoin
    rw [hjoin, hrange]

private def functionsSliceGo (R : Rt.NatCells.CellTables) (P : Cfg.Program) :
    Nat → Nat → Except Rt.Error (List Lir.Func)
  | 0, _ => pure []
  | rem + 1, f => do
    let some fd := P.fun? f | throw (.missingFun f)
    let fn ← Rt.NatCells.function R f fd .internal
    let rest ← functionsSliceGo R P rem (f + 1)
    pure (fn :: rest)

private theorem functionsSliceGo_eq (R : Rt.NatCells.CellTables) (P : Cfg.Program) :
    ∀ (rem lo : Nat),
      functionsSliceGo R P rem lo = Rt.NatCells.functions R P (List.range' lo rem 1)
  | 0, _ => rfl
  | rem + 1, lo => by
    simp only [functionsSliceGo, List.range', Rt.NatCells.functions,
      functionsSliceGo_eq R P rem (lo + 1)]
    cases P.fun? lo <;> rfl

private theorem nc_functions_append (R : Rt.NatCells.CellTables) (P : Cfg.Program) :
    ∀ (xs ys : List Nat),
      Rt.NatCells.functions R P (xs ++ ys) =
        (do let a ← Rt.NatCells.functions R P xs
            let b ← Rt.NatCells.functions R P ys
            pure (a ++ b))
  | [], ys => by
    simp only [List.nil_append, Rt.NatCells.functions, bind, Except.bind, pure, Except.pure]
    cases Rt.NatCells.functions R P ys <;> rfl
  | x :: xs, ys => by
    simp only [List.cons_append, Rt.NatCells.functions, nc_functions_append R P xs ys]
    cases P.fun? x with
    | none => rfl
    | some fd =>
      simp only [bind, Except.bind]
      cases Rt.NatCells.function R x fd .internal with
      | error _ => rfl
      | ok fn =>
        dsimp only
        cases Rt.NatCells.functions R P xs with
        | error _ => rfl
        | ok a =>
          cases Rt.NatCells.functions R P ys <;> rfl

private def joinNcFunTasks :
    List (Task (Except Rt.Error (List Lir.Func))) → Except Rt.Error (List Lir.Func)
  | [] => pure []
  | t :: rest => do
    let xs ← t.get
    let ys ← joinNcFunTasks rest
    pure (xs ++ ys)

private theorem joinNcFunTasks_eq (R : Rt.NatCells.CellTables) (P : Cfg.Program) :
    ∀ (spans : List (Nat × Nat)) (lo hi : Nat),
      isNcSpan spans lo hi →
      joinNcFunTasks (spans.map fun (a, b) =>
        Task.spawn fun _ => functionsSliceGo R P (b - a) a) =
        Rt.NatCells.functions R P (List.range' lo (hi - lo) 1) := by
  intro spans
  induction spans with
  | nil =>
    intro lo hi hpart
    cases hpart
    simp [joinNcFunTasks, Rt.NatCells.functions]
  | cons s rest ih =>
    intro lo hi hpart
    rcases s with ⟨a, b⟩
    rcases hpart with ⟨rfl, hab, hrest⟩
    have hble : b ≤ hi := isNcSpan_le hrest
    simp only [List.map_cons, joinNcFunTasks]
    have hget : (Task.spawn fun _ => functionsSliceGo R P (b - lo) lo).get =
        functionsSliceGo R P (b - lo) lo := rfl
    rw [hget, functionsSliceGo_eq, ih b hi hrest, ← nc_functions_append]
    have hcat : List.range' lo (b - lo) 1 ++ List.range' b (hi - b) 1 = List.range' lo (hi - lo) 1 := by
      have h := List.range'_append (s := lo) (m := b - lo) (n := hi - b) (step := 1)
      simpa [show lo + (b - lo) = b by omega, show (b - lo) + (hi - b) = hi - lo by omega] using h
    rw [hcat]

private def functionsNatCellsPar (R : Rt.NatCells.CellTables) (P : Cfg.Program) (n : Nat) :
    Except Rt.Error (List Lir.Func) :=
  if n < 4 then functionsSliceGo R P n 0
  else
    let step := max 1 ((n + 63) / 64)
    let spans := ncChunksFuel step 128 n 0 []
    let tasks := spans.map fun (a, b) => Task.spawn fun _ => functionsSliceGo R P (b - a) a
    joinNcFunTasks tasks

private theorem functionsNatCellsPar_eq (R : Rt.NatCells.CellTables) (P : Cfg.Program) (n : Nat) :
    functionsNatCellsPar R P n = Rt.NatCells.functions R P (List.range n) := by
  unfold functionsNatCellsPar
  have hrange : List.range n = List.range' 0 n 1 := List.range_eq_range'
  split
  · rw [functionsSliceGo_eq, hrange]
  · have hpart := ncChunksFuel_partition (max 1 ((n + 63) / 64)) 128 n 0 [] rfl
    simp only [Nat.zero_add] at hpart
    have hjoin := joinNcFunTasks_eq R P
      (ncChunksFuel (max 1 ((n + 63) / 64)) 128 n 0 []) 0 n hpart
    simp only [Nat.sub_zero] at hjoin
    rw [hjoin, hrange]

private theorem regBoundRefusal_from_shapes (F : Fir.Program) (L : Raw.ArrLayout) :
    ((F.funs.toList.map fun (f, fd) => (f, regShapes L f fd)).find? fun (f, S) =>
        !S.toList.all fun (y, σ) =>
          !σ.le (.natLt (2 ^ 64)) || ((L.cert.fn f).var y).le (.natLt (2 ^ 64))).map
      (fun (f, _) =>
        s!"natRep.regBound: {funLabel F f}: a register bounded below 2^64 by its join point's shape \
          is not so certified") =
      regBoundRefusal F L := by
  unfold regBoundRefusal
  suffices ∀ (xs : List (Fir.FunId × Fir.Fun)),
      ((xs.map fun (f, fd) => (f, regShapes L f fd)).find? fun (f, S) =>
          !S.toList.all fun (y, σ) =>
            !σ.le (.natLt (2 ^ 64)) || ((L.cert.fn f).var y).le (.natLt (2 ^ 64))).map
        (fun (f, _) =>
          s!"natRep.regBound: {funLabel F f}: a register bounded below 2^64 by its join point's shape \
            is not so certified") =
      (xs.find? fun (f, fd) =>
          !(regShapes L f fd).toList.all fun (y, σ) =>
            !σ.le (.natLt (2 ^ 64)) || ((L.cert.fn f).var y).le (.natLt (2 ^ 64))).map
        (fun (f, _) =>
          s!"natRep.regBound: {funLabel F f}: a register bounded below 2^64 by its join point's shape \
            is not so certified") from
    this F.funs.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨f, fd⟩
    simp only [List.map_cons, List.find?_cons]
    split
    · rfl
    · exact ih

private theorem boundedRegs_from_shapes (L : Raw.ArrLayout) (F : Fir.Program) :
    Src.NatMap.ofList
      ((F.funs.toList.map fun (f, fd) => (f, regShapes L f fd)).map fun (f, S) =>
        (f, Src.NatSet.ofList ((S.toList.filter fun (y, _) => below64 S y).map (·.1)))) =
      boundedRegs L F := by
  unfold boundedRegs
  rw [List.map_map]
  rfl

private def cellTablesWithImm (l : Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program)
    (slow : Rt.NatCells.NatSlow) (bounded : Src.NatMap Src.NatSet)
    (bounded63 : Src.NatMap Src.NatSet) (imm : Src.NatMap Src.NatSet) : Rt.NatCells.CellTables :=
  let R := rawTables l L consumed
  { R with
    slow
    immVar := (fun f x => (imm.getD f .leaf).contains x)
    leafAlloc := some (packedOpsFns l .w64).alloc
    below64 := fun f x => (bounded.getD f .leaf).contains x
    below63 := fun f x => (bounded63.getD f .leaf).contains x
    satParams := fun g => if g < l.sourceCount then [] else runtimeSatParams l g
    wrapSizeId := some (ArrayNative.arrOpWrapperId l 2) }

/-- Parallel compiled implementation of `lowerFunctions`, taking precomputed `lib` (`reachFrom`)
and `effL` (`cellsLayout W arrL`). Caches `regShapes` once across `boundedRegs` and
`regBoundRefusal`, runs independent checks and table builders concurrently via `Task.spawn`, and
parallelizes `Rt.NatCells.functions` across all `n` source functions. -/
def lowerFunctionsWith (F : Fir.Program) (l : Layout) (arrL : Raw.ArrLayout) (W : WordDefs.WordDefs)
    (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) (n : Nat)
    (lib : Src.NatSet) (effL : Raw.ArrLayout) :
    Except String (List Lir.Func) := do
  let tNodup := Task.spawn fun _ => WordDefs.programDefsNodup consumed
  let tWordDefs := Task.spawn fun _ => WordDefs.checkWordDefs consumed l arrL W
  let tPackedStore := Task.spawn fun _ => WordDefs.packedStoreRefusal F arrL W
  let tPackedToList := Task.spawn fun _ => ArrayNative.packedToListRefusal F arrL
  let tDescent := Task.spawn fun _ => libraryDescentRefusalWith F lib
  let tShapes := Task.spawn fun _ =>
    parMapList (fun (p : Fir.FunId × Fir.Fun) => (p.1, regShapes arrL p.1 p.2)) F.funs.toList
  let tBounded63 := Task.spawn fun _ =>
    Src.NatMap.ofList (parMapList (fun (p : Fir.FunId × Fir.Fun) =>
      let fs := arrL.cert.fn p.1
      (p.1, Src.NatSet.ofList ((fs.vars.toList.filter fun (y, _) =>
        (fs.var y).le (.natLt (2 ^ 63))).map (·.1)))) F.funs.toList)
  let tImm := Task.spawn fun _ =>
    let R := rawTables l effL consumed
    let sizeId := some (ArrayNative.arrOpWrapperId l 2)
    Src.NatMap.ofList (parMapList (fun (p : Fir.FunId × Cfg.Fun) =>
      (p.1, Rt.NatCells.immVarsOf (R.varWidth p.1) p.2 sizeId)) consumed.funs.toList)
  let tMapInv := Task.spawn fun _ => mapInvRefusal F arrL
  let tLayoutKeys := Task.spawn fun _ => layoutKeysRefusal F arrL
  unless tNodup.get do
    throw "natCells: a register of the consumed program is defined twice in one function"
  unless tWordDefs.get do
    throw "natCells: the word-defined registers fail their check on the consumed program"
  if let some (f, x) := tPackedStore.get then
    throw s!"natRep.packedStore: {funLabel F f}: x{x} stores into a packed 64-bit array a value \
      that may be a natural's cell (neither a word nor certified below 2^63)"
  if let some (f, x) := tPackedToList.get then
    throw s!"natRep.packedToList: {funLabel F f}: x{x} lists a packed 64-bit array whose elements \
      may be naturals' cells (not certified below 2^63)"
  if let some why := tDescent.get then
    throw why
  let slow := { slow with
    library := lib.contains
    inc := some l.incWrapper
    dec := some l.decWrapper
    freeLeaf := some (ArrayNative.freeLeafId l)
    unique := some (ArrayUniq.ensureUniqId l (.packed .w64)) }
  let shapesList := tShapes.get
  let bounded := Src.NatMap.ofList (parMapList (fun (p : Fir.FunId × Src.NatMap IxCC.Shape.Shape) =>
    (p.1, Src.NatSet.ofList ((p.2.toList.filter fun (y, _) => below64 p.2 y).map (·.1)))) shapesList)
  let RG := cellTablesWithImm l effL consumed slow bounded tBounded63.get tImm.get
  let tWordBoxing := Task.spawn fun _ =>
    parFindSomeRange (fun f =>
      match consumed.fun? f, F.fun? f with
      | some fd, some ffd =>
        let shapes := regShapes effL f ffd
        (fd.blocks.findSome? fun b =>
          (b.body.findSome? (boxingRefusedInstr RG.toRawTables effL shapes W f)).orElse fun _ =>
            boxingRefusedTerm RG.toRawTables W f fd b.term).map fun why => s!"{funLabel F f}: {why}"
      | _, _ => none) n
  let tBigLit := Task.spawn fun _ =>
    parFindSomeRange (fun f =>
      match consumed.fun? f with
      | some fd =>
        (fd.blocks.findSome? fun b =>
          (b.body.findSome? (bigLitRefusedInstr RG f)).orElse fun _ =>
            bigLitRefusedTerm RG f b.term).map fun why => s!"{funLabel F f}: {why}"
      | none => none) n
  let tRawResult := Task.spawn fun _ => rawResultRefusal F RG.toRawTables arrL consumed
  let tRegBound := Task.spawn fun _ =>
    (shapesList.find? fun (f, S) =>
        !S.toList.all fun (y, σ) =>
          !σ.le (.natLt (2 ^ 64)) || ((arrL.cert.fn f).var y).le (.natLt (2 ^ 64))).map
      fun (f, _) =>
        s!"natRep.regBound: {funLabel F f}: a register bounded below 2^64 by its join point's shape \
          is not so certified"
  let tMissingEntry := Task.spawn fun _ => missingEntryRefusal F RG consumed
  if let some why := tWordBoxing.get.orElse
      fun _ => tBigLit.get.orElse
      fun _ => tRawResult.get.orElse
      fun _ => tMapInv.get.orElse
      fun _ => tLayoutKeys.get.orElse
      fun _ => tRegBound.get.orElse
      fun _ => tMissingEntry.get then
    throw why
  for op in Rt.NatCells.natPrims do
    if let some g := slow.entry op then
      unless (RG.paramWidths g 0).all (·.isNone) && (RG.retWidth g).isNone do
        throw s!"the library entry f{g} of a Nat primitive has a raw parameter or result"
  (functionsNatCellsPar RG consumed n).mapError Rt.Error.render

theorem lowerFunctions_eq_with (F : Fir.Program) (l : Layout) (arrL : Raw.ArrLayout)
    (W : WordDefs.WordDefs) (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) (n : Nat) :
    lowerFunctions F l arrL W consumed slow n =
      lowerFunctionsWith F l arrL W consumed slow n
        (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)) (cellsLayout W arrL) := by
  unfold lowerFunctions lowerFunctionsWith
  have hdesc : libraryDescentRefusal F slow =
      libraryDescentRefusalWith F (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)) := rfl
  have hsh : parMapList (fun (p : Fir.FunId × Fir.Fun) => (p.1, regShapes arrL p.1 p.2)) F.funs.toList =
      F.funs.toList.map fun (f, fd) => (f, regShapes arrL f fd) := parMapList_eq _ _
  have hb64 : Src.NatMap.ofList
        (parMapList (fun (p : Fir.FunId × Src.NatMap IxCC.Shape.Shape) =>
          (p.1, Src.NatSet.ofList ((p.2.toList.filter fun (y, _) => below64 p.2 y).map (·.1))))
          (F.funs.toList.map fun (f, fd) => (f, regShapes arrL f fd))) =
      boundedRegs arrL F := by
    rw [parMapList_eq, boundedRegs_from_shapes]
  have hb63 : Src.NatMap.ofList (parMapList (fun (p : Fir.FunId × Fir.Fun) =>
        let fs := arrL.cert.fn p.1
        (p.1, Src.NatSet.ofList ((fs.vars.toList.filter fun (y, _) =>
          (fs.var y).le (.natLt (2 ^ 63))).map (·.1)))) F.funs.toList) =
      boundedRegs63 arrL F := by
    rw [parMapList_eq]; rfl
  have himm : (let R := rawTables l (cellsLayout W arrL) consumed
      let sizeId := some (ArrayNative.arrOpWrapperId l 2)
      Src.NatMap.ofList (parMapList (fun (p : Fir.FunId × Cfg.Fun) =>
        (p.1, Rt.NatCells.immVarsOf (R.varWidth p.1) p.2 sizeId)) consumed.funs.toList)) =
      let R := rawTables l (cellsLayout W arrL) consumed
      let sizeId := some (ArrayNative.arrOpWrapperId l 2)
      Src.NatMap.ofList (consumed.funs.toList.map fun (f, fd) =>
        (f, Rt.NatCells.immVarsOf (R.varWidth f) fd sizeId)) := by
    dsimp only; rw [parMapList_eq]
  have hrb := regBoundRefusal_from_shapes F arrL
  dsimp only [Task.spawn]
  rw [hdesc, hsh, hb64, hb63, himm]
  have hrg : cellTablesWithImm l (cellsLayout W arrL) consumed
      { slow with
        library := (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains
        inc := some l.incWrapper
        dec := some l.decWrapper
        freeLeaf := some (ArrayNative.freeLeafId l)
        unique := some (ArrayUniq.ensureUniqId l (.packed .w64)) }
      (boundedRegs arrL F) (boundedRegs63 arrL F)
      (let R := rawTables l (cellsLayout W arrL) consumed
       let sizeId := some (ArrayNative.arrOpWrapperId l 2)
       Src.NatMap.ofList (consumed.funs.toList.map fun (f, fd) =>
         (f, Rt.NatCells.immVarsOf (R.varWidth f) fd sizeId))) =
      cellTables l (cellsLayout W arrL) consumed
      { slow with
        library := (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains
        inc := some l.incWrapper
        dec := some l.decWrapper
        freeLeaf := some (ArrayNative.freeLeafId l)
        unique := some (ArrayUniq.ensureUniqId l (.packed .w64)) }
      (boundedRegs arrL F) (boundedRegs63 arrL F) := rfl
  rw [hrg]
  simp only [parFindSomeRange_eq, hrb, functionsNatCellsPar_eq]
  rfl

/-- Parallel compiled fast path for `lowerFunctions`. -/
def lowerFunctionsFast (F : Fir.Program) (l : Layout) (arrL : Raw.ArrLayout) (W : WordDefs.WordDefs)
    (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) (n : Nat) :
    Except String (List Lir.Func) :=
  let lib := reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)
  let effL := cellsLayout W arrL
  lowerFunctionsWith F l arrL W consumed slow n lib effL

@[csimp] theorem lowerFunctions_eq_fast : @lowerFunctions = @lowerFunctionsFast := by
  funext F l arrL W consumed slow n
  exact lowerFunctions_eq_with F l arrL W consumed slow n

end IxCC.Cfg.Rc.NatCells
