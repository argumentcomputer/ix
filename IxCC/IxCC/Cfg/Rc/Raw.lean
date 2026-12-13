import IxCC.Cfg.Rc.Syntax
import IxCC.Rt.Lower
import IxCC.Rt.Rc.Array.Kind
import IxCC.Fir.Shape
import IxCC.Fir.ShapeInfer

/-!
# Raw 64-bit words on the reference-counted route (`Cfg.Rc.Raw`)

Design note `plans/ONE-PIPELINE.md`, sections 2.4 and 2.5 (lane `rc-raw-words`).

A register of a function is *raw* when it holds the untagged 64-bit word `n` of a `UInt64`
(`n < 2^64`) instead of the tagged immediate `2n + 1`, which exists only below `2^63`. Raw
registers have no tag operation and no `natOverflow` test, so a `UInt64` computation runs over
its whole range. The layout (`RawLayout`, on `Program.raw`) is a function of the checked shape
certificate: `infer` proposes the registers whose shape's native slot is the 64-bit raw word
(`Shape.slot σ = .raw .w64`) and demotes, until `rawOk` holds, every one that meets a position
that reads a tagged word. Nothing in it is trusted.

**What the native lowering relies on is `rawOk`**, which `Cfg.Rc.Native.lowerAuto` checks: a raw
register is read only by a 64-bit word operation, by a copy into a raw register, as the
argument of a raw parameter (of a block, a callee or a tail callee) and by the return of a
function whose result is raw; it is written only by those, by a call of a function whose result
is raw, and as a raw parameter. An exported function has no raw parameter and no raw result.
So every other construct reads and writes tagged words exactly as before, and the value a raw
register holds is always a `Nat` literal below `2^64`: a word operation's result is one, and
each flow into a raw position carries one. The soundness of the layout rests on this check and
on the primitives' meaning, not on the shape certificate.

The tables the lowering reads (`Rt.Lower.Tables.rawVar`, `rawParams`, `rawRet`) come from the
layout by `rawTables`. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc
open IxCC.Fir (Arg)

namespace Raw

/-- The raw flags of block `b`'s parameters in function `f` of `C` (block 0: the function's). -/
def paramsOf (L : RawLayout) (C : Cfg.Program) (f b : Nat) : List Bool :=
  match C.fun? f with
  | some fd =>
    match fd.blocks[b]? with
    | some blk => blk.params.map fun p => L.isRaw f p.1
    | none => []
  | none => []

/-- The lowering's tables with a raw layout over the program `C` it lowers. -/
def rawTables (L : RawLayout) (C : Cfg.Program) (T : Rt.Lower.Tables) : Rt.Lower.Tables :=
  { T with
    rawVar := L.isRaw
    rawParams := paramsOf L C
    rawRet := L.retRaw }

/-! ## The native flow check -/

/-- An argument may flow to a position whose raw flag is `r`: a register only when its own flag
is `r`. A literal fits either (at a raw position the lowering takes it below `2^64` and fails
with `natOverflow` otherwise); `□` and a string literal never reach a raw register (the lowering
of a raw position fails on them). -/
def argFits (R : Nat → Bool) (r : Bool) : Arg → Bool
  | .var y => R y == r
  | _ => true

/-- Arguments at positions with the given flags (a missing flag is `false`), in the order
`Rt.Lower.operandsAt` reads them. -/
def argsFit (R : Nat → Bool) : List Bool → List Arg → Bool
  | _, [] => true
  | rs, a :: as => argFits R (rs.headD false) a && argsFit R rs.tail as

/-- A binding's flows. -/
def instrOk (L : RawLayout) (C : Cfg.Program) (f : Nat) : Cfg.Instr → Bool
  | .bind _ (.fir (.prim (.word .w64 _) _)) => true
  | .bind x (.fir (.arg a)) => argFits (L.isRaw f) (L.isRaw f x) a
  | .bind x (.fir (.call g as)) =>
    argsFit (L.isRaw f) (paramsOf L C g 0) as && (L.isRaw f x == L.retRaw g)
  | .bind x rhs => !L.isRaw f x && (Cfg.Check.rhsVars rhs).all fun y => !L.isRaw f y

/-- An edge's arguments against its target block's parameters. -/
def edgeOk (L : RawLayout) (C : Cfg.Program) (f : Nat) (e : Cfg.Edge) : Bool :=
  argsFit (L.isRaw f) (paramsOf L C f e.target) e.args

/-- A terminator's flows. -/
def termOk (L : RawLayout) (C : Cfg.Program) (f : Nat) : Cfg.Term → Bool
  | .jump e => edgeOk L C f e
  | .switch x alts d => !L.isRaw f x && (alts.map (·.2) ++ d.toList).all (edgeOk L C f)
  | .ret a => argFits (L.isRaw f) (L.retRaw f) a
  | .tcall g as => argsFit (L.isRaw f) (paramsOf L C g 0) as && (L.retRaw g == L.retRaw f)
  | .trap => true

def blockOk (L : RawLayout) (C : Cfg.Program) (f : Nat) (b : Cfg.Block) : Bool :=
  b.body.all (instrOk L C f) && termOk L C f b.term

/-- An exported function has no raw parameter and no raw result. -/
def exportOk (L : RawLayout) (C : Cfg.Program) (f : Nat) : Bool :=
  (paramsOf L C f 0).all (· == false) && !L.retRaw f

/-- An instruction that touches a heap cell: an allocation of a constructor with fields, a
projection other than the `Nat` successor's, or a call of a runtime procedure past the
increment and decrement markers (`size`, `size + 1`): before consumption the reset and reuse
markers (`size + 2`, `size + 3`), after it the allocation, reset and reuse wrappers. -/
def heapInstr (C : Cfg.Program) : Cfg.Instr → Bool
  | .bind _ (.alloc c _ _) => c.arity != 0
  | .bind _ (.proj _ c _) => C.known.natSucc != some c
  | .bind _ (.fir (.call g _)) => decide (C.size + 2 ≤ g)
  | _ => false

/-- Whether the layout gives function `f` a raw register or a raw result. -/
def hasRaw (L : RawLayout) (f : Nat) : Bool := !(L.vars.getD f []).isEmpty || L.retRaw f

/-- A function with a raw register or result has no heap-cell instruction. (Raw registers in
functions that allocate are a later step: their proofs would thread the raw relation through
every heap construct.) -/
def heapFree (C : Cfg.Program) (fd : Cfg.Fun) : Bool :=
  fd.blocks.all fun b => b.body.all fun i => !heapInstr C i

/-- An instruction a function with a raw register may hold, in this step: a 64-bit word
operation on the raw path (a raw destination or a raw operand), a copy into a raw register, the
`Nat` successor's projection, a call of a program function. Everything else (a heap-cell
instruction, an increment or decrement marker, a tagged copy, a tagged primitive) is excluded,
so the physical proofs need no agreement of raw registers across `instr_sim` (a widening for
later). -/
def rawFnInstr (L : RawLayout) (C : Cfg.Program) (f : Nat) : Cfg.Instr → Bool
  | .bind x (.fir (.prim (.word .w64 _) as)) => L.isRaw f x || as.any fun
    | .var y => L.isRaw f y
    | _ => false
  | .bind x (.fir (.arg _)) => L.isRaw f x
  | .bind _ (.proj _ c _) => C.known.natSucc == some c
  | .bind _ (.fir (.call g _)) => decide (g < C.size)
  | _ => false

/-- A heap-cell instruction is never one a function with a raw register may hold. -/
theorem rawFnInstr_heap {L : RawLayout} {C : Cfg.Program} {f : Nat} :
    ∀ {i : Cfg.Instr}, heapInstr C i = true → rawFnInstr L C f i = false
  | .bind _ (.alloc _ _ _), _ => rfl
  | .bind _ (.proj _ c _), h => by
    cases hc : C.known.natSucc == some c <;> simp_all [heapInstr, rawFnInstr, bne]
  | .bind _ (.fir (.call g _)), h => by
    simp only [heapInstr, decide_eq_true_eq] at h
    simp only [rawFnInstr]
    exact decide_eq_false (Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right C.size 2) h))
  | .bind _ (.fir (.arg _)), h => by simp [heapInstr] at h
  | .bind _ (.fir (.prim _ _)), h => by simp [heapInstr] at h
  | .bind _ (.fir (.ctor _ _)), h => by simp [heapInstr] at h
  | .bind _ (.fir (.proj _ _ _)), h => by simp [heapInstr] at h

/-- Every instruction of the function is one a function with a raw register may hold. -/
def rawFree (L : RawLayout) (C : Cfg.Program) (f : Nat) (fd : Cfg.Fun) : Bool :=
  fd.blocks.all fun b => b.body.all (rawFnInstr L C f)

/-- One function's part of the check. -/
def funOk (L : RawLayout) (C : Cfg.Program) (f : Nat) (fd : Cfg.Fun) : Bool :=
  fd.blocks.all (blockOk L C f) && (!hasRaw L f || rawFree L C f fd)

/-- **The native flow check of a raw layout over the program it lowers.** No function returns a
raw word yet (`rets` is empty): a result goes tagged, which is a later step. -/
def rawOk (L : RawLayout) (C : Cfg.Program) : Bool :=
  (List.range C.size).all (fun f =>
    match C.fun? f with
    | some fd => funOk L C f fd
    | none => true) &&
  C.exports.all (exportOk L C) && L.rets.isEmpty


/-! ## The untrusted producer -/

/-- A shape held natively as a 64-bit raw word. -/
def raw64 (σ : Shape.Shape) : Bool := σ.slot == .raw .w64

mutual
/-- The join points of a body with their parameters. -/
def joinParams : Fir.Code → List (Fir.JoinId × List Fir.Var)
  | .bind _ _ k => joinParams k
  | .jp j ps _ b k => (j, ps) :: joinParams b ++ joinParams k
  | .case _ alts d => joinParamsAlts alts ++ joinParamsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => []
def joinParamsAlts : List Fir.Alt → List (Fir.JoinId × List Fir.Var)
  | [] => []
  | .mk _ b :: rest => joinParams b ++ joinParamsAlts rest
def joinParamsOpt : Option Fir.Code → List (Fir.JoinId × List Fir.Var)
  | none => []
  | some c => joinParams c
end

/-- The registers of one function whose shape is a 64-bit word: its variables, its parameters
and its join points' parameters by position. -/
def seedFun (fd : Fir.Fun) (fs : Fir.Shape.FunShapes) : List Nat :=
  let ps := (fd.params.zip fs.params).filterMap fun (p, σ) => if raw64 σ then some p.1 else none
  let vs := fs.vars.toList.filterMap fun (x, σ) => if raw64 σ then some x else none
  let js := (joinParams fd.body).flatMap fun (j, xs) =>
    (xs.zip (fs.join j)).filterMap fun (x, σ) => if raw64 σ then some x else none
  ps ++ vs ++ js

/-- The proposal before demotion. -/
def seed (F : Fir.Program) (sc : Fir.Shape.ShapeCert) : RawLayout :=
  { vars := Src.NatMap.ofList (F.funList.map fun (f, fd) => (f, seedFun fd (sc.fn f)))
    rets := [] }

/-- What one violated flow demotes: registers of a function, and functions whose result goes
tagged. -/
structure Demote where
  vars : List (Nat × Nat) := []
  rets : List Nat := []

def Demote.append (a b : Demote) : Demote := ⟨a.vars ++ b.vars, a.rets ++ b.rets⟩

/-- At a position with flag `r` an argument that does not fit: demote the raw side (the register
if it is raw, else the position, which is the parameter `p` when the position names one). -/
def demoteArg (P : Program) (f : Nat) (r : Bool) (param : Option (Nat × Nat)) (a : Arg) : Demote :=
  if argFits (P.raw.isRaw f) r a then {} else
    match a with
    | .var y => if P.raw.isRaw f y then { vars := [(f, y)] } else
      match param with
      | some fp => { vars := [fp] }
      | none => {}
    | _ => {}

def demoteArgs (P : Program) (f : Nat) (g : Nat) (ps : List Nat) (rs : List Bool) : List Arg → Demote
  | [] => {}
  | a :: as => (demoteArg P f (rs.headD false) ((ps.head?).map (g, ·)) a).append
      (demoteArgs P f g ps.tail rs.tail as)

/-- The parameters of block `b` of function `g`. -/
def paramNames (P : Program) (g b : Nat) : List Nat :=
  match P.base.fun? g with
  | some fd => match fd.blocks[b]? with
    | some blk => blk.params.map (·.1)
    | none => []
  | none => []

def demoteInstr (P : Program) (f : Nat) : Cfg.Instr → Demote
  | .bind _ (.fir (.prim (.word .w64 _) _)) => {}
  | .bind x (.fir (.arg a)) =>
    let r := P.raw.isRaw f x
    if argFits (P.raw.isRaw f) r a then {} else
      match a with
      | .var y => if r then { vars := [(f, x)] } else { vars := [(f, y)] }
      | _ => {}
  | .bind x (.fir (.call g as)) =>
    let d := demoteArgs P f g (paramNames P g 0) (paramsOf P.raw P.base g 0) as
    if P.raw.isRaw f x == P.raw.retRaw g then d
    else d.append (if P.raw.isRaw f x then { vars := [(f, x)] } else { rets := [g] })
  | .bind x rhs =>
    { vars := (if P.raw.isRaw f x then [(f, x)] else []) ++
        ((Cfg.Check.rhsVars rhs).filter (P.raw.isRaw f)).map (f, ·) }

def demoteTerm (P : Program) (f : Nat) : Cfg.Term → Demote
  | .jump e => demoteArgs P f f (paramNames P f e.target) (paramsOf P.raw P.base f e.target) e.args
  | .switch x alts d =>
    let es := (alts.map (·.2) ++ d.toList).foldl (fun acc e =>
      acc.append (demoteArgs P f f (paramNames P f e.target) (paramsOf P.raw P.base f e.target) e.args)) {}
    if P.raw.isRaw f x then es.append { vars := [(f, x)] } else es
  | .ret a =>
    if argFits (P.raw.isRaw f) (P.raw.retRaw f) a then {} else
      if P.raw.retRaw f then { rets := [f] } else
        match a with
        | .var y => { vars := [(f, y)] }
        | _ => {}
  | .tcall g as =>
    let d := demoteArgs P f g (paramNames P g 0) (paramsOf P.raw P.base g 0) as
    if P.raw.retRaw g == P.raw.retRaw f then d
    else d.append { rets := [if P.raw.retRaw g then g else f] }
  | .trap => {}

def demoteExport (P : Program) (f : Nat) : Demote :=
  { vars := (paramNames P f 0).filter (P.raw.isRaw f) |>.map (f, ·)
    rets := if P.raw.retRaw f then [f] else [] }

/-- A function with an instruction `rawFnInstr` excludes loses every raw register and its raw
result. -/
def demoteHeap (P : Program) (f : Nat) (fd : Cfg.Fun) : Demote :=
  if rawFree P.raw P.base f fd then {} else
    { vars := (P.raw.vars.getD f []).map (f, ·), rets := if P.raw.retRaw f then [f] else [] }

def demotions (P : Program) : Demote :=
  let funs := (List.range P.base.size).foldl (fun acc f =>
    match P.base.fun? f with
    | some fd => (fd.blocks.foldl (fun acc b =>
        (b.body.foldl (fun acc i => acc.append (demoteInstr P f i)) acc).append (demoteTerm P f b.term))
          acc).append (demoteHeap P f fd)
    | none => acc) {}
  P.base.exports.foldl (fun acc f => acc.append (demoteExport P f)) funs

def removeDemoted (L : RawLayout) (d : Demote) : RawLayout :=
  { vars := d.vars.foldl (fun m (f, x) => m.insert f ((m.getD f []).filter (· != x))) L.vars
    rets := L.rets.filter fun f => !d.rets.contains f }

/-- Demote until no flow is violated (each round with a violation removes at least one entry). -/
def settle : Nat → Program → Program
  | 0, P => P
  | fuel + 1, P =>
    let d := demotions P
    if d.vars.isEmpty && d.rets.isEmpty then P else settle fuel { P with raw := removeDemoted P.raw d }

/-- **The producer**: the shape certificate's 64-bit word positions, demoted until the native
flow check holds; the empty layout if it does not settle. -/
def infer (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (P : Program) : RawLayout :=
  let start := seed F sc
  let fuel := start.rets.length + (start.vars.toList.map (·.2.length)).foldl (· + ·) 0 + 1
  let settled := settle fuel { P with raw := start }
  if rawOk settled.raw settled.base then settled.raw else {}

/-- **The candidate with its raw layout**: `infer` over the shape certificate the producer infers
and checks (`Fir.ShapeInfer.run`). The replay recomputes it; nothing in it is trusted, since the
native lowering checks `rawOk`. -/
def withLayout (F : Fir.Program) (P : Program) : Program :=
  { P with raw := infer F (Fir.ShapeInfer.run F).1 P }

/-! ## Width-Parametric Raw Scalars & Static Array `ElemKind` Layout (`ArrLayout`)

Extends `Cfg.Rc.Raw` for the certified RC array route (`Cfg.Rc.ArrayNative` / `ArrayInline`):
* Width-indexed raw scalar registers (`UInt8` / `UInt16` / `UInt32` / `UInt64`) with internal
  raw returns and inline `retag`/`untag` boundary coercions (zero demotion of hot scalars);
* Static `Rt.Rc.Array.ElemKind` per array variable certified by kernel-reducible
  `Fir.Shape.check F L.cert` + `Fir.ShapeInfer.flowsOkArr F L.cert` + `arrLayoutOk F L`. -/

/-- Convert a `Shape.ElemKind` (`Src.Width`) into the physical `Rt.Rc.Array.ElemKind` (`X86.Width`). -/
def shapeElemKindToRt : Shape.ElemKind → Rt.Rc.Array.ElemKind
  | .boxed => .boxed
  | .packed .w8 => .packed .w8
  | .packed .w16 => .packed .w16
  | .packed .w32 => .packed .w32
  | .packed .w64 => .packed .w64

/-- Certified static array `ElemKind` and width-indexed raw scalar layout for a `Fir.Program`. -/
structure ArrLayout where
  cert : Fir.Shape.ShapeCert := {}
  /-- Raw fixed-width scalar registers per function (`f ↦ x ↦ w`). -/
  vars : Src.NatMap (Src.NatMap Src.Width) := .leaf
  /-- Raw fixed-width scalar return width for internal (non-exported) functions (`f ↦ w`). -/
  rets : Src.NatMap Src.Width := .leaf
  deriving Inhabited

namespace ArrLayout

def varWidth (L : ArrLayout) (f x : Nat) : Option Src.Width :=
  (L.vars.getD f .leaf).get? x

def retWidth (L : ArrLayout) (f : Nat) : Option Src.Width :=
  L.rets.get? f

/-- Whether raw register `x` of `f` holds a natural its shape does not bound below its width
(an unbounded natural at width 64): its `natAdd`/`natMul` are overflow-checked. -/
def checkedVar (L : ArrLayout) (f x : Nat) : Bool :=
  match L.varWidth f x with
  | some w => !((L.cert.fn f).var x).le (.natLt w.size)
  | none => false

def shapeArrKind : Shape.Shape → Rt.Rc.Array.ElemKind
  | .arr e _ => shapeElemKindToRt e.elemKind
  | _ => .boxed

def arrKind (L : ArrLayout) (f x : Nat) : Rt.Rc.Array.ElemKind :=
  shapeArrKind ((L.cert.fn f).var x)

def argArrKind (L : ArrLayout) (f : Nat) (a : Fir.Arg) : Rt.Rc.Array.ElemKind :=
  shapeArrKind (Fir.Shape.argShape (L.cert.fn f) a)

def arrRetKind (L : ArrLayout) (f : Nat) : Rt.Rc.Array.ElemKind :=
  shapeArrKind (L.cert.fn f).ret

end ArrLayout

/-- Whether `alts` is a non-empty list of pure `Nat` (`natZero` / `natSucc`) case alternatives
with distinct `natZero` and `natSucc` keys. -/
def isNatCaseAlts (K : Lam.Known) (alts : List Fir.Alt) : Bool :=
  K.natZero != K.natSucc && !alts.isEmpty &&
    alts.all fun a => K.natZero == some a.key || K.natSucc == some a.key

mutual
/-- Collect variables used as a non-`Nat` `.case` scrutinee in `c`. Pure `Nat` `.case`
scrutinees (`isNatCaseAlts`) and `.proj _ natSucc 0` targets lower directly on raw words. -/
def nonNatSwitchVars (K : Lam.Known) : Fir.Code → Src.NatSet → Src.NatSet
  | .bind _ _ k, s => nonNatSwitchVars K k s
  | .jp _ _ _ b k, s => nonNatSwitchVars K k (nonNatSwitchVars K b s)
  | .case x alts d, s =>
    let s1 := if isNatCaseAlts K alts then s else s.insert x
    nonNatSwitchOpt K d (nonNatSwitchAlts K alts s1)
  | .jmp .., s | .ret _, s | .tcall .., s | .trap, s => s

def nonNatSwitchAlts (K : Lam.Known) : List Fir.Alt → Src.NatSet → Src.NatSet
  | [], s => s
  | .mk _ b :: rest, s => nonNatSwitchAlts K rest (nonNatSwitchVars K b s)

def nonNatSwitchOpt (K : Lam.Known) : Option Fir.Code → Src.NatSet → Src.NatSet
  | none, s => s
  | some c, s => nonNatSwitchVars K c s
end

/-- Check that an array primitive binding's static `ElemKind` matches its operand/element shapes. -/
def arrPrimConsistent (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (fs : Fir.Shape.FunShapes)
    (x : Fir.Var) (op : Src.ArrOp) (as : List Fir.Arg) : Bool :=
  let kx := ArrLayout.shapeArrKind (fs.var x)
  match op, as with
  | .empty, [_] => true
  | .replicate, [_, v] =>
    match kx with
    | .boxed => true
    | .packed pw =>
      let w : Src.Width := match pw with | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64
      (Fir.Shape.argShape fs v).le (.natLt w.size)
  | .size, [_] => true
  | .get, [a, _] =>
    match ArrLayout.shapeArrKind (Fir.Shape.argShape fs a) with
    | .boxed => true
    | .packed _ => true
  | .set, [a, _, v] =>
    let ka := ArrLayout.shapeArrKind (Fir.Shape.argShape fs a)
    ka == kx &&
      match ka with
      | .boxed => true
      | .packed pw =>
        let w : Src.Width := match pw with | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64
        (Fir.Shape.argShape fs v).le (.natLt w.size)
  | .push, [a, v] =>
    let ka := ArrLayout.shapeArrKind (Fir.Shape.argShape fs a)
    ka == kx &&
      match ka with
      | .boxed => true
      | .packed pw =>
        let w : Src.Width := match pw with | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64
        (Fir.Shape.argShape fs v).le (.natLt w.size)
  | .pop, [a] | .extract, [a, _, _] =>
    ArrLayout.shapeArrKind (Fir.Shape.argShape fs a) == kx
  | .append, [a, b] | .copySlice, [a, _, b, _, _] =>
    ArrLayout.shapeArrKind (Fir.Shape.argShape fs a) == kx &&
      ArrLayout.shapeArrKind (Fir.Shape.argShape fs b) == kx
  | .ofList, [xs] =>
    match kx with
    | .boxed => true
    | .packed pw =>
      match Fir.Shape.argShape fs xs with
      | .data d =>
        match Fir.Shape.listDataElem? F sc d with
        | some e => shapeElemKindToRt e.elemKind == .packed pw
        | none => false
      | _ => false
  | .toList, [_] => true
  | .toLimbs, [_] => kx == .packed .w64
  | .ofLimbs, [a] => ArrLayout.shapeArrKind (Fir.Shape.argShape fs a) == .packed .w64
  | _, _ => false

mutual
def arrCodeConsistent (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (fs : Fir.Shape.FunShapes) :
    Fir.Code → Bool
  | .bind x (.prim (.arr op) as) k =>
    arrPrimConsistent F sc fs x op as && arrCodeConsistent F sc fs k
  | .bind _ _ k => arrCodeConsistent F sc fs k
  | .jp _ _ _ b k => arrCodeConsistent F sc fs b && arrCodeConsistent F sc fs k
  | .case _ alts d => arrAltsConsistent F sc fs alts && arrOptConsistent F sc fs d
  | .jmp .. | .ret _ | .tcall .. | .trap => true

def arrAltsConsistent (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (fs : Fir.Shape.FunShapes) :
    List Fir.Alt → Bool
  | [] => true
  | .mk _ b :: rest => arrCodeConsistent F sc fs b && arrAltsConsistent F sc fs rest

def arrOptConsistent (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (fs : Fir.Shape.FunShapes) :
    Option Fir.Code → Bool
  | none => true
  | some c => arrCodeConsistent F sc fs c
end

mutual
/-- The first binding of a body to `toLimbs` or `ofLimbs` whose limb array the certificate does
not give packed 64-bit words (`arrPrimConsistent` refuses it), as `(x, op)`. -/
def natRepRefusedCode (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (fs : Fir.Shape.FunShapes) :
    Fir.Code → Option (Fir.Var × Src.ArrOp)
  | .bind x (.prim (.arr op) as) k =>
    match op with
    | .toLimbs | .ofLimbs =>
      if arrPrimConsistent F sc fs x op as then natRepRefusedCode F sc fs k else some (x, op)
    | _ => natRepRefusedCode F sc fs k
  | .bind _ _ k => natRepRefusedCode F sc fs k
  | .jp _ _ _ b k => (natRepRefusedCode F sc fs b).orElse fun _ => natRepRefusedCode F sc fs k
  | .case _ alts d =>
    (natRepRefusedAlts F sc fs alts).orElse fun _ => natRepRefusedOpt F sc fs d
  | .jmp .. | .ret _ | .tcall .. | .trap => none

def natRepRefusedAlts (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (fs : Fir.Shape.FunShapes) :
    List Fir.Alt → Option (Fir.Var × Src.ArrOp)
  | [] => none
  | .mk _ b :: rest =>
    (natRepRefusedCode F sc fs b).orElse fun _ => natRepRefusedAlts F sc fs rest

def natRepRefusedOpt (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (fs : Fir.Shape.FunShapes) :
    Option Fir.Code → Option (Fir.Var × Src.ArrOp)
  | none => none
  | some c => natRepRefusedCode F sc fs c
end

/-- Why `arrLayoutOk F L` fails, when the cause is a `Nat` representation binding: the trivial
layout boxes every array, so it never passes on a program that uses `toLimbs` or `ofLimbs`. -/
def natRepRefusal (F : Fir.Program) (L : ArrLayout) : Option String :=
  F.funs.toList.findSome? fun (f, fd) =>
    (natRepRefusedCode F L.cert (L.cert.fn f) fd.body).map fun (x, op) =>
      s!"the natRep binding x{x} := {op.name} of f{f} is not a packed 64-bit limb array"

/-- The refusal of a layout that `arrLayoutOk` declines, naming the `Nat` representation binding
when there is one. -/
def arrLayoutRefusal (F : Fir.Program) (L : ArrLayout) : String :=
  match natRepRefusal F L with
  | some why => s!"verified array layout check declined: {why}"
  | none => "verified array layout check declined"

/-- Whether a value of shape `σ` may live in a raw register of width `w`: a natural below
`w.size`, or (at width 64 only) any natural. A 64-bit register's natural is below `2^64` by
construction instead: every `natAdd`/`natMul` into it is overflow-checked and fails with
`natOverflow` at `2^64`, and every other way of writing it yields a 64-bit word. -/
def natFitOk (σ : Shape.Shape) (w : Src.Width) : Bool :=
  σ.le (.natLt w.size) || (w == .w64 && σ.le .nat)

/-- The raw width a register or result of shape `σ` is proposed at: the bound's width, or 64
bits for an unbounded natural. -/
def rawWidthOf (σ : Shape.Shape) : Option Src.Width :=
  match σ.slot with
  | .raw w => if σ.le (.natLt w.size) then some w else none
  | _ => if σ.le .nat then some .w64 else none

/-- Whether a parameter shape of an exported function makes no representation or shape assumption. -/
def exportParamShapeOk (_tbl : Array Bool) (σ : Shape.Shape) : Bool :=
  σ == .any

/-- Kernel-reducible soundness check for an `ArrLayout` over `F`:
1. `Fir.Shape.check F L.cert = true` (every variable/param/join/ret obeys `ValOk`);
2. `Fir.ShapeInfer.flowsOkArr F L.cert = true` (packed arrays never cross into mismatched kinds);
3. Every raw scalar register/return width `w` is justified by its shape (`natFitOk`: a bound
   below `w.size`, or any `Nat` at width 64, whose arithmetic the lowering overflow-checks) and
   never collides with a non-`Nat` `.case` scrutinee;
4. Exported functions have tagged SysV scalar ABI and no packed-array parameter assumptions;
5. Every array primitive has consistent static `ElemKind` and fitting element shapes. -/
def arrLayoutOk (F : Fir.Program) (L : ArrLayout) : Bool :=
  let tbl := Fir.ShapeInfer.allBoxedTable L.cert
  Fir.Shape.check F L.cert &&
  Fir.ShapeInfer.flowsOkArr F L.cert &&
  F.funs.toList.all (fun (f, fd) =>
    let fs := L.cert.fn f
    let bad := nonNatSwitchVars F.known fd.body .leaf
    let vm := L.vars.getD f .leaf
    let varsOk := vm.toList.all fun (x, w) =>
      !bad.contains x && natFitOk (fs.var x) w
    let retOk := match L.retWidth f with
      | none => true
      | some w => !F.exports.contains f && natFitOk fs.ret w
    varsOk && retOk && arrCodeConsistent F L.cert fs fd.body) &&
  F.exports.all fun f =>
    match F.fun? f with
    | none => true
    | some fd =>
      let fs := L.cert.fn f
      (L.retWidth f).isNone &&
        fd.params.all fun p => (L.varWidth f p.1).isNone && exportParamShapeOk tbl (fs.var p.1)

/-- Empty/boxed fallback `ArrLayout` (every register tagged, every array `.boxed`). It passes
`arrLayoutOk` on a program without `toLimbs`/`ofLimbs`; on one with them it never does, since
their limb arrays must be packed 64-bit words (`arrPrimConsistent`), and the lowering then
refuses with the binding named (`arrLayoutRefusal`). -/
def trivialArrLayout (F : Fir.Program) : ArrLayout :=
  { cert := Fir.ShapeInfer.trivial F }

/-! ### Per-function repair of a certificate (untrusted)

When the inferred certificate fails `arrLayoutOk`'s certificate checks, only the functions that
fail lose their shapes, instead of the whole program. Nothing here is trusted: the result is
re-validated by `arrLayoutOk` (`ArrayNative.verifiedArrLayout`, `ArrayInline.lowerNative`). -/

mutual
/-- The functions a body calls or tail-calls. -/
def calleesCode : Fir.Code → List Fir.FunId
  | .bind _ (.call g _) k => g :: calleesCode k
  | .bind _ _ k => calleesCode k
  | .jp _ _ _ b k => calleesCode b ++ calleesCode k
  | .case _ alts d => calleesAlts alts ++ calleesOpt d
  | .tcall g _ => [g]
  | .jmp .. | .ret _ | .trap => []
def calleesAlts : List Fir.Alt → List Fir.FunId
  | [] => []
  | .mk _ b :: rest => calleesCode b ++ calleesAlts rest
def calleesOpt : Option Fir.Code → List Fir.FunId
  | none => []
  | some c => calleesCode c
end

mutual
/-- The bindings `x := call g _` of a body, as `(x, g)`. -/
def callBinds : Fir.Code → List (Fir.Var × Fir.FunId)
  | .bind x (.call g _) k => (x, g) :: callBinds k
  | .bind _ _ k => callBinds k
  | .jp _ _ _ b k => callBinds b ++ callBinds k
  | .case _ alts d => callBindsAlts alts ++ callBindsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => []
def callBindsAlts : List Fir.Alt → List (Fir.Var × Fir.FunId)
  | [] => []
  | .mk _ b :: rest => callBinds b ++ callBindsAlts rest
def callBindsOpt : Option Fir.Code → List (Fir.Var × Fir.FunId)
  | none => []
  | some c => callBinds c
end

mutual
/-- The functions a body tail-calls. -/
def tcallees : Fir.Code → List Fir.FunId
  | .bind _ _ k => tcallees k
  | .jp _ _ _ b k => tcallees b ++ tcallees k
  | .case _ alts d => tcalleesAlts alts ++ tcalleesOpt d
  | .tcall g _ => [g]
  | .jmp .. | .ret _ | .trap => []
def tcalleesAlts : List Fir.Alt → List Fir.FunId
  | [] => []
  | .mk _ b :: rest => tcallees b ++ tcalleesAlts rest
def tcalleesOpt : Option Fir.Code → List Fir.FunId
  | none => []
  | some c => tcallees c
end

/-- The shapes of a function that state nothing: every parameter, variable, join parameter and
the result `any`. Every rule of the checker has an `any` conclusion, so such a function checks
as soon as each function it calls takes `any` parameters. -/
def genericFunShapes (fd : Fir.Fun) : Fir.Shape.FunShapes :=
  { params := fd.params.map fun _ => .any
    joins := (joinParams fd.body).foldl (init := .leaf) fun m (j, xs) =>
      m.insert j (xs.map fun _ => .any) }

/-- `fs` with its parameters (declared and as variables) at `any`. -/
def anyParams (fd : Fir.Fun) (fs : Fir.Shape.FunShapes) : Fir.Shape.FunShapes :=
  { fs with
    params := fd.params.map fun _ => .any
    vars := fd.params.foldl (init := fs.vars) fun m p => m.insert p.1 .any }

/-- Function `f`'s part of `arrLayoutOk`'s certificate checks (the raw registers aside): its
shapes check, its flows keep packed element kinds, its array primitives agree with their static
element kinds, and an export's parameters are `any`. -/
def funCertOk (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (tbl : Array Bool) (f : Nat)
    (fd : Fir.Fun) : Bool :=
  let fs := sc.fn f
  Fir.Shape.funOk F sc f fd &&
    Fir.ShapeInfer.codeFlowsData F sc tbl fs fd.body &&
    arrCodeConsistent F sc fs fd.body &&
    (!F.exports.contains f || fd.params.all fun p => exportParamShapeOk tbl (fs.var p.1))

/-- The narrowest widening of a failing function: the results of its calls into functions
whose result does not fit, and its own result where a tail call's does not fit, become `any`.
`none` when nothing widens, so the function must become generic instead. -/
def widenCalls (sc : Fir.Shape.ShapeCert) (fd : Fir.Fun) (fs : Fir.Shape.FunShapes) :
    Option Fir.Shape.FunShapes :=
  let xs := (callBinds fd.body).filter fun (x, g) =>
    fs.var x != .any && !((sc.fn g).ret.le (fs.var x))
  let retBad := fs.ret != .any && (tcallees fd.body).any fun g => !((sc.fn g).ret.le fs.ret)
  if xs.isEmpty && !retBad then none
  else some
    { fs with
      vars := xs.foldl (init := fs.vars) fun m (x, _) => m.insert x .any
      ret := if retBad then .any else fs.ret }

/-- One round over the failing functions `bad`: each is widened at its calls if that changes
it, else made generic, and then every callee of a generic function takes `any` parameters.
The flag is whether anything changed. -/
def repairRound (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (bad : List (Nat × Fir.Fun)) :
    Fir.Shape.ShapeCert × Bool :=
  let (sc1, generic, changed) := bad.foldl (init := (sc, ([] : List Fir.Fun), false))
    fun (c, gs, ch) (f, fd) =>
      match widenCalls c fd (c.fn f) with
      | some fs => ({ c with funs := c.funs.insert f fs }, gs, true)
      | none =>
        let g := genericFunShapes fd
        let cur := c.fn f
        let already := cur.params.all (· == .any) && cur.ret == .any &&
          cur.vars.toList.all (·.2 == .any) && cur.joins.toList.all (·.2.all (· == .any))
        let ch' := ch || !already
        ({ c with funs := c.funs.insert f g }, fd :: gs, ch')
  let sc2 := (generic.flatMap fun fd => calleesCode fd.body).foldl (init := sc1) fun c g =>
    match F.fun? g with
    | some gd => { c with funs := c.funs.insert g (anyParams gd (c.fn g)) }
    | none => c
  (sc2, changed)

/-- Repair rounds until every function passes `funCertOk`; `none` when the data table fails,
when a round changes nothing, or when the fuel runs out. -/
def repairLoop (F : Fir.Program) : Nat → Fir.Shape.ShapeCert → Option Fir.Shape.ShapeCert
  | 0, _ => none
  | fuel + 1, sc =>
    let tbl := Fir.ShapeInfer.allBoxedTable sc
    if !(Fir.Shape.wfOk sc && Fir.ShapeInfer.allBoxedTableOk sc tbl) then none
    else
      let bad := F.funs.toList.filter fun (f, fd) => !funCertOk F sc tbl f fd
      if bad.isEmpty then some sc
      else
        let (sc', changed) := repairRound F sc bad
        if changed then repairLoop F fuel sc' else none

/-- **The certificate with only its failing functions demoted.** Each round that does not stop
widens a variable or a result to `any` or makes a function generic, so the number of positions
bounds the rounds. -/
def repairCert (F : Fir.Program) (sc : Fir.Shape.ShapeCert) : Option Fir.Shape.ShapeCert :=
  let positions := F.funs.toList.foldl (init := 1) fun n (_, fd) =>
    n + fd.params.length + fd.vars + 2
  repairLoop F positions sc

/-- The raw layout a checked certificate allows: each register and result proposed on its own
(`varsOk`, `retOk`), with nothing raw at an export. -/
def layoutOfCert (F : Fir.Program) (sc : Fir.Shape.ShapeCert) : ArrLayout :=
  let (vars, rets) := F.funs.toList.foldl
    (init := ((.leaf : Src.NatMap (Src.NatMap Src.Width)), (.leaf : Src.NatMap Src.Width)))
    fun (vmAll, rmAll) (f, fd) =>
      let fs := sc.fn f
      let isExp := F.exports.contains f
      let expPs : Src.NatSet :=
        if isExp then Src.NatSet.ofList (fd.params.map (·.1)) else .leaf
      let bad := nonNatSwitchVars F.known fd.body expPs
      let addIfRaw (m : Src.NatMap Src.Width) (x : Fir.Var) (σ : Shape.Shape) :=
        if bad.contains x then m
        else match rawWidthOf σ with
          | some w => m.insert x w
          | none => m
      let vm0 := (fd.params.zip fs.params).foldl (init := (.leaf : Src.NatMap Src.Width))
        fun m (p, σ) => addIfRaw m p.1 σ
      let vm1 := fs.vars.toList.foldl (init := vm0) fun m (x, σ) => addIfRaw m x σ
      let vm2 := (joinParams fd.body).foldl (init := vm1) fun m (j, xs) =>
        (xs.zip (fs.join j)).foldl (init := m) fun m (x, σ) => addIfRaw m x σ
      let vmAll' := if vm2.toList.isEmpty then vmAll else vmAll.insert f vm2
      let rmAll' :=
        if isExp then rmAll
        else match rawWidthOf fs.ret with
          | some w => rmAll.insert f w
          | none => rmAll
      (vmAll', rmAll')
  { cert := sc, vars, rets }

/-- Untrusted producer of `ArrLayout` from `F`, verified by `arrLayoutOk F`: the inferred
certificate with its raw registers; where that fails, the certificate repaired per function
(`repairCert`); the trivial layout only when the repair fails. -/
def inferArr (F : Fir.Program) : ArrLayout :=
  let (sc, ok) := Fir.ShapeInfer.run F
  let cand := layoutOfCert F sc
  if ok && arrLayoutOk F cand then cand
  else
    match repairCert F (if ok then sc else Fir.ShapeInfer.infer F) with
    | none => trivialArrLayout F
    | some sc' =>
      let cand' := layoutOfCert F sc'
      if arrLayoutOk F cand' then cand' else trivialArrLayout F

end Raw

end IxCC.Cfg.Rc
