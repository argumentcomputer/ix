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
its whole range. The 64-bit layout (`RawLayout`, on `Program.raw`) is untrusted; the
plain-RC lowering reads the width-parametric `ArrLayout` below (`inferArr`, checked by
`arrLayoutOk`).

**What a lowering that reads this layout relies on is `rawOk`**, which it must check: a raw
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


/-! ## Join points -/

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

/-- Per-export parameter shape specification (`f ↦ paramIdx ↦ σ`). -/
abbrev ExportParamShapes := Fir.FunId → Nat → Shape.Shape

/-- Default export parameter shape specification: every parameter of every export is `.any`. -/
def allAnyExportParams : ExportParamShapes := fun _ _ => .any

/-- Build an `ExportParamShapes` from a sparse `NatMap (List Shape.Shape)`. -/
def exportParamsOfMap (m : Src.NatMap (List Shape.Shape)) : ExportParamShapes :=
  fun f i => (m.getD f []).getD i .any

/-- Whether parameter `idx` of exported function `f` matches `expParams f idx`. -/
def exportParamShapeOkWith (expParams : ExportParamShapes) (f idx : Nat) (σ : Shape.Shape) : Bool :=
  σ == expParams f idx

/-- Kernel-reducible multi-export representation consistency check: verifies that EVERY export's
return shape and parameter shape agrees on one single global representation for every constructor
and array crossing the export boundary (zero width/boxing confusion across multi-root exports). -/
def exportReturnsAgreeWith (expParams : ExportParamShapes) (F : Fir.Program) (L : ArrLayout) :
    Bool :=
  let cert := L.cert
  let tbl := Fir.ShapeInfer.allBoxedTable cert
  let fuel := cert.datas.length + 1
  let expDatas : List Nat := F.exports.foldl (init := []) fun acc f =>
    let acc1 := Fir.ShapeInfer.collectShapeDatas cert fuel (cert.fn f).ret acc
    match F.fun? f with
    | none => acc1
    | some fd =>
      (fd.params.zipIdx).foldl (init := acc1) fun a (_, idx) =>
        Fir.ShapeInfer.collectShapeDatas cert fuel (expParams f idx) a
  let packedDatas := expDatas.filter fun d => !(tbl.getD d false)
  let anyRetReach : List Fir.FunId := F.exports.foldl (init := []) fun acc f =>
    if Fir.ShapeInfer.shapeHasAny cert fuel [] (cert.fn f).ret then
      (Fir.ShapeInfer.reachFromFuns F (F.size + 1) [f]).foldl (init := acc) fun a g =>
        if a.contains g then a else g :: a
    else acc
  let ctorsOk : Bool := packedDatas.all fun d =>
    match cert.data? d with
    | none => false
    | some D =>
      D.ctors.all fun (k, _) =>
        -- No other export-reachable DataDecl may list constructor `k` with a different `DataId`.
        expDatas.all (fun d' =>
          d' == d || match cert.data? d' with
          | some D' => !(D'.ctors.any (·.1 == k))
          | none => true) &&
        -- No export returning a shape containing `.any` may reach a `.ctor k` allocation of a
        -- different (boxed/width-mismatched/any) shape.
        anyRetReach.all (fun g =>
          match F.fun? g with
          | some gd => !(Fir.ShapeInfer.codeCtorAllocsMismatch k d (cert.fn g) gd.body)
          | none => true) &&
        -- No export parameter projecting `k` may assume a shape other than `.data d`.
        F.exports.all (fun g =>
          match F.fun? g with
          | none => true
          | some gd =>
            (gd.params.zipIdx).all fun (p, idx) =>
              !(Fir.ShapeInfer.exportParamProjKeys F 6 p.1 gd.body []).contains k ||
                expParams g idx == .data d)
  let expRetArrs : List (Fir.FunId × Shape.Shape) := F.exports.filterMap fun f =>
    match (cert.fn f).ret with
    | .arr e _ => some (f, e)
    | _ => none
  let expParamArrs : List (Fir.FunId × Nat × Shape.Shape) :=
    F.exports.foldl (init := []) fun acc g =>
      match F.fun? g with
      | none => acc
      | some gd =>
        (gd.params.zipIdx).foldl (init := acc) fun a (_, idx) =>
          match expParams g idx with
          | .arr e _ => (g, idx, e) :: a
          | _ => a
  let hasAnyArrParam : Bool := F.exports.any fun g =>
    match F.fun? g with
    | none => false
    | some gd =>
      (gd.params.zipIdx).any fun (p, idx) =>
        expParams g idx == .any && Fir.ShapeInfer.exportParamArrUse F 6 p.1 gd.body
  let arrsOk : Bool :=
    if !hasAnyArrParam && expParamArrs.isEmpty then true
    else
      let allElems := expRetArrs.map (·.2) ++ expParamArrs.map (·.2.2)
      let anyPacked := allElems.any fun e => e.elemKind != .boxed
      if !anyPacked then true
      else
        let kindsOk := match allElems with
          | [] => true
          | e0 :: rest => rest.all fun e =>
              e.elemKind == e0.elemKind &&
                Fir.ShapeInfer.flowOkRep tbl e e0 &&
                Fir.ShapeInfer.flowOkRep tbl e0 e
        let paramOk := expRetArrs.all fun (_, er) =>
          expParamArrs.all fun (_, _, ep) =>
            er.le ep && Fir.ShapeInfer.flowOkRep tbl er ep
        let noAnyBoxedRet := F.exports.all fun f =>
          (cert.fn f).ret != .any ||
            (Fir.ShapeInfer.reachFromFuns F (F.size + 1) [f]).all fun g =>
              match F.fun? g with
              | some gd => !(Fir.ShapeInfer.codeHasBoxedArrAlloc tbl (cert.fn g) gd.body)
              | none => true
        !hasAnyArrParam && kindsOk && paramOk && noAnyBoxedRet
  ctorsOk && arrsOk

/-- Kernel-reducible soundness check for an `ArrLayout` over `F` parameterized by per-export
parameter shapes `expParams` (identical to `arrLayoutOk` when `expParams = allAnyExportParams`
and all exports agree, still requiring tagged SysV scalar ABI at every export parameter and
return, and enforcing global constructor/array agreement across all export returns and params). -/
def arrLayoutOkWith (expParams : ExportParamShapes) (F : Fir.Program) (L : ArrLayout) : Bool :=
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
    let shapeVarsOk := fs.vars.toList.all fun (x, _) => decide (x < fd.vars)
    varsOk && retOk && shapeVarsOk && arrCodeConsistent F L.cert fs fd.body) &&
  F.exports.all (fun f =>
    match F.fun? f with
    | none => true
    | some fd =>
      let fs := L.cert.fn f
      (L.retWidth f).isNone &&
        (fd.params.zipIdx).all fun (p, idx) =>
          (L.varWidth f p.1).isNone && exportParamShapeOkWith expParams f idx (fs.var p.1)) &&
  exportReturnsAgreeWith expParams F L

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
    let shapeVarsOk := fs.vars.toList.all fun (x, _) => decide (x < fd.vars)
    varsOk && retOk && shapeVarsOk && arrCodeConsistent F L.cert fs fd.body) &&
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

/-! ### Demotion of raw registers that only feed tagged positions (untrusted)

`layoutOfCert` proposes every register on its own. A raw 64-bit register that flows into a
tagged position (a tagged parameter of a callee or join point, a tagged result, an operand the
lowering reads tagged) is converted there by `Rt.LowerRaw.toTagged`: a test against `2^63` and
a retag. When the register is computed from tagged operands anyway, computing it tagged avoids
the conversion, which otherwise runs on every pass of a loop or recursion. Likewise a raw result
whose every call site wants it tagged costs a conversion at every call, and a tail call from a
function with a tagged result becomes a call.

`demote` drops a register only when every use of it is a tagged position and the first of them
follows its binding with no branch in between, and a result only when every call site of the
function takes it tagged. So the test against `2^63` moves at most from the use to the
definition on the same straight-line path, or from the caller after the return to the callee
before it: an execution that passed the old test passes the new one with the same values, and
the range of values a program computes in is unchanged (stated precisely at `demote`). Like any
proposal, its result is checked by `arrLayoutOk` in `inferArr`. Only 64-bit entries whose shape is an unbounded
natural or one below `2^63` are dropped: a `UInt64` keeps its raw register. -/

/-- Whether a raw 64-bit register or result of shape `σ` may be held tagged instead: an unbounded
natural, or a natural below `2^63`. -/
def demotableShape (σ : Shape.Shape) : Bool :=
  !σ.le (.natLt (2 ^ 64)) || σ.le (.natLt (2 ^ 63))

namespace Demote

/-- Register `x` of `f` is raw at 64 bits with a demotable shape. -/
def rawVar (L : ArrLayout) (f x : Nat) : Bool :=
  L.varWidth f x == some .w64 && demotableShape ((L.cert.fn f).var x)

/-- The result of `g` is raw at 64 bits with a demotable shape. -/
def rawRet (L : ArrLayout) (g : Nat) : Bool :=
  L.retWidth g == some .w64 && demotableShape (L.cert.fn g).ret

def taggedArg (L : ArrLayout) (f : Nat) : Fir.Arg → Bool
  | .var y => (L.varWidth f y).isNone
  | _ => true

/-- A right-hand side whose value is as cheap to compute tagged as raw: a `Nat` primitive or
projection over tagged operands, a copy of a tagged register or literal, or a call (whose result
representation is the callee's). -/
def taggedDef (L : ArrLayout) (f : Nat) : Fir.Rhs → Bool
  | .prim (.word _ _) _ => false
  | .prim _ as => as.all (taggedArg L f)
  | .proj y _ _ => (L.varWidth f y).isNone
  | .arg a => taggedArg L f a
  | .call _ _ => true
  | .ctor .. => false

/-- The uses of registers in one walk: `(x, tagged)` per use. -/
abbrev Uses := List (Fir.Var × Bool)

def addUses (us : Uses) (tagged : Bool) (as : List Fir.Arg) : Uses :=
  as.foldl (init := us) fun us a =>
    match a with
    | .var y => (y, tagged) :: us
    | _ => us

/-- Arguments flowing into the parameters `ps` of function `g`. -/
def addFlows (L : ArrLayout) (us : Uses) (g : Nat) (ps : List Fir.Var) (as : List Fir.Arg) :
    Uses :=
  let us := (as.zip ps).foldl (init := us) fun us (a, p) =>
    addUses us (L.varWidth g p).isNone [a]
  addUses us false (as.drop ps.length)

def calleeParams (F : Fir.Program) (g : Nat) : List Fir.Var :=
  match F.fun? g with
  | some gd => gd.params.map (·.1)
  | none => []

/-- The context of one function's walk. -/
structure Cx where
  L : ArrLayout
  F : Fir.Program
  f : Nat
  jps : List (Fir.JoinId × List Fir.Var)
  jpsMap : Src.NatMap (List Fir.Var) := .leaf

/-- Build an `O(log J)` lookup table matching `(joinParams c).lookup j` (first match wins). -/
private def joinParamsMap (jps : List (Fir.JoinId × List Fir.Var)) : Src.NatMap (List Fir.Var) :=
  jps.foldr (init := .leaf) fun (j, ps) m => m.insert j ps

/-- The uses in one right-hand side bound to `x`. -/
def rhsUses (cx : Cx) (us : Uses) (x : Fir.Var) : Fir.Rhs → Uses
  | .call g as => addFlows cx.L us g (calleeParams cx.F g) as
  | .prim op as =>
    match op, Rt.Lower.compareOf op with
    | .word _ _, _ => addUses us false as
    | _, some _ => addUses us false as
    | _, none =>
      addUses us ((cx.L.varWidth cx.f x).isNone || !Rt.LowerRaw.isNatRaw64 op as) as
  | .arg a => addUses us (cx.L.varWidth cx.f x).isNone [a]
  | .ctor _ as => addUses us true as
  | .proj y _ _ => (y, false) :: us

mutual
def usesCode (cx : Cx) : Fir.Code → Uses → Uses
  | .bind x r k, us => usesCode cx k (rhsUses cx us x r)
  | .jp _ _ _ b k, us => usesCode cx k (usesCode cx b us)
  | .case x alts dflt, us => usesOpt cx dflt (usesAlts cx alts ((x, false) :: us))
  | .jmp j as, us => addFlows cx.L us cx.f (cx.jpsMap.getD j []) as
  | .ret a, us => addUses us (cx.L.retWidth cx.f).isNone [a]
  | .tcall g as, us => addFlows cx.L us g (calleeParams cx.F g) as
  | .trap, us => us
def usesAlts (cx : Cx) : List Fir.Alt → Uses → Uses
  | [], us => us
  | .mk _ b :: rest, us => usesAlts cx rest (usesCode cx b us)
def usesOpt (cx : Cx) : Option Fir.Code → Uses → Uses
  | none, us => us
  | some c, us => usesCode cx c us
end

def argsMention (x : Fir.Var) (as : List Fir.Arg) : Bool := as.contains (.var x)

def rhsMentions (x : Fir.Var) : Fir.Rhs → Bool
  | .call _ as | .prim _ as | .ctor _ as => argsMention x as
  | .arg a => a == .var x
  | .proj y _ _ => y == x

/-- Whether the straight-line continuation `k` of `x`'s binding uses `x` before any branch,
join point or `trap`. -/
def usedOnSpine (x : Fir.Var) : Fir.Code → Bool
  | .bind _ r k => rhsMentions x r || usedOnSpine x k
  | .jmp _ as | .tcall _ as => argsMention x as
  | .ret a => a == .var x
  | .jp .. | .case .. | .trap => false

mutual
/-- The registers of a body that `demote` may drop at their binding: raw, demotable, cheaply
computed tagged, every use tagged (`tagged`), and used on the binding's spine. -/
def dropCode (cx : Cx) (tagged : Fir.Var → Bool) : Fir.Code → List Fir.Var → List Fir.Var
  | .bind x r k, d =>
    let d := if rawVar cx.L cx.f x && taggedDef cx.L cx.f r && tagged x && usedOnSpine x k
      then x :: d else d
    dropCode cx tagged k d
  | .jp _ _ _ b k, d => dropCode cx tagged k (dropCode cx tagged b d)
  | .case _ alts dflt, d => dropOpt cx tagged dflt (dropAlts cx tagged alts d)
  | .jmp .., d | .ret _, d | .tcall .., d | .trap, d => d
def dropAlts (cx : Cx) (tagged : Fir.Var → Bool) : List Fir.Alt → List Fir.Var → List Fir.Var
  | [], d => d
  | .mk _ b :: rest, d => dropAlts cx tagged rest (dropCode cx tagged b d)
def dropOpt (cx : Cx) (tagged : Fir.Var → Bool) : Option Fir.Code → List Fir.Var → List Fir.Var
  | none, d => d
  | some c, d => dropCode cx tagged c d
end

/-- What one round drops: registers as `(f, x)`, and results. -/
structure Drop where
  vars : List (Nat × Fir.Var) := []
  rets : List Nat := []

/-- Single-pass `O(|us|)` summary matching `fun x => us.any (·.1 == x) && us.all fun (y, t) => y != x || t`. -/
private def buildTaggedMap (us : Uses) : Std.HashMap Fir.Var Bool :=
  us.foldl (init := Std.HashMap.emptyWithCapacity 64) fun m (y, t) =>
    match m[y]? with
    | none => m.insert y t
    | some prev => if prev && !t then m.insert y false else m

private def rawCallersSlice (L : ArrLayout) (funs : Array (Nat × Fir.Fun)) (lo hi : Nat) :
    Src.NatSet := Id.run do
  let mut s : Src.NatSet := .leaf
  for i in [lo:hi] do
    let (f, fd) := funs[i]!
    for (x, g) in callBinds fd.body do
      if (L.varWidth f x).isSome then s := s.insert g
    if (L.retWidth f).isSome then
      for g in tcallees fd.body do
        if g != f then s := s.insert g
  return s

private def demoteSlice (F : Fir.Program) (L : ArrLayout) (funs : Array (Nat × Fir.Fun))
    (lo hi : Nat) : List (Nat × Fir.Var) := Id.run do
  let mut acc : List (Nat × Fir.Var) := []
  for i in [lo:hi] do
    let (f, fd) := funs[i]!
    -- Fast skip: if `f` has no raw variables at all, `dropCode` cannot drop any variable.
    if (L.vars.get? f).isNone then
      continue
    let jps := joinParams fd.body
    let cx : Cx := { L, F, f, jps, jpsMap := joinParamsMap jps }
    let us := usesCode cx fd.body []
    let tmap := buildTaggedMap us
    let tagged := fun x => tmap.getD x false
    let xs := dropCode cx tagged fd.body []
    if !xs.isEmpty then
      acc := xs.map (f, ·) ++ acc
  return acc

/-- The functions some call site of which takes the result raw: a call into a raw register, or
a tail call from another function with a raw result (a self tail call returns the result as
it is). -/
def rawCallers (F : Fir.Program) (L : ArrLayout) : Src.NatSet :=
  let funs := F.funs.toList.toArray
  let n := funs.size
  if n < 64 then
    rawCallersSlice L funs 0 n
  else
    let chunks := 16
    let step := (n + chunks - 1) / chunks
    let tasks := (List.range chunks).filterMap fun c =>
      let lo := c * step
      let hi := min n (lo + step)
      if lo < hi then some (Task.spawn fun _ => rawCallersSlice L funs lo hi) else none
    tasks.foldl (init := .leaf) fun acc t =>
      t.get.toList.foldl (init := acc) fun s (g, _) => s.insert g

/-- One round over every function (O(|us|) per function + 16-chunk parallel). -/
def round (F : Fir.Program) (L : ArrLayout) : Drop :=
  let raw := rawCallers F L
  let rets := L.rets.toList.filterMap fun (g, _) =>
    if rawRet L g && !raw.contains g then some g else none
  let funs := F.funs.toList.toArray
  let n := funs.size
  let vars :=
    if n < 64 then
      demoteSlice F L funs 0 n
    else
      let chunks := 16
      let step := (n + chunks - 1) / chunks
      let tasks := (List.range chunks).filterMap fun c =>
        let lo := c * step
        let hi := min n (lo + step)
        if lo < hi then some (Task.spawn fun _ => demoteSlice F L funs lo hi) else none
      tasks.foldl (init := []) fun acc t => t.get ++ acc
  { vars, rets }

/-- `L` without the entries of `d`. -/
def apply (L : ArrLayout) (d : Drop) : ArrLayout :=
  { L with
    vars := d.vars.foldl (init := L.vars) fun m (f, x) => m.modify f (·.erase x)
    rets := d.rets.foldl (init := L.rets) fun m g => m.erase g }

def loop (F : Fir.Program) : Nat → ArrLayout → ArrLayout
  | 0, L => L
  | fuel + 1, L =>
    let d := round F L
    if d.vars.isEmpty && d.rets.isEmpty then L else loop F fuel (apply L d)

end Demote

/-- **`L` with its raw registers and results that only feed tagged positions demoted.**

A 64-bit register `x` of shape `demotableShape` is dropped when (`Demote.dropCode`): it is bound
to a `Nat` primitive or projection over tagged operands, a copy, or a call (`taggedDef`); every
use of it is a tagged position, so the lowering converts it with `checked64` at each use; and
its binding's straight-line continuation reaches a use before any `case`, join point or `trap`
(`usedOnSpine`). A 64-bit result of such a shape is dropped when no call site takes it raw: no
call binds it to a raw register and no other function with a raw result tail-calls it
(`rawCallers`).

Guarantee: no execution of the lowered program that finishes under `L` stops under `demote F L`,
and both compute the same values. The only test a demotion adds is the `2^63` bound of a tagged
word, on the value that `checked64` tests under `L` at the first use (for a register) or right
after the return (for a result), and on every path that use or return follows the new test
with no branch in between. An execution that already stops may stop at the new test instead.

Each round that does not stop drops at least one entry, so the number of entries bounds the
rounds. -/
def demote (F : Fir.Program) (L : ArrLayout) : ArrLayout :=
  let entries := L.rets.size + L.vars.toList.foldl (init := 1) fun n (_, m) => n + m.size
  Demote.loop F entries L

/-- Untrusted producer of `ArrLayout` from `F`, verified by `arrLayoutOk F`: the inferred
certificate with its raw registers, demoted where they only feed tagged positions (`demote`);
where that fails, the certificate repaired per function (`repairCert`); the trivial layout only
when the repair fails. -/
def inferArr (F : Fir.Program) : ArrLayout :=
  let (sc, ok) := Fir.ShapeInfer.run F
  let cand := demote F (layoutOfCert F sc)
  if ok && arrLayoutOk F cand then cand
  else
    match repairCert F (if ok then sc else Fir.ShapeInfer.infer F) with
    | none => trivialArrLayout F
    | some sc' =>
      let cand' := demote F (layoutOfCert F sc')
      if arrLayoutOk F cand' then cand' else trivialArrLayout F

end Raw

end IxCC.Cfg.Rc
