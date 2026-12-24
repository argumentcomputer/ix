/-
  Ix.Frontend.CanonBlock: In-Elaborator Canonicalization of Mutual Blocks
  and Inductive Constructors (Ix Paper §§4.3, 9.2).

  Performs:
  1. Structural nameless expression comparison (`compareExpr`) matching the Ixon
     canonical block comparator (`Order.lean`).
  2. Canonical sorting of inductive constructors (`sortInductiveCtors`) by nameless
     structural skeleton `(levelParams.size, numParams, numFields, type)`, breaking
     ties among structurally α-identical constructors of the same inductive
     (e.g., `Bool.false` vs `Bool.true`, `Ordering.lt`/`eq`/`gt`) by **source declaration order**.
  3. Partition-refinement canonical ordering of mutual inductive blocks (`canonicalizeInductiveBlock`)
     and mutual definition blocks (`canonicalizeDefBlock`), plus post-elaboration
     minimal SCC splitting (`splitElaboratedDefSCCs`).
-/
module

public import Ix.Frontend.Elab.Meta
public import Ix.Mutual
public import Ix.SOrder
public import Ix.SemanticContract
public import Ix.Ixon.ReduceUniverse
public import Ix.Compile.Canon.Graph

@[expose] public section

namespace Ix.Frontend.Canon

open Ix (Name Level Expr MutConst Def Ind ConstructorVal RecursorVal RecursorRule)
open Ix.Frontend

/-! ## Canonical Universe & Expression Comparator -/

/-- Context for nameless structural comparison: external constant import map
    and current mutual-block equivalence class map `mutCtx` (keyed by `Ix.Name.leanCmp`). -/
structure CanonCmpCtx where
  importMap : IxImportMap
  mutCtx    : NameMap Nat

@[inline] def resolveCanonAddr (importMap : IxImportMap) (nm : Ix.Name) : Address :=
  match importMap.lookupName? nm with
  | some addr => addr
  | none      => Name.computeHash nm

/-- Convert an `Ix.Level` into a positional `Ixon.Univ` relative to `ctx : List Ix.Name`. -/
def levelToUniv (ctx : List Ix.Name) : Ix.Level → Ixon.Univ
  | .zero _     => .zero
  | .succ l _   => .succ (levelToUniv ctx l)
  | .max a b _  => .max (levelToUniv ctx a) (levelToUniv ctx b)
  | .imax a b _ => .imax (levelToUniv ctx a) (levelToUniv ctx b)
  | .param n _  =>
    match ctx.idxOf? n with
    | some i => .var i.toUInt64
    | none   => .zero
  | .mvar _ _   => .zero

/-- Structural total order on `Ixon.Univ`: `zero < succ < max < imax < var`. -/
def compareUniv : Ixon.Univ → Ixon.Univ → Ordering
  | .zero, .zero => .eq
  | .zero, _     => .lt
  | _, .zero     => .gt
  | .succ x, .succ y => compareUniv x y
  | .succ _, _   => .lt
  | _, .succ _   => .gt
  | .max a b, .max c d => (compareUniv a c).then (compareUniv b d)
  | .max .., _   => .lt
  | _, .max ..   => .gt
  | .imax a b, .imax c d => (compareUniv a c).then (compareUniv b d)
  | .imax .., _  => .lt
  | _, .imax ..  => .gt
  | .var i, .var j => compare i j

/-- Compare two `Ix.Level`s after `Ixon.reduceUniv` normalization. -/
def compareLevel (xctx yctx : List Ix.Name) (x y : Ix.Level) : SOrder :=
  let ux := Ixon.reduceUniv (levelToUniv xctx x)
  let uy := Ixon.reduceUniv (levelToUniv yctx y)
  ⟨true, compareUniv ux uy⟩

/-- Pointwise comparison of universe level lists. -/
def compareLevels (xctx yctx : List Ix.Name) : List Ix.Level → List Ix.Level → SOrder
  | [], []           => ⟨true, .eq⟩
  | [], _ :: _       => ⟨true, .lt⟩
  | _ :: _, []       => ⟨true, .gt⟩
  | x :: xs, y :: ys =>
    let o := compareLevel xctx yctx x y
    if o.ord != .eq then o else SOrder.cmp o (compareLevels xctx yctx xs ys)

/-- Structural size of an `Ix.Expr` for termination of `compareExpr`. -/
def exprSize : Ix.Expr → Nat
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .const .. | .lit .. => 1
  | .app f a _          => exprSize f + exprSize a + 1
  | .lam _ t b _ _      => exprSize t + exprSize b + 1
  | .forallE _ t b _ _  => exprSize t + exprSize b + 1
  | .letE _ t v b _ _   => exprSize t + exprSize v + exprSize b + 1
  | .proj _ _ s _       => exprSize s + 1
  | .mdata _ s _        => exprSize s + 1

@[simp] theorem exprSize_app (f a : Ix.Expr) (h : Address) :
    exprSize (.app f a h) = exprSize f + exprSize a + 1 := rfl
@[simp] theorem exprSize_lam (n : Ix.Name) (t b : Ix.Expr) (bi : Lean.BinderInfo) (h : Address) :
    exprSize (.lam n t b bi h) = exprSize t + exprSize b + 1 := rfl
@[simp] theorem exprSize_forallE (n : Ix.Name) (t b : Ix.Expr) (bi : Lean.BinderInfo) (h : Address) :
    exprSize (.forallE n t b bi h) = exprSize t + exprSize b + 1 := rfl
@[simp] theorem exprSize_letE (n : Ix.Name) (t v b : Ix.Expr) (nd : Bool) (h : Address) :
    exprSize (.letE n t v b nd h) = exprSize t + exprSize v + exprSize b + 1 := rfl
@[simp] theorem exprSize_proj (n : Ix.Name) (i : Nat) (s : Ix.Expr) (h : Address) :
    exprSize (.proj n i s h) = exprSize s + 1 := rfl
@[simp] theorem exprSize_mdata (d : Array (Ix.Name × Ix.DataValue)) (s : Ix.Expr) (h : Address) :
    exprSize (.mdata d s h) = exprSize s + 1 := rfl

/-- Compare two constant/structure references:
    - Identical names are `.eq` (`strong := true`).
    - Two in-block names compare by their current class index in `mutCtx` (`strong := false`).
    - In-block sorts before external (`strong := true`).
    - Two external names compare by `c.addrOf`. -/
def compareRef (c : CanonCmpCtx) (x y : Ix.Name) : SOrder :=
  if Name.beqStruct x y then
    ⟨true, .eq⟩
  else
    match c.mutCtx.get? x, c.mutCtx.get? y with
    | some nx, some ny => ⟨false, compare nx ny⟩
    | some _, none     => ⟨true, .lt⟩
    | none, some _     => ⟨true, .gt⟩
    | none, none       => ⟨true, compare (resolveCanonAddr c.importMap x) (resolveCanonAddr c.importMap y)⟩

def exprCtorTag : Ix.Expr → Nat
  | .bvar ..    => 0
  | .sort ..    => 1
  | .const ..   => 2
  | .app ..     => 3
  | .lam ..     => 4
  | .forallE .. => 5
  | .letE ..    => 6
  | .lit ..     => 7
  | .fvar ..    => 8
  | .mvar ..    => 9
  | .proj ..    => 10
  | .mdata ..   => 11

/-- Pure first-order `ix.contract` metadata helpers for canonical ordering (zero `Lean.Name` / `Array.forIn'`). -/
def canonContractKey : Ix.Name := Name.mkStr2 (str% "ix") (str% "contract")
def canonContractKindKey : Ix.Name := Name.mkStr canonContractKey (str% "kind")
def canonContractCodeKey : Ix.Name := Name.mkStr canonContractKey (str% "code")

def canonNameHasContractPrefix : Ix.Name → Bool
  | .anonymous _ => false
  | n@(.str pre _ _) => if n == canonContractKey then true else canonNameHasContractPrefix pre
  | .num pre _ _ => canonNameHasContractPrefix pre

def canonHasContractMetaLoop : List (Ix.Name × Ix.DataValue) → Bool
  | [] => false
  | (nm, _) :: rest => if canonNameHasContractPrefix nm then true else canonHasContractMetaLoop rest

def canonHasContractMeta (data : Array (Ix.Name × Ix.DataValue)) : Bool :=
  canonHasContractMetaLoop data.toList

def canonValidContractCode (kind code : Nat) : Bool :=
  if !Nat.blt code 256 then false
  else match kind with
  | 0 => Nat.blt code 7
  | 1 => Nat.blt code 32 && Nat.blt (Nat.mod code 8) 7
  | 2 => Nat.blt code 8
  | 3 => Nat.blt code 2
  | 4 => Nat.blt code 8 && Nat.blt (Nat.mod code 4) 3
  | _ => false

def canonReadContractOrderKeyLoop :
    List (Ix.Name × Ix.DataValue) → Option Nat → Option Nat → Option Nat → Option Nat
  | [], some ver, some k, some c =>
    if Nat.beq ver 4 && canonValidContractCode k c then
      some (Nat.add (Nat.mul k 64) c)
    else none
  | [], _, _, _ => none
  | (nm, val) :: rest, ver?, kind?, code? =>
    match val with
    | .ofNat n =>
      if nm == canonContractKey && ver?.isNone then
        canonReadContractOrderKeyLoop rest (some n) kind? code?
      else if nm == canonContractKindKey && kind?.isNone then
        canonReadContractOrderKeyLoop rest ver? (some n) code?
      else if nm == canonContractCodeKey && code?.isNone then
        canonReadContractOrderKeyLoop rest ver? kind? (some n)
      else none
    | _ => none

def canonReadContractOrderKey (data : Array (Ix.Name × Ix.DataValue)) : Option Nat :=
  if !Nat.beq data.size 3 then none
  else canonReadContractOrderKeyLoop data.toList none none none

/-- Structurally recursive core of `compareExpr` (zero `WellFounded.fix`, zero tuple `match_*`, zero `Array.forIn'`). -/
def compareExprGo (c : CanonCmpCtx) (xl yl : List Ix.Name) : Nat → Ix.Expr → Ix.Expr → SOrder
  | 0, _, _ => ⟨true, .eq⟩
  | fuel + 1, x, y =>
    match x with
    | .mdata dx xi hx =>
      match y with
      | .mdata dy yi hy =>
        if canonHasContractMeta dx then
          if canonHasContractMeta dy then
            match canonReadContractOrderKey dx with
            | some ox =>
              match canonReadContractOrderKey dy with
              | some oy =>
                let o := compare ox oy
                if o != .eq then ⟨true, o⟩ else compareExprGo c xl yl fuel xi yi
              | none => compareExprGo c xl yl fuel xi yi
            | none => compareExprGo c xl yl fuel xi yi
          else compareExprGo c xl yl fuel (.mdata dx xi hx) yi
        else compareExprGo c xl yl fuel xi (.mdata dy yi hy)
      | _ =>
        if canonHasContractMeta dx then ⟨true, .gt⟩
        else compareExprGo c xl yl fuel xi y
    | _ =>
      match y with
      | .mdata dy yi _ =>
        if canonHasContractMeta dy then ⟨true, .lt⟩
        else compareExprGo c xl yl fuel x yi
      | _ =>
        let tx := exprCtorTag x
        let ty := exprCtorTag y
        if tx < ty then ⟨true, .lt⟩
        else if tx > ty then ⟨true, .gt⟩
        else
          match x with
          | .bvar i _ =>
            match y with
            | .bvar j _ => ⟨true, compare i j⟩
            | _ => ⟨true, .eq⟩
          | .sort u _ =>
            match y with
            | .sort v _ => compareLevel xl yl u v
            | _ => ⟨true, .eq⟩
          | .const xn xls _ =>
            match y with
            | .const yn yls _ =>
              let us := compareLevels xl yl xls.toList yls.toList
              if us.ord != .eq then us else SOrder.cmp us (compareRef c xn yn)
            | _ => ⟨true, .eq⟩
          | .app xf xa _ =>
            match y with
            | .app yf ya _ =>
              let fo := compareExprGo c xl yl fuel xf yf
              if fo.ord != .eq then fo else SOrder.cmp fo (compareExprGo c xl yl fuel xa ya)
            | _ => ⟨true, .eq⟩
          | .lam _ xt xb _ _ =>
            match y with
            | .lam _ yt yb _ _ =>
              let to_ := compareExprGo c xl yl fuel xt yt
              if to_.ord != .eq then to_ else SOrder.cmp to_ (compareExprGo c xl yl fuel xb yb)
            | _ => ⟨true, .eq⟩
          | .forallE _ xt xb _ _ =>
            match y with
            | .forallE _ yt yb _ _ =>
              let to_ := compareExprGo c xl yl fuel xt yt
              if to_.ord != .eq then to_ else SOrder.cmp to_ (compareExprGo c xl yl fuel xb yb)
            | _ => ⟨true, .eq⟩
          | .letE _ xt xv xb xnd _ =>
            match y with
            | .letE _ yt yv yb ynd _ =>
              let to_ := compareExprGo c xl yl fuel xt yt
              if to_.ord != .eq then to_
              else
                let vo := SOrder.cmp to_ (compareExprGo c xl yl fuel xv yv)
                if vo.ord != .eq then vo
                else
                  let bo := SOrder.cmp vo (compareExprGo c xl yl fuel xb yb)
                  if bo.ord != .eq then bo
                  else SOrder.cmp bo ⟨true, compare xnd ynd⟩
            | _ => ⟨true, .eq⟩
          | .lit a _ =>
            match y with
            | .lit b _ =>
              let ord := match a, b with
                | .natVal n1, .natVal n2 => natCmpPure n1 n2
                | .natVal _, .strVal _ => .lt
                | .strVal _, .natVal _ => .gt
                | .strVal s1, .strVal s2 => strCmpPure s1 s2
              ⟨true, ord⟩
            | _ => ⟨true, .eq⟩
          | .fvar fx _ =>
            match y with
            | .fvar fy _ => ⟨true, Name.cmpStruct fx fy⟩
            | _ => ⟨true, .eq⟩
          | .mvar mx _ =>
            match y with
            | .mvar my _ => ⟨true, Name.cmpStruct mx my⟩
            | _ => ⟨true, .eq⟩
          | .proj xn xi xs _ =>
            match y with
            | .proj yn yi ys _ =>
              let ro := compareRef c xn yn
              if ro.ord != .eq then ro
              else
                let io := SOrder.cmp ro ⟨true, compare xi yi⟩
                if io.ord != .eq then io
                else SOrder.cmp io (compareExprGo c xl yl fuel xs ys)
            | _ => ⟨true, .eq⟩
          | .mdata .. => ⟨true, .eq⟩

/-- Total, name-irrelevant structural comparator on `Ix.Expr` matching the Ixon canonical order. -/
def compareExpr (c : CanonCmpCtx) (xl yl : List Ix.Name) (x y : Ix.Expr) : SOrder :=
  compareExprGo c xl yl (exprSize x + exprSize y + 1) x y

/-! ## Inductive Constructor Canonicalization (Tie-Breaking by Source Order) -/

/-- Compare two constructors `x` and `y` of an inductive by their nameless structural
    skeleton `(levelParams.size, numParams, numFields, type)`.
    Note: `cidx` is intentionally NOT compared here so that structurally distinct
    constructors (e.g. `Nat.succ` vs `Nat.zero`) are ordered by structure rather than
    initial source index; ties (`ord == .eq`) among structurally α-identical constructors
    (e.g. `Bool.false` vs `Bool.true`) are broken by source order (`compare x.cidx y.cidx`)! -/
def compareCtorSkeleton (c : CanonCmpCtx) (xl yl : List Ix.Name)
    (x y : ConstructorVal) : SOrder :=
  let o1 : SOrder := ⟨true, compare x.cnst.levelParams.size y.cnst.levelParams.size⟩
  if o1.ord != .eq then o1 else
  let o2 : SOrder := ⟨true, compare x.numParams y.numParams⟩
  if o2.ord != .eq then o2 else
  let o3 : SOrder := ⟨true, compare x.numFields y.numFields⟩
  if o3.ord != .eq then o3 else
  compareExpr c xl yl x.cnst.type y.cnst.type

/-- First-order insertion sort for `ConstructorVal` lists by `compareCtorSkeleton` (breaking α-ties by `cidx`). -/
def ctorLtCanon (c : CanonCmpCtx) (lvlList : List Ix.Name) (a b : ConstructorVal) : Bool :=
  match (compareCtorSkeleton c lvlList lvlList a b).ord with
  | .lt => true
  | .gt => false
  | .eq => a.cidx < b.cidx

def insertCtorSorted (c : CanonCmpCtx) (lvlList : List Ix.Name) (x : ConstructorVal) :
    List ConstructorVal → List ConstructorVal
  | [] => [x]
  | y :: ys => if ctorLtCanon c lvlList y x then y :: insertCtorSorted c lvlList x ys else x :: y :: ys

def sortCtorList (c : CanonCmpCtx) (lvlList : List Ix.Name) :
    List ConstructorVal → List ConstructorVal → List ConstructorVal
  | [], acc => acc
  | x :: xs, acc => sortCtorList c lvlList xs (insertCtorSorted c lvlList x acc)

def reindexCtorList : Nat → List ConstructorVal → List ConstructorVal
  | _, [] => []
  | idx, cv :: rest => { cv with cidx := idx } :: reindexCtorList (idx + 1) rest

def ctorNamesList : List ConstructorVal → List Ix.Name
  | [] => []
  | cv :: rest => cv.cnst.name :: ctorNamesList rest

/-- Canonicalize the constructors of a single inductive `indVal` under `c : CanonCmpCtx`:
    - Sorts constructors by `compareCtorSkeleton`
    - Breaks ties (`ord == .eq`) among α-identical constructors by original `cidx` (source order!)
    - Re-assigns `cidx := 0, 1, ...` and updates `indVal.ctors`. -/
def sortInductiveCtors (c : CanonCmpCtx) (indVal : Ix.InductiveVal)
    (ctors : Array ConstructorVal) : Ix.InductiveVal × Array ConstructorVal :=
  if ctors.size ≤ 1 then
    let reindexed := reindexCtorList 0 ctors.toList
    ({ indVal with ctors := Array.mk (ctorNamesList reindexed) }, Array.mk reindexed)
  else
    let lvlList := indVal.cnst.levelParams.toList
    let sorted := sortCtorList c lvlList ctors.toList []
    let reindexed := reindexCtorList 0 sorted
    let indVal' := { indVal with ctors := Array.mk (ctorNamesList reindexed) }
    (indVal', Array.mk reindexed)

/-! ## Mutual Inductive & Mutual Definition Partition Refinement -/

/-- Compare two `Ind` records structurally (after their constructors have been canonicalized). -/
def compareIndStruct (c : CanonCmpCtx) (x y : Ind) : SOrder :=
  let hdr := SOrder.cmpMany ⟨true, compare x.levelParams.size y.levelParams.size⟩
    [⟨true, compare x.numParams y.numParams⟩,
     ⟨true, compare x.numIndices y.numIndices⟩,
     ⟨true, compare x.ctors.size y.ctors.size⟩]
  if hdr.ord != .eq then hdr
  else
    let xl := x.levelParams.toList
    let yl := y.levelParams.toList
    let tyOrd := SOrder.cmp hdr (compareExpr c xl yl x.type y.type)
    if tyOrd.ord != .eq then tyOrd
    else
      let rec cmpCtors : List ConstructorVal → List ConstructorVal → SOrder
        | [], []           => ⟨true, .eq⟩
        | [], _ :: _       => ⟨true, .lt⟩
        | _ :: _, []       => ⟨true, .gt⟩
        | a :: as, b :: bs =>
          let co := compareCtorSkeleton c xl yl a b
          if co.ord != .eq then co else SOrder.cmp co (cmpCtors as bs)
      SOrder.cmp tyOrd (cmpCtors x.ctors.toList y.ctors.toList)

/-- Compare two `Def` records structurally by `(kind, levelParams.size, type, value)`. -/
def compareDefStruct (c : CanonCmpCtx) (x y : Def) : SOrder :=
  let o1 : SOrder := ⟨true, compare x.kind y.kind⟩
  if o1.ord != .eq then o1 else
  let o2 : SOrder := ⟨true, compare x.levelParams.size y.levelParams.size⟩
  if o2.ord != .eq then o2 else
  let xl := x.levelParams.toList
  let yl := y.levelParams.toList
  let tyOrd := compareExpr c xl yl x.type y.type
  if tyOrd.ord != .eq then tyOrd
  else SOrder.cmp tyOrd (compareExpr c xl yl x.value y.value)

/-- Compare two `MutConst` records structurally. -/
def compareMutConst (c : CanonCmpCtx) (x y : MutConst) : SOrder :=
  match x, y with
  | .defn dx, .defn dy => compareDefStruct c dx dy
  | .indc ix, .indc iy => compareIndStruct c ix iy
  | .defn _, _         => ⟨true, .lt⟩
  | _, .defn _         => ⟨true, .gt⟩
  | .indc _, .recr _   => ⟨true, .lt⟩
  | .recr _, .indc _   => ⟨true, .gt⟩
  | .recr rx, .recr ry =>
    compareExpr c rx.cnst.levelParams.toList ry.cnst.levelParams.toList rx.cnst.type ry.cnst.type

/-- Build a `NameMap Nat` mapping each equivalence class's members (and constructors) to class indices. -/
def buildClassesMutCtx (classes : List (List (Nat × MutConst))) : NameMap Nat :=
  let rec insertCtors (baseSlot : Nat) : List Ix.ConstructorVal → Nat → NameMap Nat → NameMap Nat
    | [], _, ctx => ctx
    | ctor :: rest, cidx, ctx =>
      insertCtors baseSlot rest (cidx + 1) (ctx.insert ctor.cnst.name (baseSlot + cidx))
  let rec insertMembers (clsIdx : Nat) : List (Nat × MutConst) → Nat → NameMap Nat → Nat × NameMap Nat
    | [], ctorSlot, ctx => (ctorSlot, ctx)
    | (_, mc) :: rest, ctorSlot, ctx =>
      let ctx1 := ctx.insert mc.name clsIdx
      let ctx2 := insertCtors ctorSlot mc.ctors.toList 0 ctx1
      insertMembers clsIdx rest (ctorSlot + mc.ctors.size) ctx2
  let rec insertClasses : List (List (Nat × MutConst)) → Nat → Nat → NameMap Nat → NameMap Nat
    | [], _, _, ctx => ctx
    | cls :: rest, clsIdx, ctorSlot, ctx =>
      let (ctorSlot', ctx') := insertMembers clsIdx cls ctorSlot ctx
      insertClasses rest (clsIdx + 1) ctorSlot' ctx'
  insertClasses classes 0 classes.length NameMap.empty

def mutConstPairLt (c : CanonCmpCtx) (a b : Nat × MutConst) : Bool :=
  match (compareMutConst c a.2 b.2).ord with
  | .lt => true
  | .gt => false
  | .eq => a.1 < b.1

def insertMutPairSorted (c : CanonCmpCtx) (x : Nat × MutConst) :
    List (Nat × MutConst) → List (Nat × MutConst)
  | [] => [x]
  | y :: ys => if mutConstPairLt c y x then y :: insertMutPairSorted c x ys else x :: y :: ys

def sortMutPairList (c : CanonCmpCtx) :
    List (Nat × MutConst) → List (Nat × MutConst) → List (Nat × MutConst)
  | [], acc => acc
  | x :: xs, acc => sortMutPairList c xs (insertMutPairSorted c x acc)

def groupEqMutPairs (c : CanonCmpCtx) :
    List (Nat × MutConst) → List (Nat × MutConst) → List (List (Nat × MutConst))
  | [], [] => []
  | [], revCur => [revCur.reverse]
  | elem :: rest, [] => groupEqMutPairs c rest [elem]
  | elem :: rest, revCur@(rep :: _) =>
    if (compareMutConst c rep.2 elem.2).ord == .eq then
      groupEqMutPairs c rest (elem :: revCur)
    else
      revCur.reverse :: groupEqMutPairs c rest [elem]

/-- Refine a single equivalence class of `(sourceIdx, MutConst)` pairs under `c : CanonCmpCtx`,
    breaking ties among structurally α-equivalent members by original `sourceIdx` (100% first-order). -/
def refineOneClass (c : CanonCmpCtx) (cls : List (Nat × MutConst)) : List (List (Nat × MutConst)) :=
  match cls with
  | []  => []
  | [x] => [[x]]
  | xs  =>
    let sorted := sortMutPairList c xs []
    groupEqMutPairs c sorted []

def refineAllClasses (c : CanonCmpCtx) : List (List (Nat × MutConst)) → List (List (Nat × MutConst))
  | [] => []
  | cls :: rest => refineOneClass c cls ++ refineAllClasses c rest

/-- Partition-refinement loop (`sortClasses`) until the class partition stabilizes. -/
def refineClassesLoop (importMap : IxImportMap) :
    Nat → List (List (Nat × MutConst)) → List (List (Nat × MutConst))
  | 0, classes => classes
  | fuel + 1, classes =>
    let mutCtx := buildClassesMutCtx classes
    let c : CanonCmpCtx := { importMap, mutCtx }
    let refined := refineAllClasses c classes
    if refined.length == classes.length then refined
    else refineClassesLoop importMap fuel refined

def flattenClassIdxs : List (List (Nat × MutConst)) → List Nat
  | [] => []
  | cls :: rest =>
    let rec goCls : List (Nat × MutConst) → List Nat → List Nat
      | [], tail => tail
      | (i, _) :: xs, tail => i :: goCls xs tail
    goCls cls (flattenClassIdxs rest)

/-- Canonicalize a mutual inductive block `(indVal, ctors)` array (100% first-order). -/
def canonicalizeInductiveBlock (importMap : IxImportMap)
    (items : Array (Ix.InductiveVal × Array ConstructorVal)) :
    Array (Ix.InductiveVal × Array ConstructorVal) :=
  if items.isEmpty then #[]
  else
    let rec buildInitCtx : List (Ix.InductiveVal × Array ConstructorVal) → NameMap Nat → NameMap Nat
      | [], m => m
      | (iv, _) :: rest, m => buildInitCtx rest (m.insert iv.cnst.name 0)
    let initMutCtx := buildInitCtx items.toList NameMap.empty
    let initCmpCtx : CanonCmpCtx := { importMap, mutCtx := initMutCtx }
    let rec sortAllCtors (cmpCtx : CanonCmpCtx) :
        List (Ix.InductiveVal × Array ConstructorVal) → List (Ix.InductiveVal × Array ConstructorVal)
      | [] => []
      | (iv, ctors) :: rest => sortInductiveCtors cmpCtx iv ctors :: sortAllCtors cmpCtx rest
    let itemsWithSortedCtors := Array.mk (sortAllCtors initCmpCtx items.toList)
    if itemsWithSortedCtors.size == 1 then
      match itemsWithSortedCtors[0]? with
      | some (iv, ctors) => #[({ iv with all := #[iv.cnst.name] }, ctors)]
      | none => #[]
    else
      let rec mkIndSeed : Nat → List (Ix.InductiveVal × Array ConstructorVal) → List (Nat × MutConst)
        | _, [] => []
        | idx, (iv, ctors) :: rest => (idx, MutConst.fromInductiveVal iv ctors) :: mkIndSeed (idx + 1) rest
      let seed := mkIndSeed 0 itemsWithSortedCtors.toList
      let refined := refineClassesLoop importMap (seed.length + 2) [seed]
      let finalMutCtx := buildClassesMutCtx refined
      let finalCmpCtx : CanonCmpCtx := { importMap, mutCtx := finalMutCtx }
      let orderedIdxs := flattenClassIdxs refined
      let rec reorderItems : List Nat → List (Ix.InductiveVal × Array ConstructorVal)
        | [] => []
        | idx :: rest =>
          match itemsWithSortedCtors[idx]? with
          | some (iv, ctors) => sortInductiveCtors finalCmpCtx iv ctors :: reorderItems rest
          | none => reorderItems rest
      let orderedList := reorderItems orderedIdxs
      let rec collectIndNames : List (Ix.InductiveVal × Array ConstructorVal) → List Ix.Name
        | [] => []
        | (iv, _) :: rest => iv.cnst.name :: collectIndNames rest
      let canonAll := Array.mk (collectIndNames orderedList)
      let rec stampAll : List (Ix.InductiveVal × Array ConstructorVal) → List (Ix.InductiveVal × Array ConstructorVal)
        | [] => []
        | (iv, ctors) :: rest => ({ iv with all := canonAll }, ctors) :: stampAll rest
      Array.mk (stampAll orderedList)

/-! ## Post-Elaboration Minimal SCC Splitting & Canonicalization for Definitions -/

/-- Collect all constant names referenced in `e` that belong to `candidates`. -/
def collectRefsInSet (candidates : NameSet) (e : Ix.Expr) : NameSet :=
  go e NameSet.empty
where
  go : Ix.Expr → NameSet → NameSet
    | .const nm _ _, acc      => if candidates.contains nm then acc.insert nm else acc
    | .app f a _, acc         => go a (go f acc)
    | .lam _ t b _ _, acc     => go b (go t acc)
    | .forallE _ t b _ _, acc => go b (go t acc)
    | .letE _ t v b _ _, acc  => go b (go v (go t acc))
    | .proj nm _ s _, acc     => go s (if candidates.contains nm then acc.insert nm else acc)
    | .mdata _ x _, acc       => go x acc
    | _, acc                  => acc

/-- Pure fallback `Def` using `Ix.Frontend.Syntax` constructors (avoids `Ix.instInhabitedDef`). -/
def emptyCanonDef : Def := {
  name        := Name.mkAnon
  levelParams := #[]
  type        := Expr.mkBVar 0
  value       := Expr.mkBVar 0
  kind        := .defn
  safety      := .safe
  hints       := .opaque
  all         := #[]
}

def mergeNameSetInto : NameSet → NameSet → NameSet
  | dst, .leaf => dst
  | dst, .node _ k l r => mergeNameSetInto (mergeNameSetInto (dst.insert k) l) r

/-- Given an array of elaborated value declarations (`Def`), split them into minimal
    strongly connected components based on their actual elaborated `type` and `value`
    constant references, and canonically order each SCC via partition refinement (100% first-order). -/
def canonicalizeElaboratedDefs (importMap : IxImportMap)
    (defs : Array Def) : Array (Array Def) :=
  if defs.isEmpty then #[]
  else if defs.size == 1 then
    let d := arrayGetD defs 0 emptyCanonDef
    #[#[{ d with all := #[d.name] }]]
  else
    let rec buildNameSetAndIdx : Nat → List Def → NameSet → NameMap Nat → NameSet × NameMap Nat
      | _, [], ns, n2i => (ns, n2i)
      | i, d :: rest, ns, n2i => buildNameSetAndIdx (i + 1) rest (ns.insert d.name) (n2i.insert d.name i)
    let (nameSet, nameToIdx) := buildNameSetAndIdx 0 defs.toList NameSet.empty NameMap.empty
    let rec refsToEdges (selfIdx : Nat) : List Ix.Name → List Nat
      | [] => []
      | nm :: rest =>
        match nameToIdx.get? nm with
        | some j => if selfIdx == j then refsToEdges selfIdx rest else j :: refsToEdges selfIdx rest
        | none => refsToEdges selfIdx rest
    let rec buildAdj : Nat → List Def → List (Array Nat)
      | _, [] => []
      | i, d :: rest =>
        let refs := mergeNameSetInto (collectRefsInSet nameSet d.type) (collectRefsInSet nameSet d.value)
        Array.mk (refsToEdges i refs.toList) :: buildAdj (i + 1) rest
    let adj := Array.mk (buildAdj 0 defs.toList)
    let rec collectDefNames : List Def → List Ix.Name
      | [] => []
      | d :: rest => d.name :: collectDefNames rest
    let rec stampDefAll (allNames : Array Ix.Name) : List Def → List Def
      | [] => []
      | d :: rest => { d with all := allNames } :: stampDefAll allNames rest
    match tarjanCondensationPure adj with
    | none =>
      let allNames := Array.mk (collectDefNames defs.toList)
      #[Array.mk (stampDefAll allNames defs.toList)]
    | some cond =>
      let rec mkDefSeed : List Nat → List (Nat × MutConst)
        | [] => []
        | idx :: rest => (idx, MutConst.defn (arrayGetD defs idx emptyCanonDef)) :: mkDefSeed rest
      let rec fetchDefs : List Nat → List Def
        | [] => []
        | idx :: rest => arrayGetD defs idx emptyCanonDef :: fetchDefs rest
      let rec canonComps : List (Array Nat) → List (Array Def)
        | [] => []
        | comp :: rest =>
          let sccArr : Array Def :=
            if comp.size == 1 then
              let idx := arrayGetD comp 0 0
              let d := arrayGetD defs idx emptyCanonDef
              #[{ d with all := #[d.name] }]
            else
              let seed := mkDefSeed comp.toList
              let refined := refineClassesLoop importMap (seed.length + 2) [seed]
              let orderedIdxs := flattenClassIdxs refined
              let orderedDefs := fetchDefs orderedIdxs
              let canonAll := Array.mk (collectDefNames orderedDefs)
              Array.mk (stampDefAll canonAll orderedDefs)
          sccArr :: canonComps rest
      Array.mk (canonComps cond.comps.toList)

end Ix.Frontend.Canon
