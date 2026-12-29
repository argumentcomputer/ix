import IxCC.Fir.Semantics
import IxCC.Own.Plain.Par

/-! # Certified Literal `arrOfList` Cons-List Fusion (`IxCC.Own.Plain.ArrLitFuse`)

A general, total, directly-proved `Fir.Program → Fir.Program` pass run in `Own.Plain.FirOpt`
that eliminates temporary `List.nil` / `List.cons` chains constructed solely to build an `Array`
via `.prim (.arr .ofList) [.var xs]` (such as Lean 4 array literals `#[e0, ..., e_{k-1}]`):

* Tracks variables bound to known literal `List` chains (`List.nil`, `List.cons`, and variable
  copies) of length `≤ maxFuseLen` (`= 32`), maintaining an indexed `refs` set so shadowing
  invalidation is O(log N) on SSA FIR.
* At `.bind x (.prim (.arr .ofList) [.var xs]) k`, when `xs` resolves to a known literal element
  list `elems` (`elems.length ≤ maxFuseLen`) and `xs` is not free in the transformed continuation
  `k'` (checked in O(log N) via bottom-up free-variable tracking):
  - `elems = []` → `.bind x (.prim (.arr .empty) [.lit (.nat 0)]) k'`
  - `elems = [e0]` → `.bind x (.prim (.arr .replicate) [.lit (.nat 1), e0]) k'`
  - `elems = e0 :: e1 :: rest` → `.prim (.arr .replicate) [.lit (.nat n), e0]` followed by
    `n - 1` sequential `.prim (.arr .set)` bindings using fresh intermediate variables above
    `funVarBound fd`, binding `x` on the final `.set`.
* Eliminates dead `List.nil` / `List.cons` constructor bindings (and dead `List` copy bindings)
  whose result is unused in `k'`, freeing the entire cons spine in one linear bottom-up sweep.

Preserves `size`, `exports`, `ctors`, `known`, and exact-clock semantics (`Sim Eq id`), proved
in `IxCC.Own.Plain.Proof.ArrLitFuse` with zero `sorry` and zero custom axioms. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ArrLitFuse

open IxCC.Fir

/-- Maximum literal list length fused into `arrEmpty` / `arrReplicate` + `arrSet`s. -/
def maxFuseLen : Nat := 32

/-! ## Strict upper bound on variable IDs -/

def maxArgVar : Arg → Nat
  | .var x => x + 1
  | .lit _ | .erased => 0

def maxArgsVar : List Arg → Nat
  | [] => 0
  | a :: rest => max (maxArgVar a) (maxArgsVar rest)

def maxRhsVar : Rhs → Nat
  | .arg a => maxArgVar a
  | .ctor _ as | .call _ as | .prim _ as => maxArgsVar as
  | .proj x _ _ => x + 1

def maxListVar : List Var → Nat
  | [] => 0
  | x :: rest => max (x + 1) (maxListVar rest)

mutual
def maxCodeVar : Code → Nat
  | .bind x r k => max (max (x + 1) (maxRhsVar r)) (maxCodeVar k)
  | .jp _ ps _ b k => max (max (maxListVar ps) (maxCodeVar b)) (maxCodeVar k)
  | .jmp _ as | .tcall _ as => maxArgsVar as
  | .case s alts d => max (max (s + 1) (maxAltsVar alts)) (maxOptVar d)
  | .ret a => maxArgVar a
  | .trap => 0

def maxAltsVar : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (maxCodeVar b) (maxAltsVar rest)

def maxOptVar : Option Code → Nat
  | none => 0
  | some c => maxCodeVar c
end

def funVarBound (fd : Fun) : Nat :=
  max fd.vars (max (maxListVar (fd.params.map (·.1))) (maxCodeVar fd.body))

/-! ## Free-variable predicates and bottom-up `NatSet` builders -/

def argUsesVar (x : Var) : Arg → Bool
  | .var y => y == x
  | _ => false

def argsUseVar (x : Var) : List Arg → Bool
  | [] => false
  | a :: rest => argUsesVar x a || argsUseVar x rest

def rhsUsesVar (x : Var) : Rhs → Bool
  | .arg a => argUsesVar x a
  | .ctor _ as | .call _ as | .prim _ as => argsUseVar x as
  | .proj y _ _ => y == x

mutual
def usesVar (x : Var) : Code → Bool
  | .bind y r body => rhsUsesVar x r || (y != x && usesVar x body)
  | .jp _ ps _ b body => (!ps.contains x && usesVar x b) || usesVar x body
  | .jmp _ as | .tcall _ as => argsUseVar x as
  | .case y alts d => (y == x) || altsUseVar x alts || optUsesVar x d
  | .ret a => argUsesVar x a
  | .trap => false

def altsUseVar (x : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => usesVar x b || altsUseVar x rest

def optUsesVar (x : Var) : Option Code → Bool
  | none => false
  | some c => usesVar x c
end

def unionSet : Src.NatSet → Src.NatSet → Src.NatSet
  | .leaf, s => s
  | s, .leaf => s
  | .node v1 z1 o1, .node v2 z2 o2 =>
    .node (match v1 with | some u => some u | none => v2) (unionSet z1 z2) (unionSet o1 o2)

def addArgSet (s : Src.NatSet) : Arg → Src.NatSet
  | .var y => s.insert y
  | _ => s

def addArgsSet (s : Src.NatSet) : List Arg → Src.NatSet
  | [] => s
  | a :: rest => addArgSet (addArgsSet s rest) a

def addRhsSet (s : Src.NatSet) : Rhs → Src.NatSet
  | .arg a => addArgSet s a
  | .ctor _ as | .call _ as | .prim _ as => addArgsSet s as
  | .proj y _ _ => s.insert y

def eraseAllSet (s : Src.NatSet) : List Var → Src.NatSet
  | [] => s
  | x :: xs => eraseAllSet (s.erase x) xs

/-! ## Literal `List` environment with indexed shadowing invalidation -/

/-- Structural value-filtering map on `Src.NatMap`. -/
def filterMapVal {α : Type} (p : α → Bool) : Src.NatMap α → Src.NatMap α
  | .leaf => .leaf
  | .node v z o =>
    let v' := match v with
      | some a => if p a then some a else none
      | none => none
    .node v' (filterMapVal p z) (filterMapVal p o)

/-- Known literal `List` bindings (`lists`) paired with a superset (`refs`) of all variables
occurring inside any tracked element list, so invalidation skips scanning `lists` on fresh SSA
binders. -/
structure ListState where
  lists : Src.NatMap (List Arg) := .leaf
  refs : Src.NatSet := .leaf

/-- Invalidate variable `x` after it is (re-)bound: drop `x` itself and any tracked list whose
element `Arg`s reference `x`. -/
def ListState.invalidate (st : ListState) (x : Var) : ListState :=
  let lists' :=
    if st.refs.contains x then
      filterMapVal (fun elems => !argsUseVar x elems) st.lists
    else st.lists
  { lists := lists'.erase x, refs := st.refs }

/-- Invalidate a list of newly bound variables (e.g. join-point parameters). -/
def ListState.invalidateList (st : ListState) : List Var → ListState
  | [] => st
  | p :: ps => (st.invalidate p).invalidateList ps

/-- Record that `x` holds the literal `List` `elems` (if `x` does not occur in `elems` and
`elems.length ≤ maxFuseLen`), invalidating any stale entries referencing `x`. -/
def ListState.record (st : ListState) (x : Var) (elems : List Arg) : ListState :=
  let st1 := st.invalidate x
  if !argsUseVar x elems && elems.length ≤ maxFuseLen then
    { lists := st1.lists.insert x elems, refs := addArgsSet st1.refs elems }
  else st1

/-! ## Array literal builder emission -/

/-- Emit sequential `.prim (.arr .set)` updates writing `es` starting at index `idx` into `prev`,
binding the final updated array to `x` and continuing with `k`. -/
def emitArrSets (x : Var) (prev : Var) (idx : Nat) : List Arg → Nat → Code → Code × Nat
  | [], next, k => (.bind x (.arg (.var prev)) k, next)
  | [e], next, k =>
    (.bind x (.prim (.arr .set) [.var prev, .lit (.nat idx), e]) k, next)
  | e :: rest, next, k =>
    let (tail, next') := emitArrSets x next (idx + 1) rest (next + 1) k
    (.bind next (.prim (.arr .set) [.var prev, .lit (.nat idx), e]) tail, next')

/-- Emit direct array construction for literal elements `elems`, binding the result to `x` and
continuing with `k`:
* `[]` → `arrEmpty 0`
* `[e0]` → `arrReplicate 1 e0`
* `e0 :: e1 :: rest` → `arrReplicate n e0` followed by `n - 1` `arrSet`s at indices `1 .. n - 1`. -/
def emitArrLit (x : Var) : List Arg → Nat → Code → Code × Nat
  | [], next, k =>
    (.bind x (.prim (.arr .empty) [.lit (.nat 0)]) k, next)
  | [e0], next, k =>
    (.bind x (.prim (.arr .replicate) [.lit (.nat 1), e0]) k, next)
  | e0 :: e1 :: rest, next, k =>
    let n := 2 + rest.length
    let (tail, next') := emitArrSets x next 1 (e1 :: rest) (next + 1) k
    (.bind next (.prim (.arr .replicate) [.lit (.nat n), e0]) tail, next')

/-! ## Linear-time fusion and dead cons-chain elimination -/

mutual
/-- Fuse single-use literal `List.nil` / `List.cons` → `arrOfList` chains and drop dead `List`
constructor/copy bindings in one bottom-up linear pass, returning `(code', next', fvSet)`. -/
def fuseCodeFV (nilC consC : CtorInfo) (st : ListState) (next : Nat) :
    Code → Code × Nat × Src.NatSet
  | .bind x r k =>
    match r with
    | .ctor c as =>
      if c == nilC && as.isEmpty then
        let st' := st.record x []
        let (k', next1, kFV) := fuseCodeFV nilC consC st' next k
        if !kFV.contains x then (k', next1, kFV)
        else (.bind x r k', next1, kFV.erase x)
      else if c == consC then
        match as with
        | [hd, .var tl] =>
          let st' :=
            match st.lists.get? tl with
            | some elems => st.record x (hd :: elems)
            | none => st.invalidate x
          let (k', next1, kFV) := fuseCodeFV nilC consC st' next k
          if !kFV.contains x then (k', next1, kFV)
          else (.bind x r k', next1, addArgsSet (kFV.erase x) as)
        | _ =>
          let (k', next1, kFV) := fuseCodeFV nilC consC (st.invalidate x) next k
          (.bind x r k', next1, addArgsSet (kFV.erase x) as)
      else
        let (k', next1, kFV) := fuseCodeFV nilC consC (st.invalidate x) next k
        (.bind x r k', next1, addArgsSet (kFV.erase x) as)
    | .arg (.var y) =>
      let isListAlias := st.lists.contains y
      let st' :=
        match st.lists.get? y with
        | some elems => st.record x elems
        | none => st.invalidate x
      let (k', next1, kFV) := fuseCodeFV nilC consC st' next k
      if isListAlias && !kFV.contains x then (k', next1, kFV)
      else (.bind x r k', next1, Src.NatSet.insert (kFV.erase x) y)
    | .prim (.arr .ofList) [.var xs] =>
      let (k', next1, kFV) := fuseCodeFV nilC consC (st.invalidate x) next k
      match st.lists.get? xs with
      | some elems =>
        if elems.length ≤ maxFuseLen && !kFV.contains xs then
          let (c', next2) := emitArrLit x elems next1 k'
          (c', next2, addArgsSet (kFV.erase x) elems)
        else
          (.bind x r k', next1, Src.NatSet.insert (kFV.erase x) xs)
      | none =>
        (.bind x r k', next1, Src.NatSet.insert (kFV.erase x) xs)
    | _ =>
      let (k', next1, kFV) := fuseCodeFV nilC consC (st.invalidate x) next k
      (.bind x r k', next1, addRhsSet (kFV.erase x) r)
  | .jp j ps rec b k =>
    let (b', next1, bFV) := fuseCodeFV nilC consC (st.invalidateList ps) next b
    let (k', next2, kFV) := fuseCodeFV nilC consC st next1 k
    (.jp j ps rec b' k', next2, unionSet (eraseAllSet bFV ps) kFV)
  | .jmp j as => (.jmp j as, next, addArgsSet .leaf as)
  | .case s alts d =>
    let (alts', next1, altsFV) := fuseAltsFV nilC consC st next alts
    let (d', next2, dFV) := fuseOptFV nilC consC st next1 d
    (.case s alts' d', next2, (unionSet altsFV dFV).insert s)
  | .ret a => (.ret a, next, addArgSet .leaf a)
  | .tcall g as => (.tcall g as, next, addArgsSet .leaf as)
  | .trap => (.trap, next, .leaf)

def fuseAltsFV (nilC consC : CtorInfo) (st : ListState) (next : Nat) :
    List Alt → List Alt × Nat × Src.NatSet
  | [] => ([], next, .leaf)
  | .mk key b :: rest =>
    let (b', next1, bFV) := fuseCodeFV nilC consC st next b
    let (rest', next2, restFV) := fuseAltsFV nilC consC st next1 rest
    (.mk key b' :: rest', next2, unionSet bFV restFV)

def fuseOptFV (nilC consC : CtorInfo) (st : ListState) (next : Nat) :
    Option Code → Option Code × Nat × Src.NatSet
  | none => (none, next, .leaf)
  | some c =>
    let (c', next1, cFV) := fuseCodeFV nilC consC st next c
    (some c', next1, cFV)
end

/-- Transform one function, updating `fd.vars` to cover any freshly allocated array temps. -/
def fuseFun (nilC consC : CtorInfo) (fd : Fun) : Fun :=
  let base := funVarBound fd
  let (body', next', _) := fuseCodeFV nilC consC {} base fd.body
  { fd with body := body', vars := next' }

/-- Run literal `arrOfList` cons-list fusion across all functions in `P`. -/
def run (P : Program) : Program :=
  match Fir.listCtors P.ctors P.known with
  | some (nilC, consC) => { P with funs := P.funs.map (fuseFun nilC consC) }
  | none => P

/-- Deterministic `workers`-way parallel `ArrLitFuse.run`. -/
def runPar (workers : Nat) (P : Program) : Program :=
  match Fir.listCtors P.ctors P.known with
  | some (nilC, consC) =>
    { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (fuseFun nilC consC) P.funs }
  | none => P

theorem run_par_eq (workers : Nat) (P : Program) : runPar workers P = run P := by
  unfold runPar run
  cases Fir.listCtors P.ctors P.known with
  | none => rfl
  | some p =>
    rcases p with ⟨nilC, consC⟩
    dsimp only
    rw [Par.parMapNatMap_eq]

end IxCC.Own.Plain.ArrLitFuse
