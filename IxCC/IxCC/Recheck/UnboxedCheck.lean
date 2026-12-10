import IxCC.Own.Plain.InPlace
import IxCC.Cfg.Rc.Raw

/-!
# Certified `@[unboxed]` Performance Contract Checker (`IxCC.Recheck.UnboxedCheck`)

D17 kernel-reducible checker enforcing that an annotated function (and its
transitive call closure `Reach(f)`) executes entirely over unboxed scalars,
fieldless enums, erased values, and packed arrays with zero heap-boxed values,
zero `tagged ↔ raw` boundary coercions, and zero `.fail .natOverflow` paths:

1. **Shape predicate (`shapeUnboxed`):**
   - Admits `.irr`, `.word _`, bounded `.natLt b` where `(Shape.widthOfBound b).isSome`,
     `.enum _`, and packed `.arr e _` where `e.elemKind != .boxed`.
   - Rejects `.nat`, `.data _`, `.fn _ _`, `.inter _ _`, `.any`, and boxed `.arr`.
2. **FIR-level unboxed + zero-coercion check (`funUnboxedFir`):**
   - Verifies `Cfg.Rc.Raw.arrLayoutOk F L = true`;
   - Verifies every parameter, bound local variable, join-point parameter, and
     return shape satisfies `shapeUnboxed` with exact `L.varWidth` / `L.retWidth`
     agreement (`varUnboxed`, `retUnboxed`). A variable (not a result) of shape `.nat`
     the layout holds in a raw 64-bit register is also admitted (`varUnboxed_iff`): an
     array's length and an index into it are such variables. It is a machine word, never
     tagged or boxed; checked arithmetic on it leaves 64 bits only through a
     `.fail .natOverflow` exit, which item 3 bans, and a tagged value reaches it only
     through a coercion, which `unboxedNoCoercions` bans. In user terms: lengths and
     indices held in machine registers are allowed; a `Nat` that can leave 64 bits is not.
   - Verifies `unboxedNoCoercions` across the entire body (zero `tagged ↔ raw`
     boundary coercions on copies, calls, tail calls, jumps, returns, or
     primitives; explicit whitelist of raw-lowered scalar primitives excluding
     `.natPow`/`.natGcd`/`.natShl`; zero non-0-arity constructors, projections,
     boxed array ops, or out-of-range `Nat` literals).
3. **LIR defense-in-depth gate (`funcHasBoxedOrTaggedFallback`, `checkUnboxed`):**
   - Fails closed when `arrLayout? = none` or `rcOwn? = none`;
   - Bans `.fail .natOverflow` terminators, boxed constructor allocators,
     constructor reset/reuse wrappers, and boxed array runtime ops anywhere in
     `Reach(f)`;
   - Verifies `funUnboxedFir` on every reachable user function `g < cfgSize`.
-/

set_option autoImplicit false

namespace IxCC.Recheck.UnboxedCheck

open IxCC.Fir (Var JoinId FunId Arg Rhs Code Alt)
open IxCC.Cfg.Rc.Raw (ArrLayout arrLayoutOk)
open IxCC.Own.Plain.InPlace (InPlaceOwnCtx lirCallees checkLirReachClosed)

/-! ## Shape-level unboxed classification (`D17` structural) -/

/-- Whether a `Shape.Shape` requires no heap boxing or tagged `Nat` promotion:
admits `.irr`, `.word _`, bounded `.natLt b` (fitting ≤ 64 bits), `.enum _`,
and packed `.arr e _`; rejects `.nat`, `.data _`, `.fn`, `.inter`, `.any`,
and boxed `.arr`. -/
def shapeUnboxed : Shape.Shape → Bool
  | .irr => true
  | .word _ => true
  | .natLt b => (Shape.widthOfBound b).isSome
  | .enum _ => true
  | .arr e _ => e.elemKind != .boxed
  | .nat | .data _ | .fn _ _ | .inter _ _ | .any => false

/-- Whether the layout's raw width for variable `x` of `f` agrees with its shape's slot `σ`. -/
def varSlotOk (L : ArrLayout) (f : FunId) (x : Var) (σ : Shape.Shape) : Bool :=
  match σ.slot with
  | .raw w => L.varWidth f x == some w
  | .none | .tagged => (L.varWidth f x).isNone

/-- Check that a variable `x` of function `f` has an unboxed shape, or is a `.nat` the layout
holds in a raw 64-bit register (a `.nat` shape's own slot is tagged; the array route's layout
still places it raw, overflow-checked). An unboxed shape needs exact raw-register width agreement
with `L.varWidth f x`. -/
def varUnboxed (L : ArrLayout) (fs : Fir.Shape.FunShapes) (f : FunId) (x : Var) : Bool :=
  let σ := fs.var x
  (shapeUnboxed σ && varSlotOk L f x σ) || (σ == .nat && L.varWidth f x == some .w64)

/-- Check that function `f`'s return shape is unboxed AND matches `L.retWidth f`. -/
def retUnboxed (L : ArrLayout) (fs : Fir.Shape.FunShapes) (f : FunId) : Bool :=
  let σ := fs.ret
  shapeUnboxed σ &&
  match σ.slot with
  | .raw w => L.retWidth f == some w
  | .none | .tagged => (L.retWidth f).isNone

mutual
/-- Collect every locally bound variable and join parameter in `Fir.Code` (`D17` structural). -/
def codeLocalVars : Code → List Var
  | .bind x _ k => x :: codeLocalVars k
  | .jp _ ps _ b k => ps ++ codeLocalVars b ++ codeLocalVars k
  | .case _ alts d => altsLocalVars alts ++ optLocalVars d
  | .jmp .. | .ret _ | .tcall .. | .trap => []

def altsLocalVars : List Alt → List Var
  | [] => []
  | .mk _ b :: rest => codeLocalVars b ++ altsLocalVars rest

def optLocalVars : Option Code → List Var
  | none => []
  | some c => codeLocalVars c
end

/-! ## Zero `tagged ↔ raw` boundary coercion check (`unboxedNoCoercions`) -/

/-- Check that passing `arg` from caller `f` into a slot expecting rawness `wantRaw`
requires zero `tagged ↔ raw` coercion and no out-of-range `Nat` literal. -/
def argMatchesRawness (L : ArrLayout) (f : FunId) (wantRaw : Bool) : Arg → Bool
  | .var y => (L.varWidth f y).isSome == wantRaw
  | .lit (.nat n) => if wantRaw then decide (n < 2 ^ 64) else decide (n < 2 ^ 63)
  | .lit (.str _) => false
  | .erased => !wantRaw

/-- Check pairwise argument-to-parameter rawness agreement for calls/jumps. -/
def argsMatchParams (L : ArrLayout) (caller callee : FunId) :
    List Arg → List Var → Bool
  | [], [] => true
  | a :: as, p :: ps =>
    argMatchesRawness L caller (L.varWidth callee p).isSome a &&
    argsMatchParams L caller callee as ps
  | _, _ => false

/-- Check that an array primitive binding uses strictly packed arrays and raw
index/element operands with zero boxing/unboxing coercions. -/
def arrPrimUnboxed (L : ArrLayout) (f : FunId) (x : Var) (aop : Src.ArrOp)
    (args : List Arg) : Bool :=
  match aop, args with
  | .empty, [cap] =>
    L.arrKind f x != .boxed && argMatchesRawness L f true cap
  | .replicate, [n, v] =>
    L.arrKind f x != .boxed &&
    argMatchesRawness L f true n &&
    argMatchesRawness L f true v
  | .size, [a] =>
    L.argArrKind f a != .boxed && (L.varWidth f x).isSome
  | .get, [a, idx] =>
    L.argArrKind f a != .boxed &&
    (L.varWidth f x).isSome &&
    argMatchesRawness L f true idx
  | .set, [a, idx, v] =>
    L.argArrKind f a != .boxed &&
    L.arrKind f x != .boxed &&
    argMatchesRawness L f true idx &&
    argMatchesRawness L f true v
  | .push, [a, v] =>
    L.argArrKind f a != .boxed &&
    L.arrKind f x != .boxed &&
    argMatchesRawness L f true v
  | .pop, [a] =>
    L.argArrKind f a != .boxed && L.arrKind f x != .boxed
  | .extract, [a, s, e] =>
    L.argArrKind f a != .boxed &&
    L.arrKind f x != .boxed &&
    argMatchesRawness L f true s &&
    argMatchesRawness L f true e
  | .append, [a, b] =>
    L.argArrKind f a != .boxed &&
    L.argArrKind f b != .boxed &&
    L.arrKind f x != .boxed
  | .copySlice, [src, soff, dst, doff, len] =>
    L.argArrKind f src != .boxed &&
    L.argArrKind f dst != .boxed &&
    L.arrKind f x != .boxed &&
    argMatchesRawness L f true soff &&
    argMatchesRawness L f true doff &&
    argMatchesRawness L f true len
  | .ofList, _ | .toList, _ | .toLimbs, _ | .ofLimbs, _ => false
  | _, _ => false

/-- Whether `(.word w op)` is lowered directly on raw registers by `Rt.Lower.wordRawW`. -/
def wordOpRawSupported (w : Src.Width) (op : Src.WordOp) : Bool :=
  match op with
  | .add | .sub | .mul | .div | .mod | .land | .lor | .xor | .shiftLeft | .shiftRight
  | .complement | .neg | .ofNat | .toNat | .convert _ => true
  | .clz64 | .mulWideLo | .mulWideHi | .divWideQ | .divWideR
  | .addCarryLo | .addCarryOut | .subBorrowLo | .subBorrowOut => w == .w64
  | .decEq | .decLt | .decLe => false

/-- Check a scalar (non-array) primitive binding `x := prim op args`:
explicitly whitelists only primitives lowered raw by `Rt.LowerRaw.instrRaw`:
- `Rt.LowerRaw.wordRawW`-supported `.word w wop` with matching arity, raw destination,
  and raw arguments;
- `Rt.Lower.compareOf` comparisons (`.natBeq`, `.natBle`, `.natBlt`) with tagged
  `Bool` enum destination and raw (or small-literal) arguments;
- `Rt.LowerRaw.isNatRaw64` bounded `Nat` primitives with raw destination and raw arguments.
Rejects `.natPow`, `.natGcd`, `.natShl`, unsupported word ops, wrong arities,
and any `tagged ↔ raw` coercion. -/
def scalarPrimUnboxed (L : ArrLayout) (f : FunId) (x : Var) (op : Lam.Prim)
    (args : List Arg) : Bool :=
  match op with
  | .word w wop =>
    wordOpRawSupported w wop &&
    args.length == wop.arity &&
    (L.varWidth f x).isSome &&
    args.all (argMatchesRawness L f true)
  | .natBeq | .natBle | .natBlt =>
    match args with
    | [a, b] =>
      (L.varWidth f x).isNone &&
      let hasRaw :=
        (match a with | .var y => (L.varWidth f y).isSome | _ => false) ||
        (match b with | .var y => (L.varWidth f y).isSome | _ => false)
      if hasRaw then
        argMatchesRawness L f true a && argMatchesRawness L f true b
      else
        match a, b with
        | .lit (.nat na), .lit (.nat nb) => decide (na < 2 ^ 63) && decide (nb < 2 ^ 63)
        | _, _ => false
    | _ => false
  | _ =>
    Rt.LowerRaw.isNatRaw64 op args &&
    (L.varWidth f x).isSome &&
    args.all (argMatchesRawness L f true)

mutual
/-- Verify that `c` performs zero `tagged ↔ raw` boundary coercions, zero
non-0-arity constructor allocations, zero constructor/Nat.succ projections,
and zero boxed array operations under `L`. -/
def unboxedNoCoercions (F : Fir.Program) (L : ArrLayout) (f : FunId)
    (jMap : Src.NatMap (List Var)) : Code → Bool
  | .bind x r k =>
    let rOk := match r with
      | .arg a => argMatchesRawness L f (L.varWidth f x).isSome a
      | .ctor c _ => c.arity == 0 && (L.varWidth f x).isNone
      | .proj .. => false
      | .prim (.arr aop) args => arrPrimUnboxed L f x aop args
      | .prim op args => scalarPrimUnboxed L f x op args
      | .call g args =>
        match F.fun? g with
        | none => false
        | some gd =>
          (L.varWidth f x).isSome == (L.retWidth g).isSome &&
          argsMatchParams L f g args (gd.params.map (·.1))
    rOk && unboxedNoCoercions F L f jMap k
  | .jp j ps _ body k =>
    let jMap' := jMap.insert j ps
    unboxedNoCoercions F L f jMap' body && unboxedNoCoercions F L f jMap' k
  | .jmp j args =>
    match jMap.get? j with
    | none => false
    | some ps => argsMatchParams L f f args ps
  | .case x alts dflt =>
    (L.varWidth f x).isNone &&
    unboxedNoCoercionsAlts F L f jMap alts &&
    unboxedNoCoercionsOpt F L f jMap dflt
  | .ret a => argMatchesRawness L f (L.retWidth f).isSome a
  | .tcall g args =>
    match F.fun? g with
    | none => false
    | some gd =>
      (L.retWidth f).isSome == (L.retWidth g).isSome &&
      argsMatchParams L f g args (gd.params.map (·.1))
  | .trap => true

def unboxedNoCoercionsAlts (F : Fir.Program) (L : ArrLayout) (f : FunId)
    (jMap : Src.NatMap (List Var)) : List Alt → Bool
  | [] => true
  | .mk _ body :: rest =>
    unboxedNoCoercions F L f jMap body && unboxedNoCoercionsAlts F L f jMap rest

def unboxedNoCoercionsOpt (F : Fir.Program) (L : ArrLayout) (f : FunId)
    (jMap : Src.NatMap (List Var)) : Option Code → Bool
  | none => true
  | some c => unboxedNoCoercions F L f jMap c
end

/-- Complete FIR-level `@[unboxed]` check on function `f`:
1. `arrLayoutOk F L = true`;
2. `F.fun? f = some fd`;
3. every parameter, local variable, join parameter, and return satisfies
   `shapeUnboxed` with matching `L.varWidth`/`L.retWidth`;
4. `unboxedNoCoercions F L f .leaf fd.body = true`. -/
def funUnboxedFir (F : Fir.Program) (L : ArrLayout) (f : FunId) : Bool :=
  arrLayoutOk F L &&
  match F.fun? f with
  | none => false
  | some fd =>
    let fs := L.cert.fn f
    fd.params.all (fun p => varUnboxed L fs f p.1) &&
    (codeLocalVars fd.body).all (varUnboxed L fs f) &&
    retUnboxed L fs f &&
    unboxedNoCoercions F L f .leaf fd.body

/-- Diagnostic only: why `funUnboxedFir F L g` fails, naming the first offending variable or the
result. Never consulted by the checks. -/
def funUnboxedWhy (F : Fir.Program) (L : ArrLayout) (g : FunId) : String :=
  if !arrLayoutOk F L then "the array layout fails arrLayoutOk" else
  match F.fun? g with
  | none => "missing from the program"
  | some fd =>
    let fs := L.cert.fn g
    let desc (x : Var) : String :=
      s!"v{x}: shape {repr (fs.var x)}, raw width {repr (L.varWidth g x)}"
    match fd.params.find? (fun p => !varUnboxed L fs g p.1) with
    | some p => s!"parameter {desc p.1}"
    | none =>
      match (codeLocalVars fd.body).find? (fun x => !varUnboxed L fs g x) with
      | some x => s!"local {desc x}"
      | none =>
        if !retUnboxed L fs g then
          s!"result: shape {repr fs.ret}, raw width {repr (L.retWidth g)}"
        else "a tagged/raw boundary coercion"

/-! ## LIR defense-in-depth gate & top-level `checkUnboxed` -/

/-- Whether LIR function `fn` contains any `.fail .natOverflow` terminator (`D17` structural). -/
def lirHasNatOverflow (fn : Lir.Func) : Bool :=
  fn.blocks.toList.any (fun blk => blk.term == .fail .natOverflow)

/-- Exact runtime `Lir.FunId`s for boxed constructor allocators, constructor
reset/reuse wrappers, and boxed array operations on a plain-RC layout. -/
def boxedOrTaggedProcs (layout : Cfg.Rc.Native.Layout) (hasArrPrim : Bool) :
    List Lir.FunId :=
  let ctorIdxs := List.range layout.ctors.length
  let ctorAllocs : List Lir.FunId :=
    ctorIdxs.flatMap fun i => [layout.allocProc i, layout.allocWrapper i]
  if !hasArrPrim then
    ctorAllocs ++
      [layout.isUniqueProc] ++
      ctorIdxs.flatMap fun i =>
        [layout.resetWrapper i, layout.resetUWrapper i,
         layout.reuseWrapper i, layout.reuseUWrapper i]
  else
    let ops := Cfg.Rc.ArrayNative.opsFns layout
    let wf := Cfg.Rc.ArrayNative.wrapperFns layout
    let boxedArrWrappers : List Lir.FunId :=
      Rt.Rc.Array.supportedArrOps.filterMap fun op =>
        (Rt.Rc.Array.arrOpIndex op).map (Cfg.Rc.ArrayNative.arrOpWrapperId layout)
    let arrReuseProcs : List Lir.FunId :=
      [Cfg.Rc.ArrayNative.arrIsUniqueProc layout] ++
      ctorIdxs.flatMap fun i =>
        [Cfg.Rc.ArrayNative.arrResetWrapper layout i,
         Cfg.Rc.ArrayNative.arrResetUWrapper layout i,
         Cfg.Rc.ArrayNative.arrReuseWrapper layout i,
         Cfg.Rc.ArrayNative.arrReuseUWrapper layout i]
    ctorAllocs ++
      [ops.alloc, ops.incs, ops.copy,
       wf.size, wf.get, wf.set, wf.push, wf.pop, wf.extract, wf.copySlice,
       wf.ofList, wf.consCell, wf.toList,
       Cfg.Rc.ArrayUniq.setUniqId layout .boxed,
       Cfg.Rc.ArrayUniq.ensureUniqId layout .boxed] ++
      boxedArrWrappers ++ arrReuseProcs

/-- LIR defense-in-depth predicate: true iff `g` is missing from `P`, is a boxed
ctor/array/reuse procedure, contains any `.fail .natOverflow` terminator, or calls
any boxed ctor/array/reuse procedure. -/
def funcHasBoxedOrTaggedFallback (boxedProcs : List Lir.FunId) (P : Lir.Program)
    (g : Lir.FunId) : Bool :=
  match P.funcs[g]? with
  | some fn =>
    boxedProcs.contains g ||
    lirHasNatOverflow fn ||
    (lirCallees fn).any boxedProcs.contains
  | none => true

/-- Diagnostic only: why `funcHasBoxedOrTaggedFallback boxedProcs P g` holds. Never consulted by
the checks. -/
def fallbackWhy (boxedProcs : List Lir.FunId) (P : Lir.Program) (g : Lir.FunId) : String :=
  match P.funcs[g]? with
  | none => "missing from the program"
  | some fn =>
    if boxedProcs.contains g then s!"{fn.name} is a boxed procedure"
    else if lirHasNatOverflow fn then s!"{fn.name} has a natOverflow exit"
    else s!"{fn.name} calls {((lirCallees fn).filter boxedProcs.contains).map fun h =>
      ((P.funcs[h]?).map (·.name)).getD s!"{h}"}"

/-- Top-level fail-closed `@[unboxed]` gate over `Reach(f)` in LIR program `P`:
1. Fails closed when `arrLayout? = none` or `rcOwn? = none`;
2. Verifies `reach` is closed in `P` and contains `f`;
3. Verifies `arrLayoutOk rcOwn.fir L = true`;
4. Verifies every `g ∈ reach` has `!funcHasBoxedOrTaggedFallback boxedProcs P g`;
5. Verifies every reachable user function `g ∈ reach` (`g < cfgSize`) satisfies
   `funUnboxedFir rcOwn.fir L g = true`. -/
def checkUnboxed (cfgSize : Nat) (arrLayout? : Option ArrLayout)
    (rcOwn? : Option InPlaceOwnCtx) (boxedProcs : List Lir.FunId)
    (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) : Except String Unit := do
  let some L := arrLayout?
    | throw "unboxed: requires verified ArrLayout (missing arrLayout rejected)"
  let some rcOwn := rcOwn?
    | throw "unboxed: requires plain-RC ownership context (missing rcOwn rejected)"
  unless checkLirReachClosed P f reach do
    throw "unboxed: LIR call graph is not closed"
  unless arrLayoutOk rcOwn.fir L do
    throw "unboxed: ArrLayout failed arrLayoutOk validation"
  match reach.find? (funcHasBoxedOrTaggedFallback boxedProcs P) with
  | some g =>
    throw s!"unboxed: function {g} has .fail .natOverflow or boxed ctor/array fallback \
      ({fallbackWhy boxedProcs P g})"
  | none => pure ()
  match reach.find? (fun g => g < cfgSize && !funUnboxedFir rcOwn.fir L g) with
  | some g =>
    throw s!"unboxed: reachable user function {g} failed funUnboxedFir check \
      ({funUnboxedWhy rcOwn.fir L g})"
  | none => pure ()

/-! ## The scalar route

A program without array primitives lowers with the candidate's raw layout (`Cfg.Rc.Raw.withLayout`,
a `Cfg.Rc.RawLayout`: 64-bit raw registers and raw results), not with an `ArrLayout`. The check
runs `checkUnboxed` against that layout presented as an `ArrLayout` (`scalarArrLayout`, untrusted:
`arrLayoutOk` re-validates it) and then requires, on every reachable user function, that the
`ArrLayout` checked places exactly the registers and the result the raw layout places
(`rawAgrees`). -/

/-- The raw layout `R` as an `ArrLayout`: each raw register and raw result at width 64, under the
shape certificate the producer infers. -/
def scalarArrLayout (F : Fir.Program) (R : Cfg.Rc.RawLayout) : ArrLayout :=
  { cert := (Fir.ShapeInfer.run F).1
    vars := Src.NatMap.ofList (R.vars.toList.map fun (f, xs) =>
      (f, Src.NatMap.ofList (xs.map (·, Src.Width.w64))))
    rets := Src.NatMap.ofList (R.rets.map (·, Src.Width.w64)) }

/-- Whether `L` places the parameters, locals, join parameters and result of `g` exactly as the
raw layout `R` does: raw at width 64 iff `R` makes them raw. -/
def rawAgrees (F : Fir.Program) (L : ArrLayout) (R : Cfg.Rc.RawLayout) (g : FunId) : Bool :=
  match F.fun? g with
  | none => false
  | some fd =>
    (fd.params.map (·.1) ++ codeLocalVars fd.body).all (fun x =>
      L.varWidth g x == if R.isRaw g x then some .w64 else none) &&
    L.retWidth g == if R.retRaw g then some .w64 else none

/-- `checkUnboxed`, and on the scalar route (`raw? = some R`, the layout the lowering uses) the
agreement of the checked layout with `R` on every reachable user function. -/
def checkUnboxedRoute (cfgSize : Nat) (arrLayout? : Option ArrLayout)
    (raw? : Option Cfg.Rc.RawLayout) (rcOwn? : Option InPlaceOwnCtx)
    (boxedProcs : List Lir.FunId) (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) :
    Except String Unit := do
  checkUnboxed cfgSize arrLayout? rcOwn? boxedProcs P f reach
  match raw? with
  | none => pure ()
  | some R =>
    let some L := arrLayout?
      | throw "unboxed: requires verified ArrLayout (missing arrLayout rejected)"
    let some rcOwn := rcOwn?
      | throw "unboxed: requires plain-RC ownership context (missing rcOwn rejected)"
    match reach.find? (fun g => g < cfgSize && !rawAgrees rcOwn.fir L R g) with
    | some g => throw s!"unboxed: function {g}: the checked layout is not the scalar route's"
    | none => pure ()

end IxCC.Recheck.UnboxedCheck
