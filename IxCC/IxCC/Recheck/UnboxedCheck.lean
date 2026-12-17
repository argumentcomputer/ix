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
3. **Raw-program gate (`checkUnboxed`), run on the raw program of the lowering
   (`Cfg.Rc.ArrayNative.rawProgram`, before `ArrayInline` and `Lir.Opt`):**
   - Fails closed when `arrLayout? = none` or `rcOwn? = none`;
   - Admits in `Reach(f)` only source functions and the runtime procedures
     `Cfg.Rc.RawGate.allow layout ll .unboxed` names (size classes, `Nat` procedures, packed
     arrays, cell counts and the static drop): no constructor cell, constructor reset/reuse or
     boxed array procedure; any other is refused by id and role;
   - Bans `.fail .natOverflow` terminators anywhere in `Reach(f)` (`funcHasNatOverflow`);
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

/-! ## Raw-program gate & top-level `checkUnboxed` -/

/-- Whether LIR function `fn` contains any `.fail .natOverflow` terminator (`D17` structural). -/
def lirHasNatOverflow (fn : Lir.Func) : Bool :=
  fn.blocks.toList.any (fun blk => blk.term == .fail .natOverflow)

/-- Whether `g` is missing from `P` or has a `.fail .natOverflow` terminator. -/
def funcHasNatOverflow (P : Lir.Program) (g : Lir.FunId) : Bool :=
  match P.funcs[g]? with
  | some fn => lirHasNatOverflow fn
  | none => true

/-- Top-level fail-closed `@[unboxed]` gate over `Reach(f)` in the raw program `P`:
1. Fails closed when `arrLayout? = none` or `rcOwn? = none`;
2. Verifies `reach` is closed in `P` and contains `f`;
3. Verifies `arrLayoutOk rcOwn.fir L = true`;
4. Verifies every `g ∈ reach` is a source function (`< rcOwn.layout.sourceCount`) or a runtime
   procedure `Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .unboxed` admits;
5. Verifies no `g ∈ reach` has a `.fail .natOverflow` terminator;
6. Verifies every reachable user function `g ∈ reach` (`g < cfgSize`) satisfies
   `funUnboxedFir rcOwn.fir L g = true`. -/
def checkUnboxed (cfgSize : Nat) (arrLayout? : Option ArrLayout)
    (rcOwn? : Option InPlaceOwnCtx)
    (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) : Except String Unit := do
  let some L := arrLayout?
    | throw "unboxed: requires verified ArrLayout (missing arrLayout rejected)"
  let some rcOwn := rcOwn?
    | throw "unboxed: requires plain-RC ownership context (missing rcOwn rejected)"
  unless checkLirReachClosed P f reach do
    throw "unboxed: LIR call graph is not closed"
  unless arrLayoutOk rcOwn.fir L do
    throw "unboxed: ArrLayout failed arrLayoutOk validation"
  match Cfg.Rc.RawGate.firstRefused rcOwn.layout.sourceCount
      (Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .unboxed) reach with
  | some g =>
    let role := Cfg.Rc.RawGate.procRole rcOwn.layout g
    throw s!"unboxed: function {g} ({role}) reachable from f{f} is not admitted by @[unboxed]"
  | none => pure ()
  match reach.find? (funcHasNatOverflow P) with
  | some g =>
    throw s!"unboxed: function {g} has a natOverflow exit (.fail .natOverflow)"
  | none => pure ()
  match reach.find? (fun g => g < cfgSize && !funUnboxedFir rcOwn.fir L g) with
  | some g =>
    throw s!"unboxed: reachable user function {g} failed funUnboxedFir check \
      ({funUnboxedWhy rcOwn.fir L g})"
  | none => pure ()

end IxCC.Recheck.UnboxedCheck
