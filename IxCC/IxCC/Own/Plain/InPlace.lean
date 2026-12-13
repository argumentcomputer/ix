import IxCC.Own.Plain.Owned
import IxCC.Own.Plain.Auto
import IxCC.Cfg.Rc.ArrayNative
import IxCC.Cfg.Rc.RawGate
import IxCC.Lir.Syntax

/-!
# Certified `@[in_place]` Performance Contract Checker (`IxCC.Own.Plain.InPlace`)

D17 kernel-reducible checker enforcing that an annotated function (and its
transitive call closure `Reach(f)`) executes all constructor reuse and array
mutations strictly in place with zero dynamic `isUnique`/COW fallbacks:

1. **Ownership-level check (`checkInPlaceCode`, `checkInPlaceProgramE`):**
   Stepping `DeepCtx` `Γ` over `Own.Plain.Code`:
   - every `.reset`, `.reuse`, and `.dropSlot` must have `uniq = true` (static
     uniqueness certified by `DeepCtx`, no runtime `isUnique` check);
   - `.ensureUnique` is unconditionally forbidden;
   - fresh non-0-arity `.ctor` allocations (`c.arity > 0`) are forbidden;
   - array mutations (`.set`, `.pop`, `.copySlice`) require
     `Γ.ctx.isUniq` on the mutated array operand;
   - `.push` is forbidden (growth: it may reallocate);
   - allocating array constructors (`.replicate`, `.extract`, `.ofList`,
     `.toList`, `.append`, `.toLimbs`, `.ofLimbs`) are forbidden;
   - direct and tail calls must stay closed inside `inPlaceFuns`.

2. **Raw-program gate (`checkInPlaceLir`), run on the raw program of the lowering
   (`Cfg.Rc.ArrayNative.rawProgram`, before `ArrayInline` and `Lir.Opt`):**
   - fails closed when `rcOwn? = none` (immortal / zero-RC routes);
   - checks `Reach(f)` is closed in `P`, every reachable function is a source function or a
     runtime procedure `Cfg.Rc.RawGate.allow layout ll .inPlace` admits (no allocation, no
     `isUnique` test, no dynamic `reset`/`reuse`, no copy-on-write), and every reachable
     source function `g < cfgSize` belongs to `inPlaceFuns`;
   - runs `checkInPlaceProgramE` under `inferDeepAuto`.
-/

set_option autoImplicit false

namespace IxCC.Own.Plain.InPlace

open IxCC.Fir (Var JoinId FunId Arg Rhs)
open IxCC.Own.Plain (Code Alt JCtx DeepCtx BorrowSigs UniqSigs DunSigs JUniq JDun
  erases nodupVars zipAnd checkDeepOwnedHonoured inferDeepAuto)

/-! ## Ownership-level `@[in_place]` checker (`D17` structural) -/

/-- Whether an array primitive `aop` applied to `args` in ownership context `Γ`
is read-only or a statically unique in-place mutation (zero COW, zero fresh
allocating constructors). `push` is refused even on a unique array: it grows the array, which
reallocates once the capacity is exhausted. -/
def arrOpInPlaceOk (Γ : DeepCtx) (aop : Src.ArrOp) (args : List Arg) : Bool :=
  match aop with
  | .empty | .size | .get => true
  | .set =>
    match args with
    | [.var a, _, _] => Γ.ctx.isUniq a
    | _ => false
  | .push => false
  | .pop =>
    match args with
    | [.var a] => Γ.ctx.isUniq a
    | _ => false
  | .copySlice =>
    match args with
    | [_, _, .var dst, _, _] => Γ.ctx.isUniq dst
    | _ => false
  | .replicate | .extract | .ofList | .toList | .append | .toLimbs | .ofLimbs => false

mutual
/-- Verify `@[in_place]` on one `Own.Plain.Code` body while stepping `DeepCtx` `Γ`. -/
def checkInPlaceCode (inPlaceFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx) (c : Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (natCells : Bool := false) : Except String Unit :=
  match c with
  | .act (.inc x n) k => do
    checkInPlaceCode inPlaceFuns Δ (← Γ.inc x n) k borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells
  | .act (.dec x) k => do
    checkInPlaceCode inPlaceFuns Δ (← Γ.dec x) k borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells
  | .bind x r k => do
    if Γ.ctx.known x then throw s!"v{x} rebound"
    match r with
    | .ctor ctor _ =>
      if ctor.arity > 0 then
        throw s!"in_place: fresh non-0-arity constructor allocation (arity {ctor.arity}) disallowed"
    | .call g _ =>
      unless inPlaceFuns.contains g do
        throw s!"in_place: call to non-in_place function f{g}"
    | .prim (.arr aop) args =>
      unless arrOpInPlaceOk Γ aop args do
        throw (match aop with
          | .push => "in_place: growth: array push may reallocate"
          | _ => s!"in_place: array op '{aop.name}' is not statically in-place")
    | _ => pure ()
    checkInPlaceCode inPlaceFuns Δ (← Γ.bindStepDeep x r borrows uniqs duns ctors natCells) k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .reset s x ctor fields uniq k => do
    unless uniq do
      throw s!"in_place: dynamic reset s{s} on v{x} disallowed"
    checkInPlaceCode inPlaceFuns Δ (← Γ.reset ctors s x ctor fields true known) k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .reuse x s ctor args uniq k => do
    unless uniq do
      throw s!"in_place: dynamic reuse v{x} of slot s{s} disallowed"
    checkInPlaceCode inPlaceFuns Δ (← Γ.reuse ctors x s ctor args true known) k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .dropSlot s k => do
    match Γ.ctx.rset.get? s with
    | some (_, true) =>
      checkInPlaceCode inPlaceFuns Δ (← Γ.dropSlot s) k
        borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
    | _ => throw s!"in_place: dynamic dropSlot s{s} disallowed"
  | .ensureUnique dst _ _ =>
    throw s!"in_place: dynamic ensureUnique v{dst} disallowed"
  | .jp j ps captured rec body k => do
    unless nodupVars captured do throw s!"join j{j}: repeated captured variable"
    Γ.ctx.needCaptured j captured
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    checkInPlaceCode inPlaceFuns (if rec then Δ.insert j captured else Δ)
      (Γ.enterWith captured ps us ds) body
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
    checkInPlaceCode inPlaceFuns (Δ.insert j captured) Γ k
      borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells
  | .jmp j args => do
    let some captured := Δ.get? j | throw s!"jump to unknown join j{j}"
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    let Γ ← Γ.takeOwnedUniqDunArgs [] us (zipAnd us ds) args
    let Γ ← Γ.takeVars captured
    Γ.ctx.closed s!"jump to j{j}"
  | .case x alts dflt => do
    Γ.ctx.need x "scrutinised"
    checkInPlaceAlts inPlaceFuns Δ Γ x alts borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells
    checkInPlaceOpt inPlaceFuns Δ Γ dflt borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells
  | .ret a => do
    match a with
    | .var y =>
      if retUniq && !Γ.ctx.isUniq y then
        throw s!"return v{y}: not statically unique for @unique return"
      if retDun && !Γ.isDun y then
        throw s!"return v{y}: not deeply unique for deep-unique return"
    | _ => pure ()
    (← Γ.takeArg a).ctx.closed "return"
  | .tcall g args => do
    unless inPlaceFuns.contains g do
      throw s!"in_place: tail call to non-in_place function f{g}"
    let bs := borrows.getD g []
    let (us, calleeRetU) := uniqs.getD g ([], false)
    let (ds, calleeRetD) := duns.getD g ([], false)
    if retUniq && !calleeRetU then
      throw s!"tail call of f{g}: callee does not guarantee @unique return"
    if retDun && !calleeRetD then
      throw s!"tail call of f{g}: callee does not guarantee deep-unique return"
    let Γ₁ ← Γ.takeOwnedUniqDunArgs bs us ds args
    Γ₁.ctx.checkTailBorrowed bs args
    Γ₁.ctx.closed s!"tail call of f{g}"
  | .trap => .ok ()

def checkInPlaceAlts (inPlaceFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx) (x : Var)
    (alts : List Alt)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (natCells : Bool := false) : Except String Unit :=
  match alts with
  | [] => .ok ()
  | .mk key body :: rest => do
    checkInPlaceCode inPlaceFuns Δ (Γ.setCtor x key) body borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells
    checkInPlaceAlts inPlaceFuns Δ Γ x rest borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells

def checkInPlaceOpt (inPlaceFuns : Src.NatSet) (Δ : JCtx) (Γ : DeepCtx) (dflt : Option Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq : Bool := false) (retDun : Bool := false)
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf)
    (natCells : Bool := false) : Except String Unit :=
  match dflt with
  | none => .ok ()
  | some c =>
    checkInPlaceCode inPlaceFuns Δ Γ c borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells
end

/-- Check `@[in_place]` on one function `f` in `F` against candidate body map `candidate`. -/
def checkInPlaceFun (F : Fir.Program) (candidate : Src.NatMap Code) (inPlaceFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) (f : FunId) : Except String Unit :=
  match F.fun? f, candidate.get? f with
  | some fd, some body => do
    unless erases body fd.body do
      throw s!"f{f}: ownership code does not erase to the Fir body"
    let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
      (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1
    match checkInPlaceCode inPlaceFuns .leaf Γ0 body borrows uniqs duns
        (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf) natCells with
    | .ok () => pure ()
    | .error e => throw s!"f{f}: {e}"
  | _, _ => throw s!"f{f}: missing"

/-- Check `@[in_place]` over every `f` in `fs` that is marked in `inPlaceFuns`. -/
def checkInPlaceFuns (F : Fir.Program) (candidate : Src.NatMap Code) (inPlaceFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : List FunId → Except String Unit
  | [] => .ok ()
  | f :: fs => do
    if inPlaceFuns.contains f then
      checkInPlaceFun F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells f
    checkInPlaceFuns F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells fs

/-- Full ownership-level `@[in_place]` check combined with `checkDeepOwnedHonoured`. -/
def checkInPlaceProgramE (F : Fir.Program) (candidate : Src.NatMap Code)
    (inPlaceFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Except String Unit := do
  unless checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells do
    throw "in_place: program failed deep-uniqueness ownership or written-contract check"
  checkInPlaceFuns F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells
    (List.range F.size)

def checkInPlaceProgram (F : Fir.Program) (candidate : Src.NatMap Code)
    (inPlaceFuns : Src.NatSet)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    (natCells : Bool := false) : Bool :=
  (checkInPlaceProgramE F candidate inPlaceFuns borrows uniqs duns jUniqsMap jDunsMap natCells).isOk

/-! ## LIR call-graph reachability and the raw-program `@[in_place]` gate -/

/-- All direct non-tail and tail callees of a LIR function (`D17` structural). -/
def lirCallees (fn : Lir.Func) : List Lir.FunId :=
  let nonTail := fn.blocks.toList.flatMap fun blk =>
    blk.body.toList.filterMap fun
      | .call _ g _ => some g
      | _ => none
  let tail := fn.blocks.toList.filterMap fun blk =>
    match blk.term with
    | .tail g _ => some g
    | _ => none
  nonTail ++ tail

/-- Check that `reach` contains `f`, lies within `P.funcs`, and is closed under
all direct LIR callees. -/
def checkLirReachClosed (P : Lir.Program) (f : Lir.FunId) (reach : List Lir.FunId) : Bool :=
  reach.contains f &&
  reach.all fun g =>
    match P.funcs[g]? with
    | none => false
    | some fn => (lirCallees fn).all fun h => reach.contains h

/-- Fuel-bounded LIR call-graph reachability from `f` (`D17` structural). -/
def computeLirReachLoop (P : Lir.Program) :
    Nat → List Lir.FunId → Src.NatSet → List Lir.FunId → Option (List Lir.FunId)
  | 0, _ :: _, _, _ => none
  | _, [], _, acc => some acc
  | fuel + 1, g :: todo, seen, acc =>
    if seen.contains g then
      computeLirReachLoop P fuel todo seen acc
    else
      match P.funcs[g]? with
      | none => none
      | some fn =>
        let cs := lirCallees fn
        let next := cs.filter fun h => !seen.contains h && !todo.contains h
        computeLirReachLoop P fuel (next ++ todo) (seen.insert g) (g :: acc)

def computeLirReach (P : Lir.Program) (f : Lir.FunId) : Option (List Lir.FunId) :=
  computeLirReachLoop P (P.funcs.size * 2 + 16) [f] .leaf []

/-- Plain-RC ownership witness bundled for `@[in_place]` verification, with the layout and list
layout of the raw program the gate runs on. -/
structure InPlaceOwnCtx where
  fir : Fir.Program
  own : Own.Plain.Program
  layout : Cfg.Rc.Native.Layout
  ll : Rt.Rc.Array.ListLayout := {}

/-- The array push procedures of the raw program's layout, the count-free unique push included
(it still reallocates once the capacity is exhausted). Diagnostic only: a refusal that reaches one
names it as growth. -/
def inPlaceGrowthProcs (l : Cfg.Rc.Native.Layout) : List Lir.FunId :=
  [(Cfg.Rc.ArrayNative.wrapperFns l).push] ++
    ((Rt.Rc.Array.arrOpIndex .push).map (Cfg.Rc.ArrayNative.arrOpWrapperId l)).toList ++
    Cfg.Rc.RawGate.packedWidths.flatMap fun pw =>
      [(Cfg.Rc.ArrayNative.packedKindFns l pw).push,
       Cfg.Rc.ArrayNative.opsPushUniqId l pw,
       Cfg.Rc.ArrayNative.pushUniqWrapId l pw] ++
        ((Rt.Rc.Array.packedOpIndex .push).map
          (Cfg.Rc.ArrayNative.arrPackedWrapperId l pw)).toList

/-- Diagnostic only: the refusal of the raw gate when `g` is the first function of `reach` it does
not admit. An array push anywhere in `reach` is named as growth; otherwise `g` is named with its
role in the layout. -/
def inPlaceRefusal (l : Cfg.Rc.Native.Layout) (reach : List Lir.FunId) (f g : Lir.FunId) :
    String :=
  match reach.find? (inPlaceGrowthProcs l).contains with
  | some p =>
    s!"in_place: growth: function {p} ({Cfg.Rc.RawGate.procRole l p}) reachable from f{f} is an \
      array push, which may reallocate"
  | none =>
    s!"in_place: function {g} ({Cfg.Rc.RawGate.procRole l g}) reachable from f{f} is not admitted \
      by @[in_place]"

/-- Top-level fail-closed `@[in_place]` gate over `Reach(f)` in the raw program `P`:
1. Fails closed when `rcOwn? = none` (immortal / zero-RC routes);
2. Verifies `reach` is closed in `P` and contains `f`;
3. Verifies every function in `reach` is a source function (`< rcOwn.layout.sourceCount`) or a
   runtime procedure `Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .inPlace` admits; any other is
   refused by id and role;
4. Verifies every reachable user function `g < cfgSize` belongs to `inPlaceFuns`;
5. Runs `checkInPlaceProgramE` under `inferDeepAuto`. -/
def checkInPlaceLir (cfgSize : Nat) (rcOwn? : Option InPlaceOwnCtx)
    (inPlaceFuns : Src.NatSet) (P : Lir.Program) (f : Lir.FunId)
    (reach : List Lir.FunId) : Except String Unit := do
  let some rcOwn := rcOwn?
    | throw "in_place: requires plain-RC ownership context (immortal/zero-RC route rejected)"
  unless checkLirReachClosed P f reach do
    throw "in_place: LIR call graph is not closed"
  match Cfg.Rc.RawGate.firstRefused rcOwn.layout.sourceCount
      (Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .inPlace) reach with
  | some g => throw (inPlaceRefusal rcOwn.layout reach f g)
  | none => pure ()
  match reach.find? (fun g => g < cfgSize && !inPlaceFuns.contains g) with
  | some g => throw s!"in_place: function {g} reachable from f{f} is not marked @[in_place]"
  | none => pure ()
  let (duns, jUniqsMap, jDunsMap) :=
    inferDeepAuto rcOwn.fir rcOwn.own.bodies rcOwn.own.borrows rcOwn.own.uniqs
  checkInPlaceProgramE rcOwn.fir rcOwn.own.bodies inPlaceFuns
    rcOwn.own.borrows rcOwn.own.uniqs duns jUniqsMap jDunsMap

end IxCC.Own.Plain.InPlace
