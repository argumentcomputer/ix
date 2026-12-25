import IxCC.Fir.Semantics
import IxCC.Own.Plain.CopyGate

/-! # Certified Multi-Value Return Unboxing (`IxCC.Own.Plain.UnboxReturn`)

A pure, total `Fir.Program → Fir.Program` worker-wrapper / continuation-fusion
pass that eliminates heap allocations of returned products and small structs
(`1 ≤ c.arity ≤ 4`, e.g. `Prod`, 3-tuples, 4-tuples):

For an internal function `g` (non-recursive or self-tail-recursive, including
functions with internal recursive join-point loops) whose every return path
constructs the same non-`Nat` single constructor `c` (`ctor c [e_0, ..., e_{a-1}]`),
and a call site `bind r (call g as) k(r)` where `r` is destructured via `.proj`
or `.case`:

* Allocates a non-recursive multi-parameter join point `jp jCont (u_0, ..., u_{a-1})`
  receiving all `a` returned fields directly as unboxed SSA parameters.
* Unpacks `k(r)` inside `jCont`: projections `x := proj r c.key i` become
  zero-copy variable aliases `x ↦ u_i`, `case r` folds statically to the `c.key`
  arm, and any escaping use of `r` on a cold branch materializes
  `r := ctor c [u_0, ..., u_{a-1}]` lazily on that branch only.
* Rewrites `g`'s body so every return of `z := ctor c [e_0, ..., e_{a-1}]`
  drops the dead `ctor c` allocation and jumps directly to `jmp jCont [e_0, ..., e_{a-1}]`,
  and every self-tail-call `tcall g bs` becomes a recursive `jmp jLoop bs`.
* Keeps the original function `g` intact so exported roots and pure escaping
  callers continue calling `g` without overhead or code duplication.

Semantic soundness (`run_sim`, `unboxReturn_sound`, `run_retained`) is proved in
`IxCC.Own.Plain.Proof.UnboxReturn`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UnboxReturn

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Fun Program CtorInfo)

/-! ## Tuning bounds (untrusted oracle heuristics) -/

def maxArity : Nat := 16
def maxCalleeCost : Nat := 320
def maxCallerSize : Nat := 1000
def minProgGrowth : Nat := 8192

/-! ## Basic variable, join-ID, and scope helpers -/

def allDistinct : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

def varBoundArg : Arg → Nat
  | .var x => x + 1
  | _ => 0

def varBoundArgs : List Arg → Nat
  | [] => 0
  | a :: rest => max (varBoundArg a) (varBoundArgs rest)

def varBoundRhs : Rhs → Nat
  | .arg a => varBoundArg a
  | .ctor _ as | .call _ as | .prim _ as => varBoundArgs as
  | .proj x _ _ => x + 1

def varBoundList : List Var → Nat
  | [] => 0
  | x :: xs => max (x + 1) (varBoundList xs)

mutual
def varBoundCode : Code → Nat
  | .bind x r k => max (x + 1) (max (varBoundRhs r) (varBoundCode k))
  | .jp _ ps _ b k => max (varBoundList ps) (max (varBoundCode b) (varBoundCode k))
  | .jmp _ as | .tcall _ as => varBoundArgs as
  | .case x alts d => max (x + 1) (max (varBoundAlts alts) (varBoundOpt d))
  | .ret a => varBoundArg a
  | .trap => 0

def varBoundAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (varBoundCode b) (varBoundAlts rest)

def varBoundOpt : Option Code → Nat
  | none => 0
  | some c => varBoundCode c
end

def varBoundFun (fd : Fun) : Nat :=
  max (varBoundList (fd.params.map (·.1))) (varBoundCode fd.body)

mutual
def joinBoundCode : Code → Nat
  | .bind _ _ k => joinBoundCode k
  | .jp j _ _ b k => max (j + 1) (max (joinBoundCode b) (joinBoundCode k))
  | .jmp j _ => j + 1
  | .case _ alts d => max (joinBoundAlts alts) (joinBoundOpt d)
  | .ret _ | .tcall .. | .trap => 0

def joinBoundAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (joinBoundCode b) (joinBoundAlts rest)

def joinBoundOpt : Option Code → Nat
  | none => 0
  | some c => joinBoundCode c
end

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

/-- Whether `c` is not intercepted by `Val.asCtor` as a `Nat` constructor. -/
def isNonNatCtor (known : Lam.Known) (c : CtorInfo) : Bool :=
  known.natZero != some c.key && known.natSucc != some c.key

/-- Whether `fd` carries written ownership/borrowing contracts that must remain
intact for verifier enforcement. -/
def hasWrittenContract (fd : Fun) : Bool :=
  fd.result.isUnique || fd.contracts.any (fun c => c.isBorrowed || c.isUnique)

mutual
/-- Whether `z` is never read anywhere in `c` except possibly in `.ret (.var z)`. -/
def usedOnlyInRet (z : Var) : Code → Bool
  | .bind y r k => !rhsUsesVar z r && (y == z || usedOnlyInRet z k)
  | .jp _ ps _ b k => (ps.contains z || usedOnlyInRet z b) && usedOnlyInRet z k
  | .jmp _ as | .tcall _ as => !argsUseVar z as
  | .case x alts d => (x != z) && usedOnlyInRetAlts z alts && usedOnlyInRetOpt z d
  | .ret _ | .trap => true

def usedOnlyInRetAlts (z : Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => usedOnlyInRet z b && usedOnlyInRetAlts z rest

def usedOnlyInRetOpt (z : Var) : Option Code → Bool
  | none => true
  | some c => usedOnlyInRet z c
end

mutual
/-- Whether `r` is destructured at least once by `.proj r ck _` or `.case r` matching `ck`. -/
def hasProjOrCase (r : Var) (ck : Key.CtorKey) : Code → Bool
  | .bind x (.proj y ck' _) k =>
    (y == r && ck' == ck) || (x != r && hasProjOrCase r ck k)
  | .bind x _ k => x != r && hasProjOrCase r ck k
  | .jp _ ps _ b k => (!ps.contains r && hasProjOrCase r ck b) || hasProjOrCase r ck k
  | .case x alts d =>
    (x == r && alts.any (fun a => a.key == ck)) ||
      hasProjOrCaseAlts r ck alts || hasProjOrCaseOpt r ck d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def hasProjOrCaseAlts (r : Var) (ck : Key.CtorKey) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasProjOrCase r ck b || hasProjOrCaseAlts r ck rest

def hasProjOrCaseOpt (r : Var) (ck : Key.CtorKey) : Option Code → Bool
  | none => false
  | some c => hasProjOrCase r ck c
end

mutual
/-- Whether `r` has a non-projection, non-matching-`case` use in `code` requiring
materialization of `r := ctor c [u_0..]` before entering a join point. -/
def needsMaterialize (r : Var) (ck : Key.CtorKey) : Code → Bool
  | .bind x (.proj y ck' _) k =>
    (y == r && ck' != ck) || (x != r && needsMaterialize r ck k)
  | .bind x rhs k => rhsUsesVar r rhs || (x != r && needsMaterialize r ck k)
  | .jp _ ps _ b k => (!ps.contains r && needsMaterialize r ck b) || needsMaterialize r ck k
  | .jmp _ as | .tcall _ as => argsUseVar r as
  | .case s alts d =>
    (s == r && !alts.any (fun a => a.key == ck)) ||
      needsMaterializeAlts r ck alts || needsMaterializeOpt r ck d
  | .ret a => argUsesVar r a
  | .trap => false

def needsMaterializeAlts (r : Var) (ck : Key.CtorKey) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => needsMaterialize r ck b || needsMaterializeAlts r ck rest

def needsMaterializeOpt (r : Var) (ck : Key.CtorKey) : Option Code → Bool
  | none => false
  | some c => needsMaterialize r ck c
end

/-! ## Callee product-return analysis -/

/-- Erase `x` and every entry whose field argument list mentions `x`. -/
def eraseUsing (x : Var) (cm : List (Var × List Arg)) : List (Var × List Arg) :=
  cm.filter fun (z, es) => z != x && !argsUseVar x es

def eraseUsingList (xs : List Var) (cm : List (Var × List Arg)) : List (Var × List Arg) :=
  xs.foldl (fun acc x => eraseUsing x acc) cm

def lookupCtorArgs (z : Var) : List (Var × List Arg) → Option (List Arg)
  | [] => none
  | (x, es) :: rest => if x == z then some es else lookupCtorArgs z rest

mutual
/-- Find the candidate product constructor returned by the first `.ret (.var z)`
whose `z` was bound to a small non-`Nat` constructor (`1 ≤ c.arity ≤ maxArity`). -/
def findReturnCtor (known : Lam.Known) (cm : List (Var × CtorInfo)) : Code → Option CtorInfo
  | .bind z (.ctor ci es) k =>
    let cm' := cm.filter (fun p => p.1 != z)
    let cm'' :=
      if isNonNatCtor known ci && 1 ≤ ci.arity && ci.arity ≤ maxArity && es.length == ci.arity then
        (z, ci) :: cm'
      else cm'
    findReturnCtor known cm'' k
  | .bind x _ k => findReturnCtor known (cm.filter (fun p => p.1 != x)) k
  | .jp _ ps _ b k =>
    let cmB := cm.filter (fun p => !ps.contains p.1)
    match findReturnCtor known cmB b with
    | some ci => some ci
    | none => findReturnCtor known cm k
  | .case _ alts d =>
    match findReturnCtorAlts known cm alts with
    | some ci => some ci
    | none => findReturnCtorOpt known cm d
  | .ret (.var z) => (cm.find? (fun p => p.1 == z)).map (·.2)
  | .ret _ | .jmp .. | .tcall .. | .trap => none

def findReturnCtorAlts (known : Lam.Known) (cm : List (Var × CtorInfo)) : List Alt → Option CtorInfo
  | [] => none
  | .mk _ b :: rest =>
    match findReturnCtor known cm b with
    | some ci => some ci
    | none => findReturnCtorAlts known cm rest

def findReturnCtorOpt (known : Lam.Known) (cm : List (Var × CtorInfo)) : Option Code → Option CtorInfo
  | none => none
  | some c => findReturnCtor known cm c
end

mutual
/-- Certified syntactic check that every return path in `c` either:
* returns a variable `z` locally bound in `cm` to `ctor ci es` (`es.length = ci.arity`),
* self-tail-calls `g` with `nParams` arguments (no non-tail self-calls to `g`), or
* traps / jumps to an in-scope join point (whose body is also checked). -/
def returnsProduct (g : FunId) (nParams : Nat) (ci : CtorInfo)
    (cm : List (Var × List Arg)) : Code → Bool
  | .bind z (.ctor c' es) k =>
    let cm' := eraseUsing z cm
    if c' == ci && es.length == ci.arity && !argsUseVar z es then
      returnsProduct g nParams ci ((z, es) :: cm') k
    else
      returnsProduct g nParams ci cm' k
  | .bind x (.call h _) k =>
    (h != g) && returnsProduct g nParams ci (eraseUsing x cm) k
  | .bind x _ k => returnsProduct g nParams ci (eraseUsing x cm) k
  | .jp _ ps _ b k =>
    returnsProduct g nParams ci (eraseUsingList ps cm) b &&
    returnsProduct g nParams ci cm k
  | .jmp _ _ => true
  | .case _ alts d =>
    returnsProductAlts g nParams ci cm alts &&
    returnsProductOpt g nParams ci cm d
  | .ret (.var z) =>
    match lookupCtorArgs z cm with
    | some es => es.length == ci.arity
    | none => false
  | .ret _ => false
  | .tcall h bs => h == g && bs.length == nParams
  | .trap => true

def returnsProductAlts (g : FunId) (nParams : Nat) (ci : CtorInfo)
    (cm : List (Var × List Arg)) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    returnsProduct g nParams ci cm b && returnsProductAlts g nParams ci cm rest

def returnsProductOpt (g : FunId) (nParams : Nat) (ci : CtorInfo)
    (cm : List (Var × List Arg)) : Option Code → Bool
  | none => true
  | some c => returnsProduct g nParams ci cm c
end

mutual
def hasSelfTcall (g : FunId) : Code → Bool
  | .bind _ _ k => hasSelfTcall g k
  | .jp _ _ _ b k => hasSelfTcall g b || hasSelfTcall g k
  | .case _ alts d => hasSelfTcallAlts g alts || hasSelfTcallOpt g d
  | .tcall h _ => h == g
  | .jmp .. | .ret _ | .trap => false

def hasSelfTcallAlts (g : FunId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasSelfTcall g b || hasSelfTcallAlts g rest

def hasSelfTcallOpt (g : FunId) : Option Code → Bool
  | none => false
  | some c => hasSelfTcall g c
end

mutual
def codeCost : Code → Nat
  | .bind _ (.call _ as) k => codeCost k + as.length + 2
  | .bind _ (.ctor _ as) k => codeCost k + as.length + 1
  | .bind _ _ k => codeCost k + 1
  | .jp _ ps _ b k => codeCost b + codeCost k + ps.length + 1
  | .jmp _ as | .tcall _ as => as.length + 1
  | .case _ alts d => codeCostAlts alts + codeCostOpt d + 2
  | .ret _ | .trap => 1

def codeCostAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => codeCost b + codeCostAlts rest

def codeCostOpt : Option Code → Nat
  | none => 0
  | some c => codeCost c
end

/-- Validated callee descriptor for multi-value return unboxing. -/
structure RetCallee where
  fd : Fun
  ctor : CtorInfo
  vars : Nat
  joins : Nat
  cost : Nat
  selfRec : Bool
  /-- Callers whose call sites this callee may not be spliced into (`CopyGate.denied`). -/
  deny : Src.NatSet := .leaf
  deriving Inhabited

abbrev RetEnv := Src.NatMap RetCallee

/-- Build the table of product-returning callees eligible for return unboxing. -/
def buildRetEnv (A : CopyGate.Gate) (P : Program) : RetEnv :=
  P.funList.foldl (fun env (g, fd) =>
    if allDistinct (fd.params.map (·.1)) && !hasWrittenContract fd then
      match findReturnCtor P.known [] fd.body with
      | none => env
      | some ci =>
        let cost := codeCost fd.body
        if isNonNatCtor P.known ci && 1 ≤ ci.arity && ci.arity ≤ maxArity &&
            cost ≤ maxCalleeCost &&
            returnsProduct g fd.params.length ci [] fd.body then
          env.insert g
            { fd := fd
              ctor := ci
              vars := varBoundFun fd
              joins := joinBoundCode fd.body
              cost := cost
              selfRec := hasSelfTcall g fd.body
              deny := CopyGate.denied A P fd.key }
        else env
    else env) .leaf

/-! ## Callee return-unboxing splicer (`spliceUnbox`) -/

def shiftArg (vOff : Nat) : Arg → Arg
  | .var x => .var (vOff + x)
  | a => a

def shiftArgs (vOff : Nat) (as : List Arg) : List Arg :=
  as.map (shiftArg vOff)

def shiftRhs (vOff : Nat) : Rhs → Rhs
  | .arg a => .arg (shiftArg vOff a)
  | .ctor ci as => .ctor ci (shiftArgs vOff as)
  | .proj x ck i => .proj (vOff + x) ck i
  | .prim op as => .prim op (shiftArgs vOff as)
  | .call f as => .call f (shiftArgs vOff as)

def bindParams (vOff : Nat) : List Var → List Arg → Code → Code
  | p :: ps, a :: as, body => .bind (vOff + p) (.arg a) (bindParams vOff ps as body)
  | _, _, body => body

mutual
/-- Splice a product-returning callee `g` into a caller's unboxed continuation join
`jCont`:
* drops dead `z := ctor ci es` bindings when `z` is used only in `.ret (.var z)`,
* rewrites `.ret (.var z)` directly to `.jmp jCont (shiftArgs vOff es)` (zero heap box),
* rewrites self-tail-calls `.tcall g bs` to `.jmp jLoop (shiftArgs vOff bs)`,
* shifts all local variable IDs by `vOff` and join IDs by `jOff`. -/
def spliceUnbox (g : FunId) (ci : CtorInfo) (vOff jOff : Nat)
    (jLoop : Option JoinId) (jCont : JoinId) (cm : List (Var × List Arg)) : Code → Code
  | .bind z (.ctor c' es) k =>
    let cm' := eraseUsing z cm
    if c' == ci && es.length == ci.arity && !argsUseVar z es then
      let cm'' := (z, es) :: cm'
      if usedOnlyInRet z k then
        spliceUnbox g ci vOff jOff jLoop jCont cm'' k
      else
        .bind (vOff + z) (.ctor c' (shiftArgs vOff es))
          (spliceUnbox g ci vOff jOff jLoop jCont cm'' k)
    else
      .bind (vOff + z) (.ctor c' (shiftArgs vOff es))
        (spliceUnbox g ci vOff jOff jLoop jCont cm' k)
  | .bind x r k =>
    .bind (vOff + x) (shiftRhs vOff r)
      (spliceUnbox g ci vOff jOff jLoop jCont (eraseUsing x cm) k)
  | .jp j ps rec b k =>
    .jp (jOff + j) (ps.map (vOff + ·)) rec
      (spliceUnbox g ci vOff jOff jLoop jCont (eraseUsingList ps cm) b)
      (spliceUnbox g ci vOff jOff jLoop jCont cm k)
  | .jmp j as => .jmp (jOff + j) (shiftArgs vOff as)
  | .case x alts d =>
    .case (vOff + x)
      (spliceUnboxAlts g ci vOff jOff jLoop jCont cm alts)
      (spliceUnboxOpt g ci vOff jOff jLoop jCont cm d)
  | .ret (.var z) =>
    match lookupCtorArgs z cm with
    | some es => .jmp jCont (shiftArgs vOff es)
    | none => .trap
  | .ret _ => .trap
  | .tcall h bs =>
    if h == g then
      match jLoop with
      | some jl => .jmp jl (shiftArgs vOff bs)
      | none => .tcall h (shiftArgs vOff bs)
    else .tcall h (shiftArgs vOff bs)
  | .trap => .trap

def spliceUnboxAlts (g : FunId) (ci : CtorInfo) (vOff jOff : Nat)
    (jLoop : Option JoinId) (jCont : JoinId) (cm : List (Var × List Arg)) :
    List Alt → List Alt
  | [] => []
  | .mk ck b :: rest =>
    .mk ck (spliceUnbox g ci vOff jOff jLoop jCont cm b) ::
      spliceUnboxAlts g ci vOff jOff jLoop jCont cm rest

def spliceUnboxOpt (g : FunId) (ci : CtorInfo) (vOff jOff : Nat)
    (jLoop : Option JoinId) (jCont : JoinId) (cm : List (Var × List Arg)) :
    Option Code → Option Code
  | none => none
  | some c => some (spliceUnbox g ci vOff jOff jLoop jCont cm c)
end

/-! ## Caller continuation unpacker (`unpackRetCode`) -/

def substArg (al : Src.NatMap Var) : Arg → Arg
  | .var x => .var (al.getD x x)
  | a => a

def substArgs (al : Src.NatMap Var) (as : List Arg) : List Arg :=
  as.map (substArg al)

def substRhs (al : Src.NatMap Var) : Rhs → Rhs
  | .arg a => .arg (substArg al a)
  | .ctor ci as => .ctor ci (substArgs al as)
  | .proj x ck i => .proj (al.getD x x) ck i
  | .prim op as => .prim op (substArgs al as)
  | .call f as => .call f (substArgs al as)

def eraseAll {α : Type} (m : Src.NatMap α) : List Var → Src.NatMap α
  | [] => m
  | x :: xs => eraseAll (m.erase x) xs

def fieldArgs (uBase arity : Nat) : List Arg :=
  (List.range arity).map fun j => .var (uBase + j)

def fieldVars (uBase arity : Nat) : List Var :=
  (List.range arity).map fun j => uBase + j

def countMatBranches (r : Var) (ck : Key.CtorKey) (alts : List Alt) (d : Option Code) : Nat :=
  let nAlts := alts.foldl (fun acc a => acc + if needsMaterialize r ck a.body then 1 else 0) 0
  let nD := match d with | none => 0 | some c => if needsMaterialize r ck c then 1 else 0
  nAlts + nD

mutual
/-- Unpack the returned product variable `r` (represented by unboxed parameters
`uBase .. uBase + ci.arity - 1`) inside a caller continuation:
* while `rBound = false`, projections `x := proj r ci.key j` (`x ≠ r`) are
  eliminated via alias `x ↦ uBase + j` (zero copy, zero allocation),
* `case r` folds statically into the matching `ci.key` arm (or default),
* any escaping use of `r` materializes `r := ctor ci [uBase..]` lazily on that
  path only and switches to `rBound = true`. -/
def unpackRetCode (r : Var) (ci : CtorInfo) (uBase : Nat)
    (al : Src.NatMap Var) (rBound : Bool) (code : Code) : Code :=
  match code with
  | .bind x (.proj y ck j) k =>
    if !rBound && y == r && ck == ci.key && j < ci.arity && (al.get? y).isNone then
      if x == r then
        .bind r (.arg (.var (uBase + j))) (unpackRetCode r ci uBase (al.erase r) true k)
      else
        unpackRetCode r ci uBase (al.insert x (uBase + j)) false k
    else
      let rhs' := substRhs al (.proj y ck j)
      let al' := al.erase x
      let rBound' := rBound || x == r
      if !rBound && rhsUsesVar r rhs' then
        .bind r (.ctor ci (fieldArgs uBase ci.arity))
          (.bind x rhs' (unpackRetCode r ci uBase al' true k))
      else
        .bind x rhs' (unpackRetCode r ci uBase al' rBound' k)
  | .bind x rhs k =>
    let rhs' := substRhs al rhs
    let al' := al.erase x
    let rBound' := rBound || x == r
    if !rBound && rhsUsesVar r rhs' then
      .bind r (.ctor ci (fieldArgs uBase ci.arity))
        (.bind x rhs' (unpackRetCode r ci uBase al' true k))
    else
      .bind x rhs' (unpackRetCode r ci uBase al' rBound' k)
  | .jp j ps rec b k =>
    let alB := eraseAll al ps
    if !rBound && (ps.contains r || needsMaterialize r ci.key b) then
      .bind r (.ctor ci (fieldArgs uBase ci.arity))
        (.jp j ps rec (unpackRetCode r ci uBase alB true b) (unpackRetCode r ci uBase al true k))
    else
      .jp j ps rec (unpackRetCode r ci uBase alB rBound b) (unpackRetCode r ci uBase al rBound k)
  | .jmp j as =>
    let as' := substArgs al as
    if !rBound && argsUseVar r as' then
      .bind r (.ctor ci (fieldArgs uBase ci.arity)) (.jmp j as')
    else
      .jmp j as'
  | .case x alts d =>
    let x' := al.getD x x
    if !rBound && x' == r then
      unpackRetCase r ci uBase al alts d
    else if !rBound && countMatBranches r ci.key alts d > 1 then
      .bind r (.ctor ci (fieldArgs uBase ci.arity))
        (.case x' (unpackRetAlts r ci uBase al true alts) (unpackRetOpt r ci uBase al true d))
    else
      .case x' (unpackRetAlts r ci uBase al rBound alts) (unpackRetOpt r ci uBase al rBound d)
  | .ret a =>
    let a' := substArg al a
    if !rBound && argUsesVar r a' then
      .bind r (.ctor ci (fieldArgs uBase ci.arity)) (.ret a')
    else
      .ret a'
  | .tcall g as =>
    let as' := substArgs al as
    if !rBound && argsUseVar r as' then
      .bind r (.ctor ci (fieldArgs uBase ci.arity)) (.tcall g as')
    else
      .tcall g as'
  | .trap => .trap
termination_by sizeOf code

def unpackRetCase (r : Var) (ci : CtorInfo) (uBase : Nat) (al : Src.NatMap Var)
    (alts : List Alt) (d : Option Code) : Code :=
  match alts, d with
  | [], some arm => unpackRetCode r ci uBase al false arm
  | [], none => .bind r (.ctor ci (fieldArgs uBase ci.arity)) (.case r [] none)
  | .mk key b :: rest, d =>
    if key = ci.key then unpackRetCode r ci uBase al false b
    else unpackRetCase r ci uBase al rest d
termination_by sizeOf alts + sizeOf d

def unpackRetAlts (r : Var) (ci : CtorInfo) (uBase : Nat)
    (al : Src.NatMap Var) (rBound : Bool) (alts : List Alt) : List Alt :=
  match alts with
  | [] => []
  | .mk key b :: rest =>
    .mk key (unpackRetCode r ci uBase al rBound b) ::
      unpackRetAlts r ci uBase al rBound rest
termination_by sizeOf alts

def unpackRetOpt (r : Var) (ci : CtorInfo) (uBase : Nat)
    (al : Src.NatMap Var) (rBound : Bool) (opt : Option Code) : Option Code :=
  match opt with
  | none => none
  | some c => some (unpackRetCode r ci uBase al rBound c)
termination_by sizeOf opt
end

/-! ## One-round program transformation (`unboxReturnWith`, `run`) -/

structure ExpSt where
  vOff : Nat
  jOff : Nat
  callerSz : Nat
  progRem : Nat

def pickRetCallee (renv : RetEnv) (self : FunId) (st : ExpSt)
    (r : Var) (g : FunId) (nArgs : Nat) (k : Code) : Option (RetCallee × Nat) :=
  match renv.get? g with
  | none => none
  | some rc =>
    let extra := if rc.selfRec then 4 else 2
    let cost := rc.cost + rc.fd.params.length + rc.ctor.arity + extra
    if g != self && !rc.deny.contains self && nArgs == rc.fd.params.length &&
        hasProjOrCase r rc.ctor.key k &&
        st.callerSz + cost ≤ maxCallerSize && cost ≤ st.progRem then
      some (rc, cost)
    else none

mutual
/-- Rewrite eligible product-returning call sites bottom-up within a function body. -/
def expandCode (renv : RetEnv) (self : FunId) (st : ExpSt) : Code → Code × ExpSt
  | .bind r (.call g as) k =>
    let (k', st1) := expandCode renv self st k
    match pickRetCallee renv self st1 r g as.length k' with
    | none => (.bind r (.call g as) k', st1)
    | some (rc, cost) =>
      let uBase := st1.vOff
      let jCont := st1.jOff
      let a := rc.ctor.arity
      let vOffBody := uBase + a
      let kUnpacked := unpackRetCode r rc.ctor uBase .leaf false k'
      if rc.selfRec then
        let jLoop := jCont + 1
        let jOffBody := jLoop + 1
        let spliced := spliceUnbox g rc.ctor vOffBody jOffBody (some jLoop) jCont [] rc.fd.body
        let loopParams := rc.fd.params.map (fun (p, _) => vOffBody + p)
        let body :=
          .jp jCont (fieldVars uBase a) false kUnpacked
            (.jp jLoop loopParams true spliced (.jmp jLoop as))
        let st2 : ExpSt :=
          { vOff := vOffBody + rc.vars
            jOff := jOffBody + rc.joins
            callerSz := st1.callerSz + cost
            progRem := st1.progRem - cost }
        (body, st2)
      else
        let jOffBody := jCont + 1
        let spliced := spliceUnbox g rc.ctor vOffBody jOffBody none jCont [] rc.fd.body
        let entry := bindParams vOffBody (rc.fd.params.map (·.1)) as spliced
        let body := .jp jCont (fieldVars uBase a) false kUnpacked entry
        let st2 : ExpSt :=
          { vOff := vOffBody + rc.vars
            jOff := jOffBody + rc.joins
            callerSz := st1.callerSz + cost
            progRem := st1.progRem - cost }
        (body, st2)
  | .bind x rhs k =>
    let (k', st1) := expandCode renv self st k
    (.bind x rhs k', st1)
  | .jp j ps rec b k =>
    let (b', st1) := expandCode renv self st b
    let (k', st2) := expandCode renv self st1 k
    (.jp j ps rec b' k', st2)
  | .case x alts d =>
    let (alts', st1) := expandAlts renv self st alts
    let (d', st2) := expandOpt renv self st1 d
    (.case x alts' d', st2)
  | c => (c, st)

def expandAlts (renv : RetEnv) (self : FunId) (st : ExpSt) :
    List Alt → List Alt × ExpSt
  | [] => ([], st)
  | .mk ck b :: rest =>
    let (b', st1) := expandCode renv self st b
    let (rest', st2) := expandAlts renv self st1 rest
    (.mk ck b' :: rest', st2)

def expandOpt (renv : RetEnv) (self : FunId) (st : ExpSt) :
    Option Code → Option Code × ExpSt
  | none => (none, st)
  | some c =>
    let (c', st1) := expandCode renv self st c
    (some c', st1)
end

def expandFun (renv : RetEnv) (self : FunId) (fd : Fun) (progRem : Nat) : Fun × Nat :=
  let v0 := max fd.vars (varBoundFun fd)
  let j0 := max fd.joins (joinBoundCode fd.body)
  let st0 : ExpSt := { vOff := v0, jOff := j0, callerSz := codeCost fd.body, progRem := progRem }
  let (body', st1) := expandCode renv self st0 fd.body
  ({ fd with body := body', vars := st1.vOff, joins := st1.jOff }, st1.progRem)

def mapFunsWithBudget (step : FunId → Fun → Nat → Fun × Nat) :
    Nat → Nat → Nat → Src.NatMap Fun → Src.NatMap Fun × Nat
  | _, _, bud, .leaf => (.leaf, bud)
  | base, w, bud, .node v z o =>
    let (v', bud1) := match v with
      | none => (none, bud)
      | some fd => let (fd', b') := step base fd bud; (some fd', b')
    let (z', bud2) := mapFunsWithBudget step base (2 * w) bud1 z
    let (o', bud3) := mapFunsWithBudget step (base + w) (2 * w) bud2 o
    (.node v' z' o', bud3)

/-- Parametric one-round return unboxing pass given a validated `RetEnv`. -/
def unboxReturnWith (renv : RetEnv) (P : Program) : Program :=
  let budget := max minProgGrowth (P.nodes / 2)
  let (funs', _) := mapFunsWithBudget (expandFun renv) 0 1 budget P.funs
  { P with funs := funs' }

/-- Single round of certified multi-value return unboxing. -/
def step (A : CopyGate.Gate) (P : Program) : Program :=
  unboxReturnWith (buildRetEnv A P) P

/-- Certified multi-value return unboxing pass (`Fir.Program → Fir.Program`). -/
def run (A : CopyGate.Gate) (P : Program) : Program :=
  step A P

/-! ## Pure diagnostic counters (for tests & metrics) -/

mutual
def countCtorInCode (ck : Key.CtorKey) : Code → Nat
  | .bind _ (.ctor ci _) k => (if ci.key == ck then 1 else 0) + countCtorInCode ck k
  | .bind _ _ k => countCtorInCode ck k
  | .jp _ _ _ b k => countCtorInCode ck b + countCtorInCode ck k
  | .case _ alts d => countCtorInAlts ck alts + countCtorInOpt ck d
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

def countCtorInAlts (ck : Key.CtorKey) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countCtorInCode ck b + countCtorInAlts ck rest

def countCtorInOpt (ck : Key.CtorKey) : Option Code → Nat
  | none => 0
  | some c => countCtorInCode ck c
end

mutual
def countProjInCode (ck : Key.CtorKey) : Code → Nat
  | .bind _ (.proj _ ck' _) k => (if ck' == ck then 1 else 0) + countProjInCode ck k
  | .bind _ _ k => countProjInCode ck k
  | .jp _ _ _ b k => countProjInCode ck b + countProjInCode ck k
  | .case _ alts d => countProjInAlts ck alts + countProjInOpt ck d
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

def countProjInAlts (ck : Key.CtorKey) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countProjInCode ck b + countProjInAlts ck rest

def countProjInOpt (ck : Key.CtorKey) : Option Code → Nat
  | none => 0
  | some c => countProjInCode ck c
end

end IxCC.Own.Plain.UnboxReturn
