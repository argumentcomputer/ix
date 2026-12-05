import IxCC.Fir.Syntax

/-! # FIR-Level Known-Constructor Dispatch Reduction & Leaf-Wrapper Inlining (`Fir → Fir`)

A general, total, formally proved `Fir → Fir` optimization pass that:
1. Tracks locally constructed values `x := ctor ci as` in a constructor map `cenv`.
2. Reduces calls to:
   - leaf primitive wrappers (`f ps = bind r (prim op args) (ret r)`),
   - tail-forwarding wrappers (`f ps = tcall h args`),
   - arg-0 switch dispatchers (`f (p0 :: rest) = case p0 alts dflt`) when arg 0 is a known
     non-`Nat` constructor whose matching arm is a `tcall`, leaf `prim`, or `ret`,
   iterating up to `maxSteps` (= 4) reductions per call site (e.g. `worker → dispatch → primWrapper`).
3. Drops dead pure bindings (`ctor` and non-array `prim`) whose bound variable is unused in the
   continuation (cleaning up closure constructors and dead expressions exposed by step 2).

Every function is total (zero `partial`, zero `sorry`) and formally proved sound in
`IxCC.Own.Plain.Proof.SpecInline`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.SpecInline

open IxCC.Fir

/-- Maximum chained call reductions performed at a single call site. -/
def maxSteps : Nat := 4

/-- Whether all variable IDs in `xs` are pairwise distinct. -/
def allDistinct : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

/-- Whether every variable occurring in `a` belongs to `ps`. -/
def argVarsIn (ps : List Var) : Arg → Bool
  | .var x => ps.contains x
  | _ => true

/-- Whether every variable occurring in `as` belongs to `ps`. -/
def argsVarsIn (ps : List Var) : List Arg → Bool
  | [] => true
  | a :: rest => argVarsIn ps a && argsVarsIn ps rest

/-- Map parameters `ps` to corresponding arguments `as`. -/
def zipParams : List Var → List Arg → Src.NatMap Arg
  | p :: ps, a :: as => (zipParams ps as).insert p a
  | _, _ => .leaf

/-- Substitute variables in `a` using `m`. -/
def substArg (m : Src.NatMap Arg) : Arg → Arg
  | .var x => m.getD x (.var x)
  | a => a

/-- Substitute variables in `as` using `m`. -/
def substArgs (m : Src.NatMap Arg) : List Arg → List Arg
  | [] => []
  | a :: rest => substArg m a :: substArgs m rest

/-- Look up the matching arm for `key` in `alts`/`dflt`. -/
def findAlt (key : Key.CtorKey) : List Alt → Option Code → Option Code
  | [], d => d
  | .mk ak ab :: rest, d => if ak = key then some ab else findAlt key rest d

/-- Whether a variable `x` occurs free in `a`. -/
def argUsesVar (x : Var) : Arg → Bool
  | .var y => y == x
  | _ => false

/-- Whether a variable `x` occurs free in `as`. -/
def argsUseVar (x : Var) : List Arg → Bool
  | [] => false
  | a :: rest => argUsesVar x a || argsUseVar x rest

/-- Whether a variable `x` occurs free in `r`. -/
def rhsUsesVar (x : Var) : Rhs → Bool
  | .arg a => argUsesVar x a
  | .ctor _ as | .call _ as | .prim _ as => argsUseVar x as
  | .proj y _ _ => y == x

mutual
/-- Whether variable `x` occurs free in `Code`. -/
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

/-- Erase a list of variables from a constructor map. -/
def eraseAll (m : Src.NatMap CtorInfo) : List Var → Src.NatMap CtorInfo
  | [] => m
  | x :: xs => eraseAll (m.erase x) xs

/-- Whether `c` is a simple inlineable body (`prim`, `ctor`, `tcall`, or `ret`) using only variables in `ps`. -/
inductive SimpleBody where
  | prim (op : Lam.Prim) (args : List Arg)
  | ctor (ci : CtorInfo) (args : List Arg)
  | tcall (callee : FunId) (args : List Arg)
  | ret (a : Arg)

/-- Recognize a simple body whose free variables all belong to `ps`. -/
def matchSimple (ps : List Var) : Code → Option SimpleBody
  | .bind r (.prim op args) (.ret (.var r')) =>
    if r == r' && argsVarsIn ps args then some (.prim op args) else none
  | .bind r (.ctor ci args) (.ret (.var r')) =>
    if r == r' && argsVarsIn ps args then some (.ctor ci args) else none
  | .tcall h args =>
    if argsVarsIn ps args then some (.tcall h args) else none
  | .ret a =>
    if argVarsIn ps a then some (.ret a) else none
  | _ => none

/-- Check whether `ci` is guaranteed not to be intercepted by `Val.asCtor` as a `Nat` ctor. -/
def isNonNatCtor (known : Lam.Known) (ci : CtorInfo) : Bool :=
  known.natZero != some ci.key && known.natSucc != some ci.key

/-- One step of call reduction: given callee `g` and arguments `as` under `cenv`,
return an equivalent `Rhs` (`.prim`, `.ctor`, `.arg`, or `.call`) when `g` is a leaf prim/ctor wrapper,
tail-forwarding wrapper, or arg-0 switch dispatcher called on a known non-`Nat` constructor. -/
def stepCall (P : Program) (cenv : Src.NatMap CtorInfo) (g : FunId) (as : List Arg) :
    Option Rhs :=
  match P.fun? g with
  | none => none
  | some fd =>
    let ps := fd.params.map (·.1)
    if as.length == ps.length && allDistinct ps then
      let m := zipParams ps as
      match matchSimple ps fd.body with
      | some (.prim op pargs) => some (.prim op (substArgs m pargs))
      | some (.ctor ci cargs) => some (.ctor ci (substArgs m cargs))
      | some (.tcall h targs) => some (.call h (substArgs m targs))
      | some (.ret a) => some (.arg (substArg m a))
      | none =>
        match fd.body, ps, as with
        | .case p0 alts dflt, p0' :: _, .var v0 :: _ =>
          if p0 == p0' then
            match cenv.get? v0 with
            | some ci =>
              if isNonNatCtor P.known ci then
                match findAlt ci.key alts dflt >>= matchSimple ps with
                | some (.prim op pargs) => some (.prim op (substArgs m pargs))
                | some (.ctor ci' cargs) => some (.ctor ci' (substArgs m cargs))
                | some (.tcall h targs) => some (.call h (substArgs m targs))
                | some (.ret a) => some (.arg (substArg m a))
                | none => none
              else none
            | none => none
          else none
        | _, _, _ => none
    else none

/-- Iterate `stepCall` up to `fuel` times while it keeps producing `.call` targets. -/
def simplifyCall (P : Program) (cenv : Src.NatMap CtorInfo) :
    Nat → FunId → List Arg → Option Rhs
  | 0, _, _ => none
  | fuel + 1, g, as =>
    match stepCall P cenv g as with
    | none => none
    | some (.call h as') =>
      match simplifyCall P cenv fuel h as' with
      | some r' => some r'
      | none => some (.call h as')
    | some r' => some r'

/-- Whether an `Rhs` can be dropped when its bound variable is unused (evaluates only to
`.ok _` or `.stuck`, never `.trap`, `.timeout`, or `.resource`). -/
def isDroppableRhs : Rhs → Bool
  | .ctor _ _ => true
  | .prim op _ => !op.isArr
  | .arg _ => true
  | _ => false

mutual
/-- Rewrite known-ctor dispatch calls, leaf wrappers, and dead pure bindings in `Code`. -/
def simpCode (P : Program) (cenv : Src.NatMap CtorInfo) : Code → Code
  | .bind x r body =>
    let r' := match r with
      | .call g as => (simplifyCall P cenv maxSteps g as).getD r
      | _ => r
    let cenv' := match r' with
      | .ctor ci _ => cenv.insert x ci
      | _ => cenv.erase x
    let body' := simpCode P cenv' body
    if isDroppableRhs r' && !usesVar x body' then body'
    else .bind x r' body'
  | .jp j ps rec b body =>
    .jp j ps rec (simpCode P (eraseAll cenv ps) b) (simpCode P cenv body)
  | .jmp j as => .jmp j as
  | .case s alts d => .case s (simpAlts P cenv alts) (simpOpt P cenv d)
  | .ret a => .ret a
  | .tcall g as =>
    match simplifyCall P cenv maxSteps g as with
    | some (.call h as') => .tcall h as'
    | some (.arg a') => .ret a'
    | some (.prim op as') => .bind 0 (.prim op as') (.ret (.var 0))
    | _ => .tcall g as
  | .trap => .trap

def simpAlts (P : Program) (cenv : Src.NatMap CtorInfo) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (simpCode P cenv b) :: simpAlts P cenv rest

def simpOpt (P : Program) (cenv : Src.NatMap CtorInfo) : Option Code → Option Code
  | none => none
  | some c => some (simpCode P cenv c)
end

/-- Structural union of two `Src.NatSet` tries. -/
def unionSet : Src.NatSet → Src.NatSet → Src.NatSet
  | .leaf, s => s
  | s, .leaf => s
  | .node v1 z1 o1, .node v2 z2 o2 =>
    .node (match v1 with | some u => some u | none => v2) (unionSet z1 z2) (unionSet o1 o2)

/-- Add free variable of `a` to `s`. -/
def addArgSet (s : Src.NatSet) : Arg → Src.NatSet
  | .var y => s.insert y
  | _ => s

/-- Add free variables of `as` to `s`. -/
def addArgsSet (s : Src.NatSet) : List Arg → Src.NatSet
  | [] => s
  | a :: rest => addArgSet (addArgsSet s rest) a

/-- Add free variables of `r` to `s`. -/
def addRhsSet (s : Src.NatSet) : Rhs → Src.NatSet
  | .arg a => addArgSet s a
  | .ctor _ as | .call _ as | .prim _ as => addArgsSet s as
  | .proj y _ _ => s.insert y

/-- Erase a list of variables from a `Src.NatSet`. -/
def eraseAllSet (s : Src.NatSet) : List Var → Src.NatSet
  | [] => s
  | x :: xs => eraseAllSet (s.erase x) xs

mutual
/-- Linear-time version of `simpCode` that tracks the exact free-variable set bottom-up so
dead-binding checks take O(log N) instead of re-walking the continuation. -/
def simpCodeFV (P : Program) (cenv : Src.NatMap CtorInfo) : Code → Code × Src.NatSet
  | .bind x r body =>
    let r' := match r with
      | .call g as => (simplifyCall P cenv maxSteps g as).getD r
      | _ => r
    let cenv' := match r' with
      | .ctor ci _ => cenv.insert x ci
      | _ => cenv.erase x
    let (body', bodyFV) := simpCodeFV P cenv' body
    if isDroppableRhs r' && !bodyFV.contains x then (body', bodyFV)
    else (.bind x r' body', addRhsSet (bodyFV.erase x) r')
  | .jp j ps rec b body =>
    let (b', bFV) := simpCodeFV P (eraseAll cenv ps) b
    let (body', bodyFV) := simpCodeFV P cenv body
    (.jp j ps rec b' body', unionSet (eraseAllSet bFV ps) bodyFV)
  | .jmp j as => (.jmp j as, addArgsSet .leaf as)
  | .case s alts d =>
    let (alts', altsFV) := simpAltsFV P cenv alts
    let (d', dFV) := simpOptFV P cenv d
    (.case s alts' d', (unionSet altsFV dFV).insert s)
  | .ret a => (.ret a, addArgSet .leaf a)
  | .tcall g as =>
    match simplifyCall P cenv maxSteps g as with
    | some (.call h as') => (.tcall h as', addArgsSet .leaf as')
    | some (.arg a') => (.ret a', addArgSet .leaf a')
    | some (.prim op as') => (.bind 0 (.prim op as') (.ret (.var 0)), addArgsSet .leaf as')
    | _ => (.tcall g as, addArgsSet .leaf as)
  | .trap => (.trap, .leaf)

def simpAltsFV (P : Program) (cenv : Src.NatMap CtorInfo) : List Alt → List Alt × Src.NatSet
  | [] => ([], .leaf)
  | .mk k b :: rest =>
    let (b', bFV) := simpCodeFV P cenv b
    let (rest', restFV) := simpAltsFV P cenv rest
    (.mk k b' :: rest', unionSet bFV restFV)

def simpOptFV (P : Program) (cenv : Src.NatMap CtorInfo) : Option Code → Option Code × Src.NatSet
  | none => (none, .leaf)
  | some c =>
    let (c', cFV) := simpCodeFV P cenv c
    (some c', cFV)
end

/-- Transform one function of `P` via known-ctor dispatch reduction and dead-binding cleanup. -/
def simpFun (P : Program) (fd : Fun) : Fun :=
  { fd with body := (simpCodeFV P .leaf fd.body).1 }

/-- Run known-ctor dispatch reduction and dead-binding cleanup over all functions of `P`. -/
def simpProg (P : Program) : Program :=
  { P with funs := P.funs.map (simpFun P) }

/-! ## Exact-clock constructor reconstruction elision (`elideCtorProg`) -/

mutual
/-- Whether variable `v` is never bound (by `bind` or `jp` parameters) anywhere in `c`. -/
def varNotBound (v : Var) : Code → Bool
  | .bind x _ k => (x != v) && varNotBound v k
  | .jp _ ps _ b k => !ps.contains v && varNotBound v b && varNotBound v k
  | .case _ alts d => varNotBoundAlts v alts && varNotBoundOpt v d
  | .jmp .. | .ret _ | .tcall .. | .trap => true

def varNotBoundAlts (v : Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => varNotBound v b && varNotBoundAlts v rest

def varNotBoundOpt (v : Var) : Option Code → Bool
  | none => true
  | some c => varNotBound v c
end

/-- Substitute variable-to-variable aliases in an `Arg`. -/
def substVarArg (al : Src.NatMap Var) : Arg → Arg
  | .var x => .var (al.getD x x)
  | a => a

def substVarArgs (al : Src.NatMap Var) : List Arg → List Arg
  | [] => []
  | a :: rest => substVarArg al a :: substVarArgs al rest

def substVarRhs (al : Src.NatMap Var) : Rhs → Rhs
  | .arg a => .arg (substVarArg al a)
  | .ctor c as => .ctor c (substVarArgs al as)
  | .proj y ck i => .proj (al.getD y y) ck i
  | .prim op as => .prim op (substVarArgs al as)
  | .call g as => .call g (substVarArgs al as)

def eraseAllVar (al : Src.NatMap Var) : List Var → Src.NatMap Var
  | [] => al
  | x :: xs => eraseAllVar (al.erase x) xs

/-- Whether constructor metadata `c` matches the program's constructor table (or is `.arr`). -/
def ctorCanonical (P : Program) (c : CtorInfo) : Bool :=
  c.key == .arr || P.ctorInfo? c.key == some c

mutual
def codeCtorsCanonical (P : Program) : Code → Bool
  | .bind _ (.ctor c _) k => ctorCanonical P c && codeCtorsCanonical P k
  | .bind _ _ k => codeCtorsCanonical P k
  | .jp _ _ _ b k => codeCtorsCanonical P b && codeCtorsCanonical P k
  | .case _ alts d => altsCtorsCanonical P alts && optCtorsCanonical P d
  | .jmp .. | .ret _ | .tcall .. | .trap => true

def altsCtorsCanonical (P : Program) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeCtorsCanonical P b && altsCtorsCanonical P rest

def optCtorsCanonical (P : Program) : Option Code → Bool
  | none => true
  | some c => codeCtorsCanonical P c
end

def funsCtorsCanonical (P : Program) : Src.NatMap Fun → Bool
  | .leaf => true
  | .node v z o =>
    (match v with | none => true | some fd => codeCtorsCanonical P fd.body) &&
    funsCtorsCanonical P z && funsCtorsCanonical P o

/-- Whole-program canonicality check ensuring every `Val.ctor` produced at runtime has
table-consistent `CtorInfo` metadata and arity. -/
def allCtorsCanonical (P : Program) : Bool :=
  (match P.known.boolTrue.bind P.ctorInfo? with | some c => c.arity == 0 | none => true) &&
  (match P.known.boolFalse.bind P.ctorInfo? with | some c => c.arity == 0 | none => true) &&
  funsCtorsCanonical P P.funs

abbrev ProjEnv := List (Var × Var × Key.CtorKey × Nat)

def lookupProj (z : Var) : ProjEnv → Option (Var × Key.CtorKey × Nat)
  | [] => none
  | (w, y, ck, j) :: rest => if w == z then some (y, ck, j) else lookupProj z rest

def penvKill (penv : ProjEnv) (x : Var) : ProjEnv :=
  penv.filter fun (w, y, _, _) => w != x && y != x

def penvKillAll (penv : ProjEnv) (ps : List Var) : ProjEnv :=
  penv.filter fun (w, y, _, _) => !ps.contains w && !ps.contains y

def matchReconstructArgs (penv : ProjEnv) (y : Var) (ck : Key.CtorKey) : Nat → List Arg → Bool
  | _, [] => true
  | idx, .var z :: rest =>
    match lookupProj z penv with
    | some (y', ck', j') =>
      y' == y && ck' == ck && j' == idx && matchReconstructArgs penv y ck (idx + 1) rest
    | none => false
  | _, _ :: _ => false

/-- Recognize a constructor application `ctor ci [z_0, ..., z_{k-1}]` (`k ≥ 1`) whose arguments
are all live field projections `z_j := y.ci.j` from the same canonical non-`Nat` value `y`. -/
def matchReconstruct (P : Program) (penv : ProjEnv) (ci : CtorInfo) (as : List Arg) : Option Var :=
  if ci.arity ≥ 1 && as.length == ci.arity && ci.key != .arr &&
      isNonNatCtor P.known ci && P.ctorInfo? ci.key == some ci then
    match as with
    | .var z0 :: rest =>
      match lookupProj z0 penv with
      | some (y, ck, 0) =>
        if ck == ci.key && matchReconstructArgs penv y ci.key 1 rest then some y else none
      | _ => none
    | _ => none
  else none

mutual
/-- Elide redundant constructor reconstructions `x := ctor ci [y.ci.0 .. y.ci.(k-1)]`, replacing
`x` with `y` (directly aliased when `y` is never rebound in the continuation, else bound via
`x := y`). -/
def elideCtorCode (P : Program) (penv : ProjEnv) (al : Src.NatMap Var) : Code → Code
  | .bind x (.ctor ci as) k =>
    let as' := substVarArgs al as
    match matchReconstruct P penv ci as' with
    | some y =>
      if varNotBound y k then
        elideCtorCode P penv (al.insert x y) k
      else
        .bind x (.arg (.var y)) (elideCtorCode P (penvKill penv x) (al.erase x) k)
    | none =>
      .bind x (.ctor ci as') (elideCtorCode P (penvKill penv x) (al.erase x) k)
  | .bind x (.proj y ck idx) k =>
    let y' := al.getD y y
    let penv1 := penvKill penv x
    let penv2 :=
      if x != y' && ck != .arr && P.known.natZero != some ck && P.known.natSucc != some ck then
        (x, y', ck, idx) :: penv1
      else penv1
    .bind x (.proj y' ck idx) (elideCtorCode P penv2 (al.erase x) k)
  | .bind x r k =>
    .bind x (substVarRhs al r) (elideCtorCode P (penvKill penv x) (al.erase x) k)
  | .jp j ps rec b k =>
    .jp j ps rec
      (elideCtorCode P (penvKillAll penv ps) (eraseAllVar al ps) b)
      (elideCtorCode P penv al k)
  | .jmp j as => .jmp j (substVarArgs al as)
  | .case s alts d =>
    .case (al.getD s s) (elideCtorAlts P penv al alts) (elideCtorOpt P penv al d)
  | .ret a => .ret (substVarArg al a)
  | .tcall g as => .tcall g (substVarArgs al as)
  | .trap => .trap

def elideCtorAlts (P : Program) (penv : ProjEnv) (al : Src.NatMap Var) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (elideCtorCode P penv al b) :: elideCtorAlts P penv al rest

def elideCtorOpt (P : Program) (penv : ProjEnv) (al : Src.NatMap Var) : Option Code → Option Code
  | none => none
  | some c => some (elideCtorCode P penv al c)
end

def elideCtorFun (P : Program) (fd : Fun) : Fun :=
  { fd with body := elideCtorCode P [] .leaf fd.body }

/-- Run constructor reconstruction elision over `P` whenever `allCtorsCanonical P` holds. -/
def elideCtorProg (P : Program) : Program :=
  if allCtorsCanonical P then
    { P with funs := P.funs.map (elideCtorFun P) }
  else P

/-- Run `SpecInline` (known-ctor dispatch reduction, dead pure binding cleanup, and constructor
reconstruction elision) over all functions of `P`. -/
def run (P : Program) : Program :=
  elideCtorProg (simpProg P)

end IxCC.Own.Plain.SpecInline
