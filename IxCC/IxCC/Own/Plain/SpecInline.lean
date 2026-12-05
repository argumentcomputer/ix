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

/-- Peel leading field projections `.proj y ck' j` from the same scrutinee `s` and key `ck`. -/
def peelCtorProjs (s : Var) (ck : Key.CtorKey) (arity : Nat) : Code → Code
  | .bind x (.proj y ck' j) k =>
    if y == s && ck' == ck && j < arity then peelCtorProjs s ck arity k
    else .bind x (.proj y ck' j) k
  | c => c

mutual
/-- Whether `c` allocates a reusable non-`Nat`, non-array heap constructor of arity `arity`
(without entering nested `.jp` bodies, matching `Own.Plain.Live.hasMatchingCtor`). -/
def hasCtorOfArity (known : Lam.Known) (arity : Nat) : Code → Bool
  | .bind _ (.ctor ci _) k =>
    (ci.arity == arity && ci.key != .arr && isNonNatCtor known ci) || hasCtorOfArity known arity k
  | .bind _ _ k => hasCtorOfArity known arity k
  | .jp _ _ _ _ k => hasCtorOfArity known arity k
  | .case _ alts d => hasCtorOfArityAlts known arity alts || hasCtorOfArityOpt known arity d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def hasCtorOfArityAlts (known : Lam.Known) (arity : Nat) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasCtorOfArity known arity b || hasCtorOfArityAlts known arity rest

def hasCtorOfArityOpt (known : Lam.Known) (arity : Nat) : Option Code → Bool
  | none => false
  | some c => hasCtorOfArity known arity c
end

/-- Whether `c` reaches a `.case` branch after straight-line bindings/join declarations. -/
def hasCaseBranch : Code → Bool
  | .bind _ _ k => hasCaseBranch k
  | .jp _ _ _ _ k => hasCaseBranch k
  | .case _ _ _ => true
  | _ => false

/-- Whether arm `ck => body` of `case s` is an FBIP `reset`/`reuse` candidate whose scrutinee
`s` is dead after leading field projections and whose branching body allocates a same-arity
reusable heap constructor. Eliding a reconstruction `ctor ck [s.ck.0..] → s` inside one sub-arm
would make `s` live across the branch and block `reset s` for all sibling arms. -/
def isFbipReuseArm (P : Program) (s : Var) (ck : Key.CtorKey) (body : Code) : Bool :=
  if ck == .arr || P.known.natZero == some ck || P.known.natSucc == some ck then false
  else
    match P.ctorInfo? ck with
    | some ci =>
      if ci.arity ≥ 1 && ci.arity ≤ 8 then
        let rest := peelCtorProjs s ck ci.arity body
        !usesVar s rest && hasCaseBranch rest && hasCtorOfArity P.known ci.arity rest
      else false
    | none => false

mutual
/-- Elide redundant constructor reconstructions `x := ctor ci [y.ci.0 .. y.ci.(k-1)]`, replacing
`x` with `y` (directly aliased when `y` is never rebound in the continuation, else bound via
`x := y`), while skipping scrutinees in `blocked` that are active FBIP `reset`/`reuse` candidates. -/
def elideCtorCode (P : Program) (blocked : Src.NatSet) (penv : ProjEnv) (al : Src.NatMap Var) :
    Code → Code
  | .bind x (.ctor ci as) k =>
    let as' := substVarArgs al as
    match matchReconstruct P penv ci as' with
    | some y =>
      if varNotBound y k then
        elideCtorCode P blocked penv (al.insert x y) k
      else
        .bind x (.arg (.var y)) (elideCtorCode P (blocked.erase x) (penvKill penv x) (al.erase x) k)
    | none =>
      .bind x (.ctor ci as') (elideCtorCode P (blocked.erase x) (penvKill penv x) (al.erase x) k)
  | .bind x (.proj y ck idx) k =>
    let y' := al.getD y y
    let penv1 := penvKill penv x
    let penv2 :=
      if !blocked.contains y' && x != y' && ck != .arr && P.known.natZero != some ck && P.known.natSucc != some ck then
        (x, y', ck, idx) :: penv1
      else penv1
    .bind x (.proj y' ck idx) (elideCtorCode P (blocked.erase x) penv2 (al.erase x) k)
  | .bind x r k =>
    .bind x (substVarRhs al r) (elideCtorCode P (blocked.erase x) (penvKill penv x) (al.erase x) k)
  | .jp j ps rec b k =>
    .jp j ps rec
      (elideCtorCode P (eraseAllSet blocked ps) (penvKillAll penv ps) (eraseAllVar al ps) b)
      (elideCtorCode P blocked penv al k)
  | .jmp j as => .jmp j (substVarArgs al as)
  | .case s alts d =>
    let s' := al.getD s s
    .case s' (elideCtorAlts P s s' blocked penv al alts) (elideCtorOpt P blocked penv al d)
  | .ret a => .ret (substVarArg al a)
  | .tcall g as => .tcall g (substVarArgs al as)
  | .trap => .trap

def elideCtorAlts (P : Program) (s s' : Var) (blocked : Src.NatSet) (penv : ProjEnv)
    (al : Src.NatMap Var) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest =>
    let (blocked', penv') :=
      if isFbipReuseArm P s k b then (blocked.insert s', penvKill penv s')
      else (blocked, penv)
    .mk k (elideCtorCode P blocked' penv' al b) :: elideCtorAlts P s s' blocked penv al rest

def elideCtorOpt (P : Program) (blocked : Src.NatSet) (penv : ProjEnv) (al : Src.NatMap Var) :
    Option Code → Option Code
  | none => none
  | some c => some (elideCtorCode P blocked penv al c)
end

def elideCtorFun (P : Program) (fd : Fun) : Fun :=
  { fd with body := elideCtorCode P .leaf [] .leaf fd.body }

/-- Run constructor reconstruction elision over `P` whenever `allCtorsCanonical P` holds. -/
def elideCtorProg (P : Program) : Program :=
  if allCtorsCanonical P then
    { P with funs := P.funs.map (elideCtorFun P) }
  else P

/-! ## Non-recursive join-point constructor parameter unpacking (`unpackJpProg`) -/

def jpVarBoundArg : Arg → Nat | .var x => x + 1 | _ => 0
def jpVarBoundArgs : List Arg → Nat | [] => 0 | a :: r => max (jpVarBoundArg a) (jpVarBoundArgs r)
def jpVarBoundRhs : Rhs → Nat
  | .arg a => jpVarBoundArg a
  | .proj x _ _ => x + 1
  | .ctor _ as | .call _ as | .prim _ as => jpVarBoundArgs as
def jpVarBoundList : List Var → Nat | [] => 0 | x :: xs => max (x + 1) (jpVarBoundList xs)

mutual
def jpVarBoundCode : Code → Nat
  | .bind x r k => max (x + 1) (max (jpVarBoundRhs r) (jpVarBoundCode k))
  | .jp _ ps _ b k => max (jpVarBoundList ps) (max (jpVarBoundCode b) (jpVarBoundCode k))
  | .jmp _ as | .tcall _ as => jpVarBoundArgs as
  | .case x alts d => max (x + 1) (max (jpVarBoundAlts alts) (jpVarBoundOpt d))
  | .ret a => jpVarBoundArg a
  | .trap => 0
def jpVarBoundAlts : List Alt → Nat | [] => 0 | .mk _ b :: r => max (jpVarBoundCode b) (jpVarBoundAlts r)
def jpVarBoundOpt : Option Code → Nat | none => 0 | some c => jpVarBoundCode c
end

def jpVarBoundFun (fd : Fun) : Nat :=
  max (jpVarBoundList (fd.params.map (·.1))) (jpVarBoundCode fd.body)

def replaceAt {α : Type} : Nat → List α → List α → List α
  | _, _, [] => []
  | 0, repl, _ :: rest => repl ++ rest
  | n + 1, repl, x :: rest => x :: replaceAt n repl rest

def freshVars (base arity : Nat) : List Var :=
  (List.range arity).map (base + ·)

abbrev CtorEnv := List (Var × CtorInfo × List Arg)

def lookupCtor (z : Var) : CtorEnv → Option (CtorInfo × List Arg)
  | [] => none
  | (w, ci, es) :: rest => if w == z then some (ci, es) else lookupCtor z rest

def cenvKill (cenv : CtorEnv) (x : Var) : CtorEnv :=
  cenv.filter fun (w, _, es) => w != x && !argsUseVar x es

def cenvKillAll (cenv : CtorEnv) (ps : List Var) : CtorEnv :=
  cenv.filter fun (w, _, es) => !ps.contains w && !ps.any (fun p => argsUseVar p es)

def cenvBind (known : Lam.Known) (cenv : CtorEnv) (x : Var) (ci : CtorInfo) (es : List Arg) : CtorEnv :=
  let cenv1 := cenvKill cenv x
  if !argsUseVar x es && es.length == ci.arity && ci.arity ≥ 1 && ci.arity ≤ 4 &&
      ci.key != .arr && isNonNatCtor known ci then
    (x, ci, es) :: cenv1
  else cenv1

mutual
/-- Whether every free occurrence of `p` in `c` is a `.case p` (matching `ci.key`) or
`.proj p ci.key m` (`m < ci.arity`), and `p` is never rebound in `c`. -/
def onlyDestructured (p : Var) (ci : CtorInfo) (c : Code) : Bool :=
  match c with
  | .bind x (.proj y ck m) k =>
    x != p && (if y == p then ck == ci.key && m < ci.arity else true) && onlyDestructured p ci k
  | .bind x r k =>
    x != p && !rhsUsesVar p r && onlyDestructured p ci k
  | .jp _ ps _ b k =>
    !ps.contains p && onlyDestructured p ci b && onlyDestructured p ci k
  | .jmp _ as | .tcall _ as => !argsUseVar p as
  | .case y alts d =>
    if y == p then onlyDestructuredFindAlt p ci alts d
    else onlyDestructuredAlts p ci alts && onlyDestructuredOpt p ci d
  | .ret a => !argUsesVar p a
  | .trap => true
termination_by sizeOf c

def onlyDestructuredFindAlt (p : Var) (ci : CtorInfo) (alts : List Alt) (d : Option Code) : Bool :=
  match alts, d with
  | [], none => false
  | [], some dc => onlyDestructured p ci dc
  | .mk ak ab :: rest, d =>
    if ak = ci.key then onlyDestructured p ci ab
    else onlyDestructuredFindAlt p ci rest d
termination_by sizeOf alts + sizeOf d

def onlyDestructuredAlts (p : Var) (ci : CtorInfo) (alts : List Alt) : Bool :=
  match alts with
  | [] => true
  | .mk _ b :: rest => onlyDestructured p ci b && onlyDestructuredAlts p ci rest
termination_by sizeOf alts

def onlyDestructuredOpt (p : Var) (ci : CtorInfo) (d : Option Code) : Bool :=
  match d with
  | none => true
  | some c => onlyDestructured p ci c
termination_by sizeOf d
end

mutual
/-- Unpack destructured parameter `p` (constructed as `ci` with fresh field vars
`base .. base + ci.arity - 1`) in a join body. -/
def unpackBody (p : Var) (ci : CtorInfo) (base : Nat) (al : Src.NatMap Var) (c : Code) : Code :=
  match c with
  | .bind x (.proj y ck m) k =>
    if y == p then
      unpackBody p ci base (al.insert x (base + m)) k
    else
      .bind x (.proj (al.getD y y) ck m) (unpackBody p ci base (al.erase x) k)
  | .bind x r k =>
    .bind x (substVarRhs al r) (unpackBody p ci base (al.erase x) k)
  | .jp j ps rec b k =>
    .jp j ps rec (unpackBody p ci base (eraseAllVar al ps) b) (unpackBody p ci base al k)
  | .jmp j as => .jmp j (substVarArgs al as)
  | .case y alts d =>
    if y == p then unpackBodyFindAlt p ci base al alts d
    else .case (al.getD y y) (unpackBodyAlts p ci base al alts) (unpackBodyOpt p ci base al d)
  | .ret a => .ret (substVarArg al a)
  | .tcall g as => .tcall g (substVarArgs al as)
  | .trap => .trap
termination_by sizeOf c

def unpackBodyFindAlt (p : Var) (ci : CtorInfo) (base : Nat) (al : Src.NatMap Var)
    (alts : List Alt) (d : Option Code) : Code :=
  match alts, d with
  | [], none => .trap
  | [], some dc => unpackBody p ci base al dc
  | .mk ak ab :: rest, d =>
    if ak = ci.key then unpackBody p ci base al ab
    else unpackBodyFindAlt p ci base al rest d
termination_by sizeOf alts + sizeOf d

def unpackBodyAlts (p : Var) (ci : CtorInfo) (base : Nat) (al : Src.NatMap Var) (alts : List Alt) : List Alt :=
  match alts with
  | [] => []
  | .mk ak ab :: rest => .mk ak (unpackBody p ci base al ab) :: unpackBodyAlts p ci base al rest
termination_by sizeOf alts

def unpackBodyOpt (p : Var) (ci : CtorInfo) (base : Nat) (al : Src.NatMap Var) (d : Option Code) : Option Code :=
  match d with
  | none => none
  | some c => some (unpackBody p ci base al c)
termination_by sizeOf d
end

mutual
/-- Untrusted oracle finding a candidate constructor `ci` passed at argument index `idx` of `j`. -/
def inferJpCtor (known : Lam.Known) (j : JoinId) (nParams idx : Nat) (cenv : CtorEnv) :
    Code → Option CtorInfo
  | .bind x (.ctor ci es) k => inferJpCtor known j nParams idx (cenvBind known cenv x ci es) k
  | .bind x _ k => inferJpCtor known j nParams idx (cenvKill cenv x) k
  | .jp j' ps _ b k =>
    if j' == j then none
    else
      match inferJpCtor known j nParams idx (cenvKillAll cenv ps) b with
      | some ci => some ci
      | none => inferJpCtor known j nParams idx cenv k
  | .jmp j' as =>
    if j' == j && as.length == nParams then
      match as[idx]? with
      | some (.var z) => (lookupCtor z cenv).map (·.1)
      | _ => none
    else none
  | .case _ alts d =>
    match inferJpCtorAlts known j nParams idx cenv alts with
    | some ci => some ci
    | none => inferJpCtorOpt known j nParams idx cenv d
  | .ret _ | .tcall .. | .trap => none

def inferJpCtorAlts (known : Lam.Known) (j : JoinId) (nParams idx : Nat) (cenv : CtorEnv) :
    List Alt → Option CtorInfo
  | [] => none
  | .mk _ b :: rest =>
    match inferJpCtor known j nParams idx cenv b with
    | some ci => some ci
    | none => inferJpCtorAlts known j nParams idx cenv rest

def inferJpCtorOpt (known : Lam.Known) (j : JoinId) (nParams idx : Nat) (cenv : CtorEnv) :
    Option Code → Option CtorInfo
  | none => none
  | some c => inferJpCtor known j nParams idx cenv c
end

mutual
/-- Sound checker verifying `j` is never shadowed in `c` and every `.jmp j as` passes a live
constructor binding of `ci` at index `idx` with exact arity `nParams`. -/
def checkJmps (known : Lam.Known) (j : JoinId) (nParams idx : Nat) (ci : CtorInfo) (cenv : CtorEnv) :
    Code → Bool
  | .bind x (.ctor ci' es) k => checkJmps known j nParams idx ci (cenvBind known cenv x ci' es) k
  | .bind x _ k => checkJmps known j nParams idx ci (cenvKill cenv x) k
  | .jp j' ps _ b k =>
    j' != j &&
      checkJmps known j nParams idx ci (cenvKillAll cenv ps) b &&
      checkJmps known j nParams idx ci cenv k
  | .jmp j' as =>
    if j' == j then
      as.length == nParams &&
        match as[idx]? with
        | some (.var z) =>
          match lookupCtor z cenv with
          | some (ci', _) => ci' == ci
          | none => false
        | _ => false
    else true
  | .case _ alts d =>
    checkJmpsAlts known j nParams idx ci cenv alts &&
      checkJmpsOpt known j nParams idx ci cenv d
  | .ret _ | .tcall .. | .trap => true

def checkJmpsAlts (known : Lam.Known) (j : JoinId) (nParams idx : Nat) (ci : CtorInfo) (cenv : CtorEnv) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    checkJmps known j nParams idx ci cenv b && checkJmpsAlts known j nParams idx ci cenv rest

def checkJmpsOpt (known : Lam.Known) (j : JoinId) (nParams idx : Nat) (ci : CtorInfo) (cenv : CtorEnv) :
    Option Code → Bool
  | none => true
  | some c => checkJmps known j nParams idx ci cenv c
end

mutual
/-- Rewrite every `.jmp j as` in `c`, replacing argument `idx` with the constructor's live field
arguments from `cenv`. -/
def rewriteJmp (known : Lam.Known) (j : JoinId) (idx : Nat) (ci : CtorInfo) (cenv : CtorEnv) :
    Code → Code
  | .bind x (.ctor ci' es) k =>
    .bind x (.ctor ci' es) (rewriteJmp known j idx ci (cenvBind known cenv x ci' es) k)
  | .bind x r k =>
    .bind x r (rewriteJmp known j idx ci (cenvKill cenv x) k)
  | .jp j' ps rec b k =>
    .jp j' ps rec
      (rewriteJmp known j idx ci (cenvKillAll cenv ps) b)
      (rewriteJmp known j idx ci cenv k)
  | .jmp j' as =>
    if j' == j then
      match as[idx]? with
      | some (.var z) =>
        match lookupCtor z cenv with
        | some (ci', es) => if ci' == ci then .jmp j' (replaceAt idx es as) else .jmp j' as
        | none => .jmp j' as
      | _ => .jmp j' as
    else .jmp j' as
  | .case s alts d =>
    .case s (rewriteJmpAlts known j idx ci cenv alts) (rewriteJmpOpt known j idx ci cenv d)
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def rewriteJmpAlts (known : Lam.Known) (j : JoinId) (idx : Nat) (ci : CtorInfo) (cenv : CtorEnv) :
    List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest =>
    .mk ak (rewriteJmp known j idx ci cenv ab) :: rewriteJmpAlts known j idx ci cenv rest

def rewriteJmpOpt (known : Lam.Known) (j : JoinId) (idx : Nat) (ci : CtorInfo) (cenv : CtorEnv) :
    Option Code → Option Code
  | none => none
  | some c => some (rewriteJmp known j idx ci cenv c)
end

def findUnpackParamAux (known : Lam.Known) (j : JoinId) (nParams : Nat) (b k : Code) :
    Nat → List Var → Option (Nat × Var × CtorInfo)
  | _, [] => none
  | idx, p :: rest =>
    if usesVar p b then
      match inferJpCtor known j nParams idx [] k with
      | some ci =>
        if ci.arity ≥ 1 && ci.arity ≤ 4 && ci.key != .arr && isNonNatCtor known ci &&
            onlyDestructured p ci b && checkJmps known j nParams idx ci [] k then
          some (idx, p, ci)
        else findUnpackParamAux known j nParams b k (idx + 1) rest
      | none => findUnpackParamAux known j nParams b k (idx + 1) rest
    else findUnpackParamAux known j nParams b k (idx + 1) rest

def findUnpackParam (known : Lam.Known) (j : JoinId) (ps : List Var) (b k : Code) :
    Option (Nat × Var × CtorInfo) :=
  if allDistinct ps then findUnpackParamAux known j ps.length b k 0 ps else none

mutual
/-- Bottom-up one-round join-point constructor parameter unpacking. -/
def unpackJpCode (known : Lam.Known) (nextV : Nat) : Code → Code × Nat
  | .bind x r k =>
    let (k', v1) := unpackJpCode known nextV k
    (.bind x r k', v1)
  | .jp j ps rec b k =>
    let (b1, v1) := unpackJpCode known nextV b
    let (k1, v2) := unpackJpCode known v1 k
    if !rec then
      match findUnpackParam known j ps b1 k1 with
      | some (idx, p, ci) =>
        let ps' := replaceAt idx (freshVars v2 ci.arity) ps
        let b2 := unpackBody p ci v2 .leaf b1
        let k2 := rewriteJmp known j idx ci [] k1
        (.jp j ps' false b2 k2, v2 + ci.arity)
      | none => (.jp j ps false b1 k1, v2)
    else (.jp j ps true b1 k1, v2)
  | .case s alts d =>
    let (alts', v1) := unpackJpAlts known nextV alts
    let (d', v2) := unpackJpOpt known v1 d
    (.case s alts' d', v2)
  | .jmp j as => (.jmp j as, nextV)
  | .ret a => (.ret a, nextV)
  | .tcall g as => (.tcall g as, nextV)
  | .trap => (.trap, nextV)

def unpackJpAlts (known : Lam.Known) (nextV : Nat) : List Alt → List Alt × Nat
  | [] => ([], nextV)
  | .mk ak ab :: rest =>
    let (ab', v1) := unpackJpCode known nextV ab
    let (rest', v2) := unpackJpAlts known v1 rest
    (.mk ak ab' :: rest', v2)

def unpackJpOpt (known : Lam.Known) (nextV : Nat) : Option Code → Option Code × Nat
  | none => (none, nextV)
  | some c =>
    let (c', v1) := unpackJpCode known nextV c
    (some c', v1)
end

def unpackJpFun (known : Lam.Known) (fd : Fun) : Fun :=
  let v0 := max fd.vars (jpVarBoundFun fd)
  let (body', v1) := unpackJpCode known v0 fd.body
  { fd with body := body', vars := v1 }

def unpackJpStep (P : Program) : Program :=
  { P with funs := P.funs.map (unpackJpFun P.known) }

mutual
/-- Drop dead `.ctor` bindings exposed by join-point unpacking in a single bottom-up pass. -/
def dropDeadCtorFV : Code → Code × Src.NatSet
  | .bind x (.ctor ci as) k =>
    let (k', fv) := dropDeadCtorFV k
    if !fv.contains x then (k', fv)
    else (.bind x (.ctor ci as) k', addArgsSet (fv.erase x) as)
  | .bind x r k =>
    let (k', fv) := dropDeadCtorFV k
    (.bind x r k', addRhsSet (fv.erase x) r)
  | .jp j ps rec b k =>
    let (b', bfv) := dropDeadCtorFV b
    let (k', kfv) := dropDeadCtorFV k
    (.jp j ps rec b' k', unionSet (eraseAllSet bfv ps) kfv)
  | .jmp j as => (.jmp j as, addArgsSet .leaf as)
  | .case s alts d =>
    let (alts', afv) := dropDeadCtorAltsFV alts
    let (d', dfv) := dropDeadCtorOptFV d
    (.case s alts' d', (unionSet afv dfv).insert s)
  | .ret a => (.ret a, addArgSet .leaf a)
  | .tcall g as => (.tcall g as, addArgsSet .leaf as)
  | .trap => (.trap, .leaf)

def dropDeadCtorAltsFV : List Alt → List Alt × Src.NatSet
  | [] => ([], .leaf)
  | .mk ak ab :: rest =>
    let (ab', bfv) := dropDeadCtorFV ab
    let (rest', rfv) := dropDeadCtorAltsFV rest
    (.mk ak ab' :: rest', unionSet bfv rfv)

def dropDeadCtorOptFV : Option Code → Option Code × Src.NatSet
  | none => (none, .leaf)
  | some c =>
    let (c', cfv) := dropDeadCtorFV c
    (some c', cfv)
end

def dropDeadCtorFun (fd : Fun) : Fun :=
  { fd with body := (dropDeadCtorFV fd.body).1 }

def dropDeadCtorProg (P : Program) : Program :=
  { P with funs := P.funs.map dropDeadCtorFun }

/-- Run 3 rounds of join-point constructor parameter unpacking followed by dead constructor cleanup. -/
def unpackJpProg (P : Program) : Program :=
  dropDeadCtorProg (unpackJpStep (unpackJpStep (unpackJpStep P)))

/-- Run `SpecInline` (known-ctor dispatch reduction, join-point constructor parameter unpacking,
dead pure binding cleanup, and constructor reconstruction elision) over all functions of `P`. -/
def run (P : Program) : Program :=
  elideCtorProg (unpackJpProg (simpProg P))

end IxCC.Own.Plain.SpecInline
