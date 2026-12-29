import IxCC.Fir.Syntax
import IxCC.Own.Plain.Par

/-! # FIR-Level Join-Point Constructor Parameter Unpacking & Dead-Ctor Cleanup (`Fir → Fir`)

A general, total, formally proved `Fir → Fir` optimization pass that:
1. Unpacks non-recursive join-point constructor parameters (`unpackJpProg`) when every jump
   supplies a live constructor binding of the same non-`Nat` constructor and the parameter is
   only destructured in the join body.
2. Drops dead `.ctor` bindings exposed by join-point unpacking (`dropDeadCtorProg`).
3. Exports shared FIR variable/alias/canonicality helpers used by `Own.Plain.ProjHoist`.

Every function is total (zero `partial`, zero `sorry`) and formally proved sound in
`IxCC.Own.Plain.Proof.SpecInline`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.SpecInline

open IxCC.Fir

/-- Whether all variable IDs in `xs` are pairwise distinct. -/
def allDistinct : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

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

/-- Check whether `ci` is guaranteed not to be intercepted by `Val.asCtor` as a `Nat` ctor. -/
def isNonNatCtor (known : Lam.Known) (ci : CtorInfo) : Bool :=
  known.natZero != some ci.key && known.natSucc != some ci.key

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

def penvKill (penv : ProjEnv) (x : Var) : ProjEnv :=
  penv.filter fun (w, y, _, _) => w != x && y != x

def penvKillAll (penv : ProjEnv) (ps : List Var) : ProjEnv :=
  penv.filter fun (w, y, _, _) => !ps.contains w && !ps.contains y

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
  if !argsUseVar x es && es.length == ci.arity && ci.arity ≥ 1 && ci.arity ≤ 16 &&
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
        if ci.arity ≥ 1 && ci.arity ≤ 16 && ci.key != .arr && isNonNatCtor known ci &&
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


/-- Run `SpecInline` (join-point constructor parameter unpacking and dead constructor cleanup)
over all functions of `P`. -/
def run (P : Program) : Program :=
  unpackJpProg P

/-- Deterministic `workers`-way parallel `unpackJpStep`. -/
def unpackJpStepPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (unpackJpFun P.known) P.funs }

theorem unpackJpStep_par_eq (workers : Nat) (P : Program) :
    unpackJpStepPar workers P = unpackJpStep P := by
  unfold unpackJpStepPar unpackJpStep
  rw [Par.parMapNatMap_eq]

/-- Deterministic `workers`-way parallel `dropDeadCtorProg`. -/
def dropDeadCtorProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) dropDeadCtorFun P.funs }

theorem dropDeadCtorProg_par_eq (workers : Nat) (P : Program) :
    dropDeadCtorProgPar workers P = dropDeadCtorProg P := by
  unfold dropDeadCtorProgPar dropDeadCtorProg
  rw [Par.parMapNatMap_eq]

/-- Single-function fused pipeline for `SpecInline.run` (all 4 stages in one pass). -/
def runFun (known : Lam.Known) (fd : Fun) : Fun :=
  dropDeadCtorFun (unpackJpFun known (unpackJpFun known (unpackJpFun known fd)))

theorem run_eq_map (P : Program) :
    run P = { P with funs := P.funs.map (runFun P.known) } := by
  unfold run unpackJpProg dropDeadCtorProg unpackJpStep runFun
  simp only [Par.natMap_map_map]

/-- Deterministic `workers`-way fused parallel `SpecInline.run` (1 task barrier instead of 4). -/
def runPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (runFun P.known) P.funs }

theorem run_par_eq (workers : Nat) (P : Program) : runPar workers P = run P := by
  rw [run_eq_map]
  unfold runPar
  rw [Par.parMapNatMap_eq]

end IxCC.Own.Plain.SpecInline
