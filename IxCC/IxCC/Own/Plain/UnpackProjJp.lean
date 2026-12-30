import IxCC.Own.Plain.SpecInline

/-! # Certified Strict-Projection Join-Point Unpacking (`IxCC.Own.Plain.UnpackProjJp`)

A pure, total, exact-clock (`Sim Eq id`) `Fir.Program → Fir.Program` pass that unpacks a
non-recursive single-parameter join point `.jp j [p] false body k` into `ci.arity` unboxed
field parameters `[u_0, ..., u_{a-1}]` whenever:

1. At least one `.jmp j [.var z]` in `k` passes a locally constructed non-`Nat`, non-array
   constructor `z := ctor ci es` (`1 ≤ ci.arity ≤ 16`).
2. `body` never binds `p` and uses `p` exclusively as the target of `.proj p ci.key i`
   (`i < ci.arity`).
3. `body` strictly reaches `.proj p ci.key i` with `i ≥ ci.arity - 1` along a straight-line
   prefix of pure non-failing bindings (`.arg`/`.ctor`/`.proj`/non-array `.prim`) and uncharged
   local non-recursive join jumps — guaranteeing that any runtime value that is not a
   `ci.key`-constructor with at least `ci.arity` fields immediately evaluates to `.stuck` in `body`.
4. `j` is never shadowed in `k` and every `.jmp j as` in `k` passes a single variable `[.var y]`.

Each jump `.jmp j [.var y]` in `k` is rewritten:
* if `y` is bound in `cenv` to `ctor ci es`: directly to `.jmp j es` (zero allocation!);
* otherwise (e.g., an unchanged parameter returned on an identity branch like `sigmaBlock 0 blk`):
  to `u_0 := y.ci.key.0; ...; u_{a-1} := y.ci.key.(a-1); jmp j [u_0..u_{a-1}]`.

Combined with `CtorFold.foldProg` and `CtorFold.dropDeadProg`, this eliminates all temporary
struct allocations from partially-passthrough helpers like `B2M16.sigmaBlock` while preserving
exact-clock semantics (`Sim Eq id`, proved in `IxCC.Own.Plain.Proof.UnpackProjJp`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UnpackProjJp

open IxCC.Fir
open IxCC.Own.Plain.SpecInline (varNotBound argUsesVar argsUseVar rhsUsesVar isNonNatCtor
  CtorEnv lookupCtor cenvKill cenvKillAll)

/-! ## Strict variable upper bounds -/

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

/-! ## Precondition checks -/

/-- Whether `r` is a non-call RHS whose evaluation can only return `.ok _` or `.stuck` (never
`.trap`, `.resource`, or `.timeout`): `.arg`, `.ctor`, `.proj`, or any non-array `.prim`. -/
def isPureNoFailRhs : Rhs → Bool
  | .arg _ | .ctor _ _ | .proj _ _ _ => true
  | .prim op _ => !op.isArr
  | .call _ _ => false

/-- Pop the join-point stack down to `j`, mirroring `Fir.lookupJ` (including shadowing). -/
def lookupPop (j : JoinId) :
    List (JoinId × Option (List Var × Code)) →
    Option (List Var × Code × List (JoinId × Option (List Var × Code)))
  | [] => none
  | (j', ent) :: rest =>
    if j' == j then
      match ent with
      | some (ps, b) => some (ps, b, rest)
      | none => none
    else lookupPop j rest

/-- Check that `c` reaches `.proj p ck i` (`needIdx ≤ i`) along a zero-clock straight-line prefix
of pure non-failing bindings and local uncharged non-recursive join jumps without shadowing `p`. -/
def strictlyProjects (p : Var) (ck : Key.CtorKey) (needIdx : Nat) :
    Nat → List (JoinId × Option (List Var × Code)) → Code → Bool
  | 0, _, _ => false
  | fuel + 1, jps, .bind x (.proj y ck' i) k =>
    if y == p && ck' == ck && needIdx ≤ i then true
    else x != p && strictlyProjects p ck needIdx fuel jps k
  | fuel + 1, jps, .bind x r k =>
    isPureNoFailRhs r && x != p && strictlyProjects p ck needIdx fuel jps k
  | fuel + 1, jps, .jp j ps false b k =>
    let ent := if !ps.contains p then some (ps, b) else none
    strictlyProjects p ck needIdx fuel ((j, ent) :: jps) k
  | fuel + 1, jps, .jmp j as =>
    match lookupPop j jps with
    | some (ps, b, rest) =>
      as.length == ps.length && strictlyProjects p ck needIdx fuel rest b
    | none => false
  | _, _, _ => false

mutual
/-- Check that `p` is never bound in `c` and only ever appears as `y` in `.proj y ci.key i`
with `i < ci.arity`. -/
def onlyProjUse (p : Var) (ci : CtorInfo) : Code → Bool
  | .bind x (.proj y ck i) k =>
    x != p && (y != p || (ck == ci.key && i < ci.arity)) && onlyProjUse p ci k
  | .bind x r k => x != p && !rhsUsesVar p r && onlyProjUse p ci k
  | .jp _ ps _ b k => !ps.contains p && onlyProjUse p ci b && onlyProjUse p ci k
  | .jmp _ as | .tcall _ as => !argsUseVar p as
  | .case y alts d => y != p && onlyProjUseAlts p ci alts && onlyProjUseOpt p ci d
  | .ret a => !argUsesVar p a
  | .trap => true

def onlyProjUseAlts (p : Var) (ci : CtorInfo) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => onlyProjUse p ci b && onlyProjUseAlts p ci rest

def onlyProjUseOpt (p : Var) (ci : CtorInfo) : Option Code → Bool
  | none => true
  | some c => onlyProjUse p ci c
end

/-- Record a locally constructed non-`Nat`, non-array constructor `x := ctor ci es` (`1 ≤ arity ≤ 16`). -/
def cenvBindProj (known : Lam.Known) (cenv : CtorEnv) (x : Var) (ci : CtorInfo) (es : List Arg) :
    CtorEnv :=
  let cenv1 := cenvKill cenv x
  if !argsUseVar x es && es.length == ci.arity && 1 ≤ ci.arity && ci.arity ≤ 16 &&
      ci.key != .arr && isNonNatCtor known ci then
    (x, ci, es) :: cenv1
  else cenv1

mutual
/-- Find a candidate constructor `ci` passed at some `.jmp j [.var z]` in `c`. -/
def inferProjCtor (known : Lam.Known) (j : JoinId) (cenv : CtorEnv) : Code → Option CtorInfo
  | .bind x (.ctor ci es) k => inferProjCtor known j (cenvBindProj known cenv x ci es) k
  | .bind x _ k => inferProjCtor known j (cenvKill cenv x) k
  | .jp j' ps _ b k =>
    if j' == j then none
    else
      match inferProjCtor known j (cenvKillAll cenv ps) b with
      | some ci => some ci
      | none => inferProjCtor known j cenv k
  | .jmp j' as =>
    if j' == j then
      match as with
      | [.var z] => (lookupCtor z cenv).map (·.1)
      | _ => none
    else none
  | .case _ alts d =>
    match inferProjCtorAlts known j cenv alts with
    | some ci => some ci
    | none => inferProjCtorOpt known j cenv d
  | .ret _ | .tcall .. | .trap => none

def inferProjCtorAlts (known : Lam.Known) (j : JoinId) (cenv : CtorEnv) :
    List Alt → Option CtorInfo
  | [] => none
  | .mk _ b :: rest =>
    match inferProjCtor known j cenv b with
    | some ci => some ci
    | none => inferProjCtorAlts known j cenv rest

def inferProjCtorOpt (known : Lam.Known) (j : JoinId) (cenv : CtorEnv) :
    Option Code → Option CtorInfo
  | none => none
  | some c => inferProjCtor known j cenv c
end

mutual
/-- Verify `j` is never shadowed in `c` and every `.jmp j as` passes a single variable `[.var y]`. -/
def checkProjJmps (j : JoinId) : Code → Bool
  | .bind _ _ k => checkProjJmps j k
  | .jp j' _ _ b k => j' != j && checkProjJmps j b && checkProjJmps j k
  | .jmp j' as =>
    if j' == j then
      match as with
      | [.var _] => true
      | _ => false
    else true
  | .case _ alts d => checkProjJmpsAlts j alts && checkProjJmpsOpt j d
  | .ret _ | .tcall .. | .trap => true

def checkProjJmpsAlts (j : JoinId) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => checkProjJmps j b && checkProjJmpsAlts j rest

def checkProjJmpsOpt (j : JoinId) : Option Code → Bool
  | none => true
  | some c => checkProjJmps j c
end

/-! ## Rewriting the body and jump sites -/

def fieldVars (base arity : Nat) : List Var :=
  (List.range arity).map (base + ·)

mutual
/-- Replace every `.proj p ck i` (`i < arity`) in `c` with `.arg (.var (base + i))`. -/
def substProjBody (p : Var) (ck : Key.CtorKey) (arity base : Nat) : Code → Code
  | .bind x (.proj y ck' i) k =>
    if y == p && ck' == ck && i < arity then
      .bind x (.arg (.var (base + i))) (substProjBody p ck arity base k)
    else
      .bind x (.proj y ck' i) (substProjBody p ck arity base k)
  | .bind x r k => .bind x r (substProjBody p ck arity base k)
  | .jp j ps rec b k =>
    .jp j ps rec (substProjBody p ck arity base b) (substProjBody p ck arity base k)
  | .case y alts d =>
    .case y (substProjBodyAlts p ck arity base alts) (substProjBodyOpt p ck arity base d)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def substProjBodyAlts (p : Var) (ck : Key.CtorKey) (arity base : Nat) : List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest =>
    .mk ak (substProjBody p ck arity base ab) :: substProjBodyAlts p ck arity base rest

def substProjBodyOpt (p : Var) (ck : Key.CtorKey) (arity base : Nat) : Option Code → Option Code
  | none => none
  | some c => some (substProjBody p ck arity base c)
end

/-- Emit `v_idx := y.ck.idx; ...; jmp j [v_0, ..., v_{arity-1}]`. -/
def emitProjJmp (y : Var) (ck : Key.CtorKey) (base : Nat) (j : JoinId) :
    Nat → Nat → List Arg → Code
  | 0, _, acc => .jmp j acc.reverse
  | rem + 1, idx, acc =>
    .bind (base + idx) (.proj y ck idx)
      (emitProjJmp y ck base j rem (idx + 1) (.var (base + idx) :: acc))

mutual
/-- Rewrite every `.jmp j [.var y]` in `c`: pass `es` directly if `y` is a known `ci` ctor in
`cenv`, else project `y.ci.key.0 .. y.ci.key.(ci.arity - 1)` into `base .. base + ci.arity - 1`. -/
def rewriteProjJmp (known : Lam.Known) (j : JoinId) (ci : CtorInfo) (base : Nat)
    (cenv : CtorEnv) : Code → Code
  | .bind x (.ctor ci' es) k =>
    .bind x (.ctor ci' es) (rewriteProjJmp known j ci base (cenvBindProj known cenv x ci' es) k)
  | .bind x r k =>
    .bind x r (rewriteProjJmp known j ci base (cenvKill cenv x) k)
  | .jp j' ps rec b k =>
    .jp j' ps rec
      (rewriteProjJmp known j ci base (cenvKillAll cenv ps) b)
      (rewriteProjJmp known j ci base cenv k)
  | .jmp j' as =>
    if j' == j then
      match as with
      | [.var y] =>
        match lookupCtor y cenv with
        | some (ci', es) =>
          if ci' == ci then .jmp j es
          else emitProjJmp y ci.key base j ci.arity 0 []
        | none => emitProjJmp y ci.key base j ci.arity 0 []
      | _ => .jmp j' as
    else .jmp j' as
  | .case y alts d =>
    .case y (rewriteProjJmpAlts known j ci base cenv alts)
      (rewriteProjJmpOpt known j ci base cenv d)
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def rewriteProjJmpAlts (known : Lam.Known) (j : JoinId) (ci : CtorInfo) (base : Nat)
    (cenv : CtorEnv) : List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest =>
    .mk ak (rewriteProjJmp known j ci base cenv ab) ::
      rewriteProjJmpAlts known j ci base cenv rest

def rewriteProjJmpOpt (known : Lam.Known) (j : JoinId) (ci : CtorInfo) (base : Nat)
    (cenv : CtorEnv) : Option Code → Option Code
  | none => none
  | some c => some (rewriteProjJmp known j ci base cenv c)
end

/-- Try to unpack a single non-recursive single-parameter join `.jp j [p] false b k`. -/
def tryUnpackOne (known : Lam.Known) (j : JoinId) (p : Var) (b k : Code) (nextV : Nat) :
    Code × Nat :=
  match inferProjCtor known j [] k with
  | some ci =>
    if 1 ≤ ci.arity && ci.arity ≤ 16 && ci.key != .arr && isNonNatCtor known ci &&
        onlyProjUse p ci b &&
        strictlyProjects p ci.key (ci.arity - 1) (b.size + 1) [] b &&
        checkProjJmps j k then
      let base := max nextV (max (p + 1) (max (varBoundCode b) (varBoundCode k)))
      let b' := substProjBody p ci.key ci.arity base b
      let k' := rewriteProjJmp known j ci base [] k
      (.jp j (fieldVars base ci.arity) false b' k', base + ci.arity)
    else (.jp j [p] false b k, nextV)
  | none => (.jp j [p] false b k, nextV)

mutual
/-- Bottom-up strict-projection join-point unpacking across `Code`. -/
def unpackCode (known : Lam.Known) (nextV : Nat) : Code → Code × Nat
  | .bind x r k =>
    let (k', v1) := unpackCode known nextV k
    (.bind x r k', v1)
  | .jp j ps rec b k =>
    let (b1, v1) := unpackCode known nextV b
    let (k1, v2) := unpackCode known v1 k
    match rec, ps with
    | false, [p] => tryUnpackOne known j p b1 k1 v2
    | _, _ => (.jp j ps rec b1 k1, v2)
  | .case y alts d =>
    let (alts', v1) := unpackAlts known nextV alts
    let (d', v2) := unpackOpt known v1 d
    (.case y alts' d', v2)
  | c => (c, nextV)

def unpackAlts (known : Lam.Known) (nextV : Nat) : List Alt → List Alt × Nat
  | [] => ([], nextV)
  | .mk ak ab :: rest =>
    let (ab', v1) := unpackCode known nextV ab
    let (rest', v2) := unpackAlts known v1 rest
    (.mk ak ab' :: rest', v2)

def unpackOpt (known : Lam.Known) (nextV : Nat) : Option Code → Option Code × Nat
  | none => (none, nextV)
  | some c =>
    let (c', v1) := unpackCode known nextV c
    (some c', v1)
end

def unpackFun (known : Lam.Known) (fd : Fun) : Fun :=
  let v0 := max fd.vars (varBoundFun fd)
  let (body', v1) := unpackCode known v0 fd.body
  { fd with body := body', vars := v1 }

/-- Step 1 of `UnpackProjJp.run`: strict-projection join-point unpacking. -/
def unpackProg (P : Program) : Program :=
  { P with funs := P.funs.map (unpackFun P.known) }

/-! ## Strict multi-arm projection hoisting (`hoistStrictProj`) -/

/-- Check that `c` reaches `.proj y ck i` (`needIdx ≤ i`) along every execution path through pure
non-failing bindings, local non-recursive joins, and `.case` switches without rebinding `y`. -/
def strictlyProjectsAll (y : Var) (ck : Key.CtorKey) (needIdx : Nat) :
    Nat → List (JoinId × Option (List Var × Code)) → Code → Bool
  | 0, _, _ => false
  | fuel + 1, jps, .bind x (.proj z ck' i) k =>
    if z == y && ck' == ck && needIdx ≤ i then true
    else x != y && strictlyProjectsAll y ck needIdx fuel jps k
  | fuel + 1, jps, .bind x r k =>
    isPureNoFailRhs r && x != y && strictlyProjectsAll y ck needIdx fuel jps k
  | fuel + 1, jps, .jp j ps false b k =>
    let ent := if !ps.contains y then some (ps, b) else none
    strictlyProjectsAll y ck needIdx fuel ((j, ent) :: jps) k
  | fuel + 1, jps, .jmp j as =>
    match lookupPop j jps with
    | some (ps, b, rest) =>
      as.length == ps.length && strictlyProjectsAll y ck needIdx fuel rest b
    | none => false
  | fuel + 1, jps, .case _ alts d =>
    alts.all (fun a => strictlyProjectsAll y ck needIdx fuel jps a.body) &&
    match d with
    | none => true
    | some dc => strictlyProjectsAll y ck needIdx fuel jps dc
  | _, _, _ => false

mutual
/-- Collect distinct `(y, ck)` projection pairs occurring in `c` (ignoring locally bound `y`). -/
def collectProjPairs (bound : Src.NatSet) (acc : List (Var × Key.CtorKey)) :
    Code → List (Var × Key.CtorKey)
  | .bind x (.proj y ck _) k =>
    let acc' :=
      if !bound.contains y && !acc.any (fun p => p.1 == y && p.2 == ck) then (y, ck) :: acc
      else acc
    collectProjPairs (bound.insert x) acc' k
  | .bind x _ k => collectProjPairs (bound.insert x) acc k
  | .jp _ ps _ b k =>
    let bndB := ps.foldl Src.NatSet.insert bound
    collectProjPairs bound (collectProjPairs bndB acc b) k
  | .case _ alts d =>
    collectProjPairsOpt bound (collectProjPairsAlts bound acc alts) d
  | .jmp .. | .ret _ | .tcall .. | .trap => acc

def collectProjPairsAlts (bound : Src.NatSet) (acc : List (Var × Key.CtorKey)) :
    List Alt → List (Var × Key.CtorKey)
  | [] => acc
  | .mk _ ab :: rest => collectProjPairsAlts bound (collectProjPairs bound acc ab) rest

def collectProjPairsOpt (bound : Src.NatSet) (acc : List (Var × Key.CtorKey)) :
    Option Code → List (Var × Key.CtorKey)
  | none => acc
  | some c => collectProjPairs bound acc c
end

mutual
/-- Whether `c` contains a `.proj y ck _` outside any rebinding of `y`. -/
def codeUsesProj (y : Var) (ck : Key.CtorKey) : Code → Bool
  | .bind x (.proj z ck' _) k =>
    (z == y && ck' == ck) || (x != y && codeUsesProj y ck k)
  | .bind x _ k => x != y && codeUsesProj y ck k
  | .jp _ ps _ b k => (!ps.contains y && codeUsesProj y ck b) || codeUsesProj y ck k
  | .case _ alts d => altsUseProj y ck alts || optUsesProj y ck d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsUseProj (y : Var) (ck : Key.CtorKey) : List Alt → Bool
  | [] => false
  | .mk _ ab :: rest => codeUsesProj y ck ab || altsUseProj y ck rest

def optUsesProj (y : Var) (ck : Key.CtorKey) : Option Code → Bool
  | none => false
  | some c => codeUsesProj y ck c
end

/-- Count how many arms of `.case _ alts d` project `(y, ck)`. -/
def countCaseProjArms (y : Var) (ck : Key.CtorKey) (alts : List Alt) (d : Option Code) : Nat :=
  let nAlts := alts.foldl (fun n a => if codeUsesProj y ck a.body then n + 1 else n) 0
  match d with
  | some dc => if codeUsesProj y ck dc then nAlts + 1 else nAlts
  | none => nAlts

/-- Emit `base + idx := y.ck.idx; ...; cont`. -/
def emitHoistProjs (y : Var) (ck : Key.CtorKey) (base : Nat) : Nat → Nat → Code → Code
  | 0, _, cont => cont
  | rem + 1, idx, cont =>
    .bind (base + idx) (.proj y ck idx) (emitHoistProjs y ck base rem (idx + 1) cont)

/-- Try to hoist all `ci.arity` projections of a strictly-projected struct `y` above `.case s alts d`
when at least 2 arms project `(y, ci.key)`. -/
def tryHoistCase (ctors : List Lam.CtorInfo) (known : Lam.Known) (s : Var) (alts : List Alt)
    (d : Option Code) (nextV : Nat) : Option (Code × Nat) :=
  let c := Code.case s alts d
  let cands := match alts with
    | a :: _ => collectProjPairs .leaf [] a.body
    | [] => []
  cands.findSome? fun (y, ck) =>
    match CtorInfo.ofKey ctors ck with
    | some ci =>
      if 2 ≤ ci.arity && ci.arity ≤ 16 && ci.key != .arr && isNonNatCtor known ci &&
          countCaseProjArms y ci.key alts d ≥ 2 &&
          varNotBound y c &&
          strictlyProjectsAll y ci.key (ci.arity - 1) (c.size + 1) [] c then
        let base := max nextV (max (y + 1) (varBoundCode c))
        let c' := substProjBody y ci.key ci.arity base c
        some (emitHoistProjs y ci.key base ci.arity 0 c', base + ci.arity)
      else none
    | none => none

mutual
/-- Top-down strict multi-arm projection hoisting across `Code`. -/
def hoistCode (ctors : List Lam.CtorInfo) (known : Lam.Known) (nextV : Nat) :
    Code → Code × Nat
  | .bind x r k =>
    let (k', v1) := hoistCode ctors known nextV k
    (.bind x r k', v1)
  | .jp j ps rec b k =>
    let (b', v1) := hoistCode ctors known nextV b
    let (k', v2) := hoistCode ctors known v1 k
    (.jp j ps rec b' k', v2)
  | .case s alts d =>
    let (alts', v1) := hoistAlts ctors known nextV alts
    let (d', v2) := hoistOpt ctors known v1 d
    match tryHoistCase ctors known s alts' d' v2 with
    | some res => res
    | none => (.case s alts' d', v2)
  | c => (c, nextV)

def hoistAlts (ctors : List Lam.CtorInfo) (known : Lam.Known) (nextV : Nat) :
    List Alt → List Alt × Nat
  | [] => ([], nextV)
  | .mk ak ab :: rest =>
    let (ab', v1) := hoistCode ctors known nextV ab
    let (rest', v2) := hoistAlts ctors known v1 rest
    (.mk ak ab' :: rest', v2)

def hoistOpt (ctors : List Lam.CtorInfo) (known : Lam.Known) (nextV : Nat) :
    Option Code → Option Code × Nat
  | none => (none, nextV)
  | some c =>
    let (c', v1) := hoistCode ctors known nextV c
    (some c', v1)
end

def hoistFun (ctors : List Lam.CtorInfo) (known : Lam.Known) (fd : Fun) : Fun :=
  let v0 := max fd.vars (varBoundFun fd)
  let (body', v1) := hoistCode ctors known v0 fd.body
  { fd with body := body', vars := v1 }

/-- Step 2 of `UnpackProjJp.run`: strict multi-arm projection hoisting. -/
def hoistProg (P : Program) : Program :=
  { P with funs := P.funs.map (hoistFun P.ctors P.known) }

/-- Certified strict-projection join-point unpacking + multi-arm projection hoisting pass
(`Fir.Program → Fir.Program`). -/
def run (P : Program) : Program :=
  hoistProg (unpackProg P)

end IxCC.Own.Plain.UnpackProjJp
