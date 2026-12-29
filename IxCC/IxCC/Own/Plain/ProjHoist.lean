import IxCC.Own.Plain.SpecInline
import IxCC.Own.Plain.Par

/-! # Certified Join-Point Known-Ctor Folding & Projection CSE / Pre-Call Hoisting (`IxCC.Own.Plain.ProjHoist`)

A pure, total, exact-clock (`Sim Eq id`) `Fir.Program → Fir.Program` pass composed of two
independently proved stages:

1. **Join-point hoisting & known-constructor folding (`jpFoldProg`):**
   - `hoistJpProg`: hoists inner join declarations `.jp j2 ps2 rec2 b2` out of a non-recursive
     outer `.jp j1 ps1 false` when `b2` does not reference `ps1` or `j1` and the outer
     continuation does not reference `j2`.
   - `foldCaseJpProg`: with top-down known-constructor tracking `cenv`, specializes any
     non-recursive `.jp j [p] false (.case p alts d) k` whose jumps all pass known locally
     constructed values (subject to capture-avoidance and a zero-bloat jump budget), replacing
     each `.jmp j [.var z]` with its destructured matching arm and dropping `j`.
   - `unpackCtorJpProg`: unpacks non-recursive join parameters whose jumps all pass the same
     single constructor from the enclosing top-down `cenv` (handling constructors bound outside
     enclosing join points), followed by `SpecInline.dropDeadCtorProg`.

2. **Dominated projection CSE & pre-call canonical-constructor projection hoisting (`projHoistProg`):**
   - Eliminates redundant `.proj y ck idx` bindings dominated by an earlier identical projection
     (aliasing directly when the earlier variable is never rebound, else copying via `.arg`).
   - Before `.bind x (.call g as) k`, hoists any post-call `.proj y ck idx` of a variable `y`
     already established to hold a canonical non-`Nat`, non-array constructor `ck` (`idx < arity`)
     when `y` is not passed directly in `as`, letting ownership placement drop `y` before the
     call so projected array/heap fields become unique (`rc = 1`) for in-place mutation.

Every function is total (no `Array` loops) and formally proved
sound (`Sim Eq id`) in `IxCC.Own.Plain.Proof.ProjHoist`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ProjHoist

open IxCC.Fir
open IxCC.Own.Plain.SpecInline

/-! ## Stage 1A: Inner join-point hoisting (`hoistJpProg`) -/

mutual
/-- Whether join ID `j` is declared or jumped to anywhere in `c`. -/
def codeMentionsJoin (j : JoinId) : Code → Bool
  | .bind _ _ k => codeMentionsJoin j k
  | .jp j' _ _ b k => (j' == j) || codeMentionsJoin j b || codeMentionsJoin j k
  | .jmp j' _ => j' == j
  | .case _ alts d => altsMentionJoin j alts || optMentionsJoin j d
  | .ret _ | .tcall .. | .trap => false

def altsMentionJoin (j : JoinId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => codeMentionsJoin j b || altsMentionJoin j rest

def optMentionsJoin (j : JoinId) : Option Code → Bool
  | none => false
  | some c => codeMentionsJoin j c
end

/-- Peel hoistable leading `.jp` declarations from the body of a non-recursive `.jp j1 ps1`. -/
def hoistJpOne (j1 : JoinId) (ps1 : List Var) (k : Code) : Code → Code
  | .jp j2 ps2 rec2 b2 b1 =>
    if j2 != j1 && !codeMentionsJoin j2 k && !codeMentionsJoin j1 b2 &&
        !ps1.any (fun p => usesVar p b2) then
      .jp j2 ps2 rec2 b2 (hoistJpOne j1 ps1 k b1)
    else
      .jp j1 ps1 false (.jp j2 ps2 rec2 b2 b1) k
  | b1 => .jp j1 ps1 false b1 k

mutual
/-- Bottom-up inner join-point hoisting across `Code`. -/
def hoistJpCode : Code → Code
  | .bind x r k => .bind x r (hoistJpCode k)
  | .jp j ps rec b k =>
    let b' := hoistJpCode b
    let k' := hoistJpCode k
    if !rec then hoistJpOne j ps k' b'
    else .jp j ps true b' k'
  | .case s alts d => .case s (hoistJpAlts alts) (hoistJpOpt d)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def hoistJpAlts : List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest => .mk ak (hoistJpCode ab) :: hoistJpAlts rest

def hoistJpOpt : Option Code → Option Code
  | none => none
  | some c => some (hoistJpCode c)
end

def hoistJpFun (fd : Fun) : Fun :=
  { fd with body := hoistJpCode fd.body }

def hoistJpProg (P : Program) : Program :=
  { P with funs := P.funs.map hoistJpFun }

/-! ## Stage 1B: Known-constructor `jp` case-inlining (`foldCaseJpProg`) -/

/-- Extended `CtorEnv` binding allowing arity `0 .. 16` (including nullary enums and 16-field structs). -/
def cenvBindAny (known : Lam.Known) (cenv : CtorEnv) (x : Var) (ci : CtorInfo) (es : List Arg) : CtorEnv :=
  let cenv1 := cenvKill cenv x
  if !argsUseVar x es && es.length == ci.arity && ci.arity ≤ 16 &&
      ci.key != .arr && isNonNatCtor known ci then
    (x, ci, es) :: cenv1
  else cenv1

/-- Insert a list of variables into a `Src.NatSet`. -/
def insertAllSet (s : Src.NatSet) : List Var → Src.NatSet
  | [] => s
  | x :: xs => insertAllSet (s.insert x) xs

/-- Whether every variable occurring in `as` is never bound in `c`. -/
def argsNotBound (as : List Arg) (c : Code) : Bool :=
  as.all fun
    | .var v => varNotBound v c
    | _ => true

/-- Whether an `Arg` avoids variables in `s` (except possibly `skip`). -/
def argDisjoint (s : Src.NatSet) (skip : Var) : Arg → Bool
  | .var x => x == skip || !s.contains x
  | _ => true

def argsDisjoint (s : Src.NatSet) (skip : Var) : List Arg → Bool
  | [] => true
  | a :: rest => argDisjoint s skip a && argsDisjoint s skip rest

def rhsDisjoint (s : Src.NatSet) (skip : Var) : Rhs → Bool
  | .arg a => argDisjoint s skip a
  | .ctor _ as | .call _ as | .prim _ as => argsDisjoint s skip as
  | .proj y _ _ => y == skip || !s.contains y

mutual
/-- Whether `c` has no free variable in `sv` (ignoring `skip`) and no free jump to any join in `sj`. -/
def armCaptureSafe (sv sj : Src.NatSet) (skip : Var) : Code → Bool
  | .bind x r k => rhsDisjoint sv skip r && armCaptureSafe (sv.erase x) sj skip k
  | .jp j ps rec b k =>
    armCaptureSafe (eraseAllSet sv ps) (if rec then sj.erase j else sj) skip b &&
      armCaptureSafe sv (sj.erase j) skip k
  | .jmp j as => !sj.contains j && argsDisjoint sv skip as
  | .case y alts d =>
    (y == skip || !sv.contains y) && armCaptureSafeAlts sv sj skip alts && armCaptureSafeOpt sv sj skip d
  | .ret a => argDisjoint sv skip a
  | .tcall _ as => argsDisjoint sv skip as
  | .trap => true

def armCaptureSafeAlts (sv sj : Src.NatSet) (skip : Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => armCaptureSafe sv sj skip b && armCaptureSafeAlts sv sj skip rest

def armCaptureSafeOpt (sv sj : Src.NatSet) (skip : Var) : Option Code → Bool
  | none => true
  | some c => armCaptureSafe sv sj skip c
end

mutual
/-- Code node count for zero-bloat jump-inlining budget. -/
def jpCodeSize : Code → Nat
  | .bind _ _ k => 1 + jpCodeSize k
  | .jp _ _ _ b k => 1 + jpCodeSize b + jpCodeSize k
  | .case _ alts d => 1 + jpAltsSize alts + jpOptSize d
  | .jmp .. | .ret _ | .tcall .. | .trap => 1

def jpAltsSize : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => jpCodeSize b + jpAltsSize rest

def jpOptSize : Option Code → Nat
  | none => 0
  | some c => jpCodeSize c
end

/-- Small arm threshold (arms up to this size may be duplicated across multiple jumps). -/
def maxDupArmSize : Nat := 16

/-- Bump per-constructor-key jump count. -/
def bumpKeyCount (k : Key.CtorKey) : List (Key.CtorKey × Nat) → List (Key.CtorKey × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest => if k' == k then (k', n + 1) :: rest else (k', n) :: bumpKeyCount k rest

mutual
/-- Sound checker for known-constructor `jp` case-inlining: verifies `j` is never shadowed in `c`,
every `.jmp j as` passes a single live known constructor `z := ctor ci es` whose matching arm in
`alts`/`d` is destructured-only on `p`, never binds variables of `es`, and cannot capture any
intervening bound variable (`sv`) or join point (`sj`). Also accumulates per-key jump counts. -/
def checkCaseJmps (known : Lam.Known) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (cenv : CtorEnv) (sv sj : Src.NatSet) (counts : List (Key.CtorKey × Nat)) :
    Code → Option (List (Key.CtorKey × Nat))
  | .bind x (.ctor ci es) k =>
    checkCaseJmps known j p alts d (cenvBindAny known cenv x ci es) (sv.insert x) sj counts k
  | .bind x _ k =>
    checkCaseJmps known j p alts d (cenvKill cenv x) (sv.insert x) sj counts k
  | .jp j' ps _ b k =>
    if j' == j then none
    else
      match checkCaseJmps known j p alts d (cenvKillAll cenv ps) (insertAllSet sv ps) (sj.insert j') counts b with
      | none => none
      | some c1 => checkCaseJmps known j p alts d cenv sv (sj.insert j') c1 k
  | .jmp j' as =>
    if j' == j then
      match as with
      | [.var z] =>
        match lookupCtor z cenv with
        | some (ci, es) =>
          match findAlt ci.key alts d with
          | some arm =>
            if onlyDestructured p ci arm && argsNotBound es arm &&
                armCaptureSafe sv sj p arm && !codeMentionsJoin j arm then
              some (bumpKeyCount ci.key counts)
            else none
          | none => none
        | none => none
      | _ => none
    else some counts
  | .case _ altsC dC =>
    match checkCaseJmpsAlts known j p alts d cenv sv sj counts altsC with
    | none => none
    | some c1 => checkCaseJmpsOpt known j p alts d cenv sv sj c1 dC
  | .ret _ | .tcall .. | .trap => some counts

def checkCaseJmpsAlts (known : Lam.Known) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (cenv : CtorEnv) (sv sj : Src.NatSet) (counts : List (Key.CtorKey × Nat)) :
    List Alt → Option (List (Key.CtorKey × Nat))
  | [] => some counts
  | .mk _ b :: rest =>
    match checkCaseJmps known j p alts d cenv sv sj counts b with
    | none => none
    | some c1 => checkCaseJmpsAlts known j p alts d cenv sv sj c1 rest

def checkCaseJmpsOpt (known : Lam.Known) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (cenv : CtorEnv) (sv sj : Src.NatSet) (counts : List (Key.CtorKey × Nat)) :
    Option Code → Option (List (Key.CtorKey × Nat))
  | none => some counts
  | some c => checkCaseJmps known j p alts d cenv sv sj counts c
end

/-- Ensure no large arm (`> maxDupArmSize`) is duplicated at multiple jump sites. -/
def caseBudgetOk (alts : List Alt) (d : Option Code) (counts : List (Key.CtorKey × Nat)) : Bool :=
  counts.all fun (ck, cnt) =>
    cnt ≤ 1 ||
      match findAlt ck alts d with
      | some arm => jpCodeSize arm ≤ maxDupArmSize
      | none => false

mutual
/-- Replace `.proj p ci.key m` with `.arg es[m]` and `.case p` with the matching arm of `ci.key`. -/
def substProjArm (p : Var) (ci : CtorInfo) (es : List Arg) (c : Code) : Code :=
  match c with
  | .bind x (.proj y ck m) k =>
    if y == p then
      .bind x (.arg (es.getD m .erased)) (substProjArm p ci es k)
    else
      .bind x (.proj y ck m) (substProjArm p ci es k)
  | .bind x r k => .bind x r (substProjArm p ci es k)
  | .jp j ps rec b k => .jp j ps rec (substProjArm p ci es b) (substProjArm p ci es k)
  | .jmp j as => .jmp j as
  | .case y alts d =>
    if y == p then substProjArmFindAlt p ci es alts d
    else .case y (substProjArmAlts p ci es alts) (substProjArmOpt p ci es d)
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap
termination_by sizeOf c

def substProjArmFindAlt (p : Var) (ci : CtorInfo) (es : List Arg)
    (alts : List Alt) (d : Option Code) : Code :=
  match alts, d with
  | [], none => .trap
  | [], some dc => substProjArm p ci es dc
  | .mk ak ab :: rest, d =>
    if ak = ci.key then substProjArm p ci es ab
    else substProjArmFindAlt p ci es rest d
termination_by sizeOf alts + sizeOf d

def substProjArmAlts (p : Var) (ci : CtorInfo) (es : List Arg) (alts : List Alt) : List Alt :=
  match alts with
  | [] => []
  | .mk ak ab :: rest => .mk ak (substProjArm p ci es ab) :: substProjArmAlts p ci es rest
termination_by sizeOf alts

def substProjArmOpt (p : Var) (ci : CtorInfo) (es : List Arg) (d : Option Code) : Option Code :=
  match d with
  | none => none
  | some c => some (substProjArm p ci es c)
termination_by sizeOf d
end

mutual
/-- Rewrite every `.jmp j [.var z]` in `c` to its matching destructured arm from `alts`/`d`. -/
def rewriteCaseJmps (known : Lam.Known) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (cenv : CtorEnv) : Code → Code
  | .bind x (.ctor ci es) k =>
    .bind x (.ctor ci es) (rewriteCaseJmps known j p alts d (cenvBindAny known cenv x ci es) k)
  | .bind x r k =>
    .bind x r (rewriteCaseJmps known j p alts d (cenvKill cenv x) k)
  | .jp j' ps rec b k =>
    .jp j' ps rec
      (rewriteCaseJmps known j p alts d (cenvKillAll cenv ps) b)
      (rewriteCaseJmps known j p alts d cenv k)
  | .jmp j' as =>
    if j' == j then
      match as with
      | [.var z] =>
        match lookupCtor z cenv with
        | some (ci, es) =>
          match findAlt ci.key alts d with
          | some arm => substProjArm p ci es arm
          | none => .jmp j' as
        | none => .jmp j' as
      | _ => .jmp j' as
    else .jmp j' as
  | .case s altsC dC =>
    .case s (rewriteCaseJmpsAlts known j p alts d cenv altsC)
      (rewriteCaseJmpsOpt known j p alts d cenv dC)
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def rewriteCaseJmpsAlts (known : Lam.Known) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (cenv : CtorEnv) : List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest =>
    .mk ak (rewriteCaseJmps known j p alts d cenv ab) ::
      rewriteCaseJmpsAlts known j p alts d cenv rest

def rewriteCaseJmpsOpt (known : Lam.Known) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (cenv : CtorEnv) : Option Code → Option Code
  | none => none
  | some c => some (rewriteCaseJmps known j p alts d cenv c)
end

mutual
/-- One top-down/bottom-up pass of known-constructor `jp` case-inlining. -/
def foldCaseJpCode (known : Lam.Known) (cenv : CtorEnv) : Code → Code
  | .bind x (.ctor ci es) k =>
    .bind x (.ctor ci es) (foldCaseJpCode known (cenvBindAny known cenv x ci es) k)
  | .bind x r k =>
    .bind x r (foldCaseJpCode known (cenvKill cenv x) k)
  | .jp j ps rec b k =>
    let b1 := foldCaseJpCode known (cenvKillAll cenv ps) b
    let k1 := foldCaseJpCode known cenv k
    match rec, ps, b1 with
    | false, [p], .case s alts d =>
      if s == p then
        match checkCaseJmps known j p alts d cenv .leaf .leaf [] k1 with
        | some counts =>
          if caseBudgetOk alts d counts then
            rewriteCaseJmps known j p alts d cenv k1
          else .jp j [p] false (.case s alts d) k1
        | none => .jp j [p] false (.case s alts d) k1
      else .jp j [p] false (.case s alts d) k1
    | _, _, _ => .jp j ps rec b1 k1
  | .case s alts d =>
    .case s (foldCaseJpAlts known cenv alts) (foldCaseJpOpt known cenv d)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def foldCaseJpAlts (known : Lam.Known) (cenv : CtorEnv) : List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest => .mk ak (foldCaseJpCode known cenv ab) :: foldCaseJpAlts known cenv rest

def foldCaseJpOpt (known : Lam.Known) (cenv : CtorEnv) : Option Code → Option Code
  | none => none
  | some c => some (foldCaseJpCode known cenv c)
end

def foldCaseJpFun (known : Lam.Known) (fd : Fun) : Fun :=
  { fd with body := foldCaseJpCode known [] fd.body }

def foldCaseJpProg (P : Program) : Program :=
  { P with funs := P.funs.map (foldCaseJpFun P.known) }

/-! ## Stage 1C: Top-down `cenv` single-constructor `jp` unpacking (`unpackTopJpProg`) -/

def findTopUnpackParamAux (known : Lam.Known) (cenv : CtorEnv) (j : JoinId) (nParams : Nat)
    (b k : Code) : Nat → List Var → Option (Nat × Var × CtorInfo)
  | _, [] => none
  | idx, p :: rest =>
    if usesVar p b then
      match inferJpCtor known j nParams idx cenv k with
      | some ci =>
        if ci.arity ≥ 1 && ci.arity ≤ 16 && ci.key != .arr && isNonNatCtor known ci &&
            onlyDestructured p ci b && checkJmps known j nParams idx ci cenv k then
          some (idx, p, ci)
        else findTopUnpackParamAux known cenv j nParams b k (idx + 1) rest
      | none => findTopUnpackParamAux known cenv j nParams b k (idx + 1) rest
    else findTopUnpackParamAux known cenv j nParams b k (idx + 1) rest

def findTopUnpackParam (known : Lam.Known) (cenv : CtorEnv) (j : JoinId) (ps : List Var)
    (b k : Code) : Option (Nat × Var × CtorInfo) :=
  if allDistinct ps then findTopUnpackParamAux known cenv j ps.length b k 0 ps else none

mutual
/-- Unpack non-recursive join parameters whose jumps all pass the same constructor from the
enclosing top-down `cenv`. -/
def unpackTopJpCode (known : Lam.Known) (cenv : CtorEnv) (nextV : Nat) : Code → Code × Nat
  | .bind x (.ctor ci es) k =>
    let (k', v1) := unpackTopJpCode known (cenvBind known cenv x ci es) nextV k
    (.bind x (.ctor ci es) k', v1)
  | .bind x r k =>
    let (k', v1) := unpackTopJpCode known (cenvKill cenv x) nextV k
    (.bind x r k', v1)
  | .jp j ps rec b k =>
    let (b1, v1) := unpackTopJpCode known (cenvKillAll cenv ps) nextV b
    let (k1, v2) := unpackTopJpCode known cenv v1 k
    if !rec then
      match findTopUnpackParam known cenv j ps b1 k1 with
      | some (idx, p, ci) =>
        let ps' := replaceAt idx (freshVars v2 ci.arity) ps
        let b2 := unpackBody p ci v2 .leaf b1
        let k2 := rewriteJmp known j idx ci cenv k1
        (.jp j ps' false b2 k2, v2 + ci.arity)
      | none => (.jp j ps false b1 k1, v2)
    else (.jp j ps true b1 k1, v2)
  | .case s alts d =>
    let (alts', v1) := unpackTopJpAlts known cenv nextV alts
    let (d', v2) := unpackTopJpOpt known cenv v1 d
    (.case s alts' d', v2)
  | .jmp j as => (.jmp j as, nextV)
  | .ret a => (.ret a, nextV)
  | .tcall g as => (.tcall g as, nextV)
  | .trap => (.trap, nextV)

def unpackTopJpAlts (known : Lam.Known) (cenv : CtorEnv) (nextV : Nat) :
    List Alt → List Alt × Nat
  | [] => ([], nextV)
  | .mk ak ab :: rest =>
    let (ab', v1) := unpackTopJpCode known cenv nextV ab
    let (rest', v2) := unpackTopJpAlts known cenv v1 rest
    (.mk ak ab' :: rest', v2)

def unpackTopJpOpt (known : Lam.Known) (cenv : CtorEnv) (nextV : Nat) :
    Option Code → Option Code × Nat
  | none => (none, nextV)
  | some c =>
    let (c', v1) := unpackTopJpCode known cenv nextV c
    (some c', v1)
end

def unpackTopJpFun (known : Lam.Known) (fd : Fun) : Fun :=
  let v0 := max fd.vars (jpVarBoundFun fd)
  let (body', v1) := unpackTopJpCode known [] v0 fd.body
  { fd with body := body', vars := v1 }

def unpackTopJpProg (P : Program) : Program :=
  { P with funs := P.funs.map (unpackTopJpFun P.known) }

/-- One round of inner `jp` hoisting + known-ctor `jp` case-inlining + dead-ctor cleanup. -/
def jpFoldRound (P : Program) : Program :=
  dropDeadCtorProg (foldCaseJpProg (hoistJpProg P))

/-- Two rounds of `jp` hoisting & case-inlining (collapsing nested `Bool → Option` chains),
followed by top-down single-constructor `jp` unpacking and dead-ctor cleanup. -/
def jpFoldProg (P : Program) : Program :=
  dropDeadCtorProg (unpackTopJpProg (jpFoldRound (jpFoldRound P)))

/-! ## Stage 2: Dominated projection CSE & pre-call canonical-ctor projection hoisting (`projHoistProg`) -/

/-- Canonical constructor knowledge: `(y, ck, arity)` guarantees `y` holds a canonical
non-`Nat`, non-array constructor `Val.ctor ci fs` with `ci.key = ck`, `P.ctorInfo? ck = some ci`,
and `fs.length = arity`. -/
abbrev CInfoEnv := List (Var × Key.CtorKey × Nat)

def lookupProjExact (y : Var) (ck : Key.CtorKey) (idx : Nat) : ProjEnv → Option Var
  | [] => none
  | (w, y', ck', idx') :: rest =>
    if y' == y && ck' == ck && idx' == idx then some w
    else lookupProjExact y ck idx rest

def lookupCInfo (y : Var) : CInfoEnv → Option (Key.CtorKey × Nat)
  | [] => none
  | (y', ck, ar) :: rest => if y' == y then some (ck, ar) else lookupCInfo y rest

def cinfoKill (ci : CInfoEnv) (x : Var) : CInfoEnv :=
  ci.filter fun (y, _, _) => y != x

def cinfoKillAll (ci : CInfoEnv) (ps : List Var) : CInfoEnv :=
  ci.filter fun (y, _, _) => !ps.contains y

def addCInfoIfCanonical (P : Program) (cinfo : CInfoEnv) (y : Var) (ck : Key.CtorKey) : CInfoEnv :=
  if ck == .arr || P.known.natZero == some ck || P.known.natSucc == some ck then cinfo
  else
    match P.ctorInfo? ck with
    | some ci =>
      if ci.key == ck && ci.arity ≥ 1 then (y, ck, ci.arity) :: cinfoKill cinfo y
      else cinfo
    | none => cinfo

/-- Maximum projections hoisted above a single call site. -/
def maxHoistPerCall : Nat := 16

abbrev HoistCand := Var × Key.CtorKey × Nat

def hasCand (cands : List HoistCand) (y : Var) (ck : Key.CtorKey) (idx : Nat) : Bool :=
  cands.any fun (y', ck', idx') => y' == y && ck' == ck && idx' == idx

mutual
/-- Untrusted collector finding post-call `.proj y ck idx` occurrences in `c` eligible to hoist
before a call (already guaranteed canonical in `cinfo`, not in `penv`, not shadowed). -/
def collectHoistCode (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
    (acc : List HoistCand) : Code → List HoistCand
  | .bind x (.proj y ck idx) k =>
    let y' := al.getD y y
    let acc1 :=
      if acc.length < maxHoistPerCall && !hasCand acc y' ck idx &&
          (lookupProjExact y' ck idx penv).isNone then
        match lookupCInfo y' cinfo with
        | some (ck', ar) =>
          if ck' == ck && idx < ar then (y', ck, idx) :: acc else acc
        | none => acc
      else acc
    collectHoistCode (cinfoKill cinfo x) (penvKill penv x) (al.erase x) acc1 k
  | .bind x _ k =>
    collectHoistCode (cinfoKill cinfo x) (penvKill penv x) (al.erase x) acc k
  | .jp _ ps _ b k =>
    let acc1 := collectHoistCode (cinfoKillAll cinfo ps) (penvKillAll penv ps) (eraseAllVar al ps) acc b
    collectHoistCode cinfo penv al acc1 k
  | .case _ alts d =>
    let acc1 := collectHoistAlts cinfo penv al acc alts
    collectHoistOpt cinfo penv al acc1 d
  | .jmp .. | .ret _ | .tcall .. | .trap => acc

def collectHoistAlts (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
    (acc : List HoistCand) : List Alt → List HoistCand
  | [] => acc
  | .mk _ b :: rest =>
    collectHoistAlts cinfo penv al (collectHoistCode cinfo penv al acc b) rest

def collectHoistOpt (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
    (acc : List HoistCand) : Option Code → List HoistCand
  | none => acc
  | some c => collectHoistCode cinfo penv al acc c
end

/-- Wrap hoisted projections `(v_i := y.ck.idx)` around `tail`. -/
def wrapHoistedProjs : List HoistCand → Nat → Code → Code
  | [], _, tail => tail
  | (y, ck, idx) :: rest, nextV, tail =>
    .bind nextV (.proj y ck idx) (wrapHoistedProjs rest (nextV + 1) tail)

/-- Filter `cinfo` to variables that are not directly passed in `as'` and not shadowed by `x`. -/
def callHoistCInfo (cinfo : CInfoEnv) (x : Var) (as' : List Arg) : CInfoEnv :=
  cinfo.filter fun (y, _, _) => y != x && !argsUseVar y as'

/-- Filter `cinfo` to variables eligible to hoist projections before a non-recursive `.jp`:
not shadowed by join parameters `ps` and already partially projected in `penv` (so hoisting
their remaining projected fields lets the parent die before the join). -/
def jpHoistCInfo (cinfo : CInfoEnv) (penv : ProjEnv) (ps : List Var) (rec : Bool) : CInfoEnv :=
  if rec then []
  else cinfo.filter fun (y, ck, _) =>
    !ps.contains y && penv.any (fun (_, y', ck', _) => y' == y && ck' == ck)

/-- Whether every argument in `as` starting at field index `idx` is `.var w` where
`(w, y, ck, idx)` is recorded in `penv`. -/
def argsMatchProjFields (penv : ProjEnv) (y : Var) (ck : Key.CtorKey) :
    Nat → List Arg → Bool
  | _, [] => true
  | idx, .var w :: rest =>
    (penv.any fun (w', y', ck', idx') => w' == w && y' == y && ck' == ck && idx' == idx) &&
      argsMatchProjFields penv y ck (idx + 1) rest
  | _, _ :: _ => false

/-- Search `cinfo` for an existing live variable `y` known to hold canonical constructor `ci`
whose projected fields `0 .. ci.arity - 1` match `as'` in order. -/
def findCtorEta (penv : ProjEnv) (ci : CtorInfo) (as' : List Arg) : CInfoEnv → Option Var
  | [] => none
  | (y, ck, ar) :: rest =>
    if ck == ci.key && ar == ci.arity && argsMatchProjFields penv y ci.key 0 as' then some y
    else findCtorEta penv ci as' rest

/-- Canonical constructor reconstruction elimination (ctor-eta): when `as'` reconstructs an
existing live canonical non-`Nat`, non-array constructor variable `y` from its own projected
fields `0 .. ci.arity - 1`, return `some y`. -/
def matchCtorEta (P : Program) (cinfo : CInfoEnv) (penv : ProjEnv) (ci : CtorInfo)
    (as' : List Arg) : Option Var :=
  if as'.length == ci.arity && ci.arity ≥ 1 && ci.key != .arr &&
      P.known.natZero != some ci.key && P.known.natSucc != some ci.key &&
      P.ctorInfo? ci.key == some ci then
    findCtorEta penv ci as' cinfo
  else none

mutual
/-- Dominated `.proj` CSE, canonical constructor reconstruction elimination (ctor-eta), and
pre-call canonical-constructor `.proj` hoisting. -/
def projHoistCode (P : Program) (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
    (nextV : Nat) : Code → Code × Nat
  | .bind x (.proj y ck idx) k =>
    let y' := al.getD y y
    match lookupProjExact y' ck idx penv with
    | some w =>
      if varNotBound w k then
        projHoistCode P cinfo penv (al.insert x w) nextV k
      else
        let (k', v1) := projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) nextV k
        (.bind x (.arg (.var w)) k', v1)
    | none =>
      let cinfo0 := cinfoKill cinfo x
      let cinfo1 := if x != y' then addCInfoIfCanonical P cinfo0 y' ck else cinfo0
      let penv1 := penvKill penv x
      let penv2 := if x != y' then (x, y', ck, idx) :: penv1 else penv1
      let (k', v1) := projHoistCode P cinfo1 penv2 (al.erase x) nextV k
      (.bind x (.proj y' ck idx) k', v1)
  | .bind x (.ctor ci as) k =>
    let as' := substVarArgs al as
    match matchCtorEta P cinfo penv ci as' with
    | some y =>
      if varNotBound y k then
        projHoistCode P cinfo penv (al.insert x y) nextV k
      else
        let (k', v1) := projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) nextV k
        (.bind x (.arg (.var y)) k', v1)
    | none =>
      let cinfo1 :=
        if as'.length == ci.arity then addCInfoIfCanonical P (cinfoKill cinfo x) x ci.key
        else cinfoKill cinfo x
      let (k', v1) := projHoistCode P cinfo1 (penvKill penv x) (al.erase x) nextV k
      (.bind x (.ctor ci as') k', v1)
  | .bind x (.call g as) k =>
    let as' := substVarArgs al as
    let eligCInfo := callHoistCInfo cinfo x as'
    let cands := (collectHoistCode eligCInfo (penvKill penv x) (al.erase x) [] k).reverse
    let penvAfterCall := penvKill penv x
    let cinfoAfterCall := cinfoKill cinfo x
    let alAfterCall := al.erase x
    let (penvWithHoist, vMid) :=
      cands.foldl (fun (pe, nv) (y, ck, idx) => ((nv, y, ck, idx) :: pe, nv + 1)) (penvAfterCall, nextV)
    let (k', vEnd) := projHoistCode P cinfoAfterCall penvWithHoist alAfterCall vMid k
    let wrapped := wrapHoistedProjs cands nextV (.bind x (.call g as') k')
    (wrapped, vEnd)
  | .bind x r k =>
    let r' := substVarRhs al r
    let (k', v1) := projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) nextV k
    (.bind x r' k', v1)
  | .jp j ps rec b k =>
    let eligCInfo := jpHoistCInfo cinfo penv ps rec
    let cands :=
      if eligCInfo.isEmpty then []
      else (collectHoistCode eligCInfo (penvKillAll penv ps) (eraseAllVar al ps) [] b).reverse
    let (penvWithHoist, vMid) :=
      cands.foldl (fun (pe, nv) (y, ck, idx) => ((nv, y, ck, idx) :: pe, nv + 1)) (penv, nextV)
    let (b', v1) := projHoistCode P (cinfoKillAll cinfo ps) (penvKillAll penvWithHoist ps) (eraseAllVar al ps) vMid b
    let (k', v2) := projHoistCode P cinfo penvWithHoist al v1 k
    (wrapHoistedProjs cands nextV (.jp j ps rec b' k'), v2)
  | .jmp j as => (.jmp j (substVarArgs al as), nextV)
  | .case s alts d =>
    let s' := al.getD s s
    let (alts', v1) := projHoistAlts P s' cinfo penv al nextV alts
    let (d', v2) := projHoistOpt P cinfo penv al v1 d
    (.case s' alts' d', v2)
  | .ret a => (.ret (substVarArg al a), nextV)
  | .tcall g as => (.tcall g (substVarArgs al as), nextV)
  | .trap => (.trap, nextV)

def projHoistAlts (P : Program) (s' : Var) (cinfo : CInfoEnv) (penv : ProjEnv)
    (al : Src.NatMap Var) (nextV : Nat) : List Alt → List Alt × Nat
  | [] => ([], nextV)
  | .mk ck b :: rest =>
    let cinfoArm := addCInfoIfCanonical P cinfo s' ck
    let (b', v1) := projHoistCode P cinfoArm penv al nextV b
    let (rest', v2) := projHoistAlts P s' cinfo penv al v1 rest
    (.mk ck b' :: rest', v2)

def projHoistOpt (P : Program) (cinfo : CInfoEnv) (penv : ProjEnv)
    (al : Src.NatMap Var) (nextV : Nat) : Option Code → Option Code × Nat
  | none => (none, nextV)
  | some c =>
    let (c', v1) := projHoistCode P cinfo penv al nextV c
    (some c', v1)
end

def projHoistFun (P : Program) (fd : Fun) : Fun :=
  let v0 := max fd.vars (jpVarBoundFun fd)
  let (body', v1) := projHoistCode P [] [] .leaf v0 fd.body
  { fd with body := body', vars := v1 }

/-- Run dominated `.proj` CSE and pre-call canonical-ctor `.proj` hoisting when `allCtorsCanonical P`. -/
def projHoistProg (P : Program) : Program :=
  if allCtorsCanonical P then
    { P with funs := P.funs.map (projHoistFun P) }
  else P

/-- Combined exact-clock pass: join-point known-constructor folding followed by projection CSE and
pre-call canonical-constructor projection hoisting. -/
def run (P : Program) : Program :=
  projHoistProg (jpFoldProg P)

def hoistJpProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) hoistJpFun P.funs }

theorem hoistJpProg_par_eq (workers : Nat) (P : Program) :
    hoistJpProgPar workers P = hoistJpProg P := by
  unfold hoistJpProgPar hoistJpProg
  rw [Par.parMapNatMap_eq]

def foldCaseJpProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (foldCaseJpFun P.known) P.funs }

theorem foldCaseJpProg_par_eq (workers : Nat) (P : Program) :
    foldCaseJpProgPar workers P = foldCaseJpProg P := by
  unfold foldCaseJpProgPar foldCaseJpProg
  rw [Par.parMapNatMap_eq]

def unpackTopJpProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (unpackTopJpFun P.known) P.funs }

theorem unpackTopJpProg_par_eq (workers : Nat) (P : Program) :
    unpackTopJpProgPar workers P = unpackTopJpProg P := by
  unfold unpackTopJpProgPar unpackTopJpProg
  rw [Par.parMapNatMap_eq]

def jpFoldRoundPar (workers : Nat) (P : Program) : Program :=
  SpecInline.dropDeadCtorProgPar workers (foldCaseJpProgPar workers (hoistJpProgPar workers P))

theorem jpFoldRound_par_eq (workers : Nat) (P : Program) :
    jpFoldRoundPar workers P = jpFoldRound P := by
  unfold jpFoldRoundPar jpFoldRound
  simp only [SpecInline.dropDeadCtorProg_par_eq, foldCaseJpProg_par_eq, hoistJpProg_par_eq]

/-- Single-function fused pipeline for `jpFoldProg` (all 8 stages in one pass). -/
def jpFoldFun (known : Lam.Known) (fd : Fun) : Fun :=
  let r1 := SpecInline.dropDeadCtorFun (foldCaseJpFun known (hoistJpFun fd))
  let r2 := SpecInline.dropDeadCtorFun (foldCaseJpFun known (hoistJpFun r1))
  SpecInline.dropDeadCtorFun (unpackTopJpFun known r2)

theorem jpFoldProg_eq_map (P : Program) :
    jpFoldProg P = { P with funs := P.funs.map (jpFoldFun P.known) } := by
  unfold jpFoldProg jpFoldRound SpecInline.dropDeadCtorProg unpackTopJpProg
    foldCaseJpProg hoistJpProg jpFoldFun
  simp only [Par.natMap_map_map]

def jpFoldProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (jpFoldFun P.known) P.funs }

theorem jpFoldProg_par_eq (workers : Nat) (P : Program) :
    jpFoldProgPar workers P = jpFoldProg P := by
  rw [jpFoldProg_eq_map]
  unfold jpFoldProgPar
  rw [Par.parMapNatMap_eq]

def projHoistProgPar (workers : Nat) (P : Program) : Program :=
  if allCtorsCanonical P then
    { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (projHoistFun P) P.funs }
  else P

theorem projHoistProg_par_eq (workers : Nat) (P : Program) :
    projHoistProgPar workers P = projHoistProg P := by
  unfold projHoistProgPar projHoistProg
  split
  · rw [Par.parMapNatMap_eq]
  · rfl

/-- Deterministic `workers`-way parallel `ProjHoist.run`. -/
def runPar (workers : Nat) (P : Program) : Program :=
  projHoistProgPar workers (jpFoldProgPar workers P)

theorem run_par_eq (workers : Nat) (P : Program) : runPar workers P = run P := by
  unfold runPar run
  rw [projHoistProg_par_eq, jpFoldProg_par_eq]

end IxCC.Own.Plain.ProjHoist
