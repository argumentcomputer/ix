import IxCC.Own.Plain.SpecInline
import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.UnpackProjJp
import IxCC.Own.Plain.Par

/-! # Certified Local Copy Propagation, Known-Ctor Folding & Dead-Pure Cleanup (`IxCC.Own.Plain.CtorFold`)

A pure, total, exact-clock (`Sim Eq id`) `Fir.Program → Fir.Program` pass composed of two
independently proved stages:

1. **Top-down copy propagation & known-constructor folding (`foldProg`):**
   - Tracks variable aliases `al` (`x := .arg a` and folded projections) and locally constructed
     non-array constructors `cenv` (`x := .ctor ci es` of arbitrary arity — including 1-field
     scalar wrappers, `Prod`, 8-field `Digest64`, and 16-field `State`/`Block`).
   - Substitutes `al` into all arguments, RHS operands, and `case` scrutinees.
   - Folds `.proj y ck i` on a known constructor `y' := ctor ci es` (`ci.key = ck`, `i < es.length`)
     directly to `.arg es[i]` and records the alias for downstream chains.
   - Folds `.case y alts d` on a known constructor `y' := ctor ci es` directly to the matching arm
     `findAlt ci.key alts d` (handling arbitrary-depth nested tuples/records in a single sweep).

2. **Bottom-up dead pure-binding elimination (`dropDeadProg`):**
   - Drops dead `.ctor`, `.arg`, and `.proj` bindings whose bound variable has zero free uses in
     the continuation (eliminating all folded constructor cells and copy chains).

Every function is total (zero `partial`, zero `sorry`) and formally proved sound (`Sim Eq id`)
in `IxCC.Own.Plain.Proof.CtorFold`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.CtorFold

open IxCC.Fir
open IxCC.Own.Plain.SpecInline (allDistinct varNotBound argUsesVar argsUseVar addArgSet
  addArgsSet addRhsSet unionSet eraseAllSet CtorEnv lookupCtor cenvKill cenvKillAll)

/-! ## Stage 1: Copy propagation & known-constructor `.proj`/`.case` folding (`foldProg`) -/

abbrev AliasEnv := List (Var × Arg)

def lookupAlias (x : Var) : AliasEnv → Option Arg
  | [] => none
  | (w, a) :: rest => if w == x then some a else lookupAlias x rest

def substArg (al : AliasEnv) : Arg → Arg
  | .var x => (lookupAlias x al).getD (.var x)
  | a => a

def substArgs (al : AliasEnv) : List Arg → List Arg
  | [] => []
  | a :: rest => substArg al a :: substArgs al rest

def substVar (al : AliasEnv) (x : Var) : Var :=
  match lookupAlias x al with
  | some (.var y) => y
  | _ => x

def alKill (al : AliasEnv) (x : Var) : AliasEnv :=
  al.filter fun (w, a) => w != x && !argUsesVar x a

def alKillAll (al : AliasEnv) (ps : List Var) : AliasEnv :=
  al.filter fun (w, a) => !ps.contains w && !ps.any (fun p => argUsesVar p a)

def alBind (al : AliasEnv) (x : Var) (a : Arg) : AliasEnv :=
  let al1 := alKill al x
  if !argUsesVar x a then (x, a) :: al1 else al1

/-- Record a locally constructed non-array constructor `x := ctor ci es` of any arity. -/
def cenvBindAny (cenv : CtorEnv) (x : Var) (ci : CtorInfo) (es : List Arg) : CtorEnv :=
  let cenv1 := cenvKill cenv x
  if !argsUseVar x es && es.length == ci.arity && ci.key != .arr then
    (x, ci, es) :: cenv1
  else cenv1

mutual
/-- Top-down copy propagation and known-constructor `.proj`/`.case` folding. -/
def foldCode (al : AliasEnv) (cenv : CtorEnv) (c : Code) : Code :=
  match c with
  | .bind x (.arg a) k =>
    let a' := substArg al a
    .bind x (.arg a') (foldCode (alBind al x a') (cenvKill cenv x) k)
  | .bind x (.ctor ci es) k =>
    let es' := substArgs al es
    .bind x (.ctor ci es') (foldCode (alKill al x) (cenvBindAny cenv x ci es') k)
  | .bind x (.proj y ck i) k =>
    let y' := substVar al y
    match lookupCtor y' cenv with
    | some (ci, es) =>
      if ci.key == ck then
        match es[i]? with
        | some e =>
          let e' := substArg al e
          .bind x (.arg e') (foldCode (alBind al x e') (cenvKill cenv x) k)
        | none =>
          .bind x (.proj y' ck i) (foldCode (alKill al x) (cenvKill cenv x) k)
      else
        .bind x (.proj y' ck i) (foldCode (alKill al x) (cenvKill cenv x) k)
    | none =>
      .bind x (.proj y' ck i) (foldCode (alKill al x) (cenvKill cenv x) k)
  | .bind x (.prim op as) k =>
    .bind x (.prim op (substArgs al as)) (foldCode (alKill al x) (cenvKill cenv x) k)
  | .bind x (.call g as) k =>
    .bind x (.call g (substArgs al as)) (foldCode (alKill al x) (cenvKill cenv x) k)
  | .jp j ps rec b k =>
    .jp j ps rec (foldCode (alKillAll al ps) (cenvKillAll cenv ps) b) (foldCode al cenv k)
  | .jmp j as => .jmp j (substArgs al as)
  | .case y alts d =>
    let y' := substVar al y
    match lookupCtor y' cenv with
    | some (ci, _) => foldCaseFindAlt y' ci.key al cenv alts d
    | none => .case y' (foldAlts al cenv alts) (foldOpt al cenv d)
  | .ret a => .ret (substArg al a)
  | .tcall g as => .tcall g (substArgs al as)
  | .trap => .trap
termination_by sizeOf c

def foldCaseFindAlt (y' : Var) (ck : Key.CtorKey) (al : AliasEnv) (cenv : CtorEnv)
    (alts : List Alt) (d : Option Code) : Code :=
  match alts, d with
  | [], none => .case y' [] none
  | [], some dc => foldCode al cenv dc
  | .mk ak ab :: rest, d =>
    if ak = ck then foldCode al cenv ab
    else foldCaseFindAlt y' ck al cenv rest d
termination_by sizeOf alts + sizeOf d

def foldAlts (al : AliasEnv) (cenv : CtorEnv) (alts : List Alt) : List Alt :=
  match alts with
  | [] => []
  | .mk ak ab :: rest => .mk ak (foldCode al cenv ab) :: foldAlts al cenv rest
termination_by sizeOf alts

def foldOpt (al : AliasEnv) (cenv : CtorEnv) (d : Option Code) : Option Code :=
  match d with
  | none => none
  | some c => some (foldCode al cenv c)
termination_by sizeOf d
end

def foldFun (fd : Fun) : Fun :=
  { fd with body := foldCode [] [] fd.body }

def foldProg (P : Program) : Program :=
  { P with funs := P.funs.map foldFun }

/-! ## Stage 1.5: Non-recursive tail-call join-point elimination (`foldTailJpProg`) -/

def substTailVar (x : Var) : List Var → List Arg → Arg
  | p :: ps, a :: as => if p == x then a else substTailVar x ps as
  | _, _ => .var x

def substTailArg (ps : List Var) (as : List Arg) : Arg → Arg
  | .var x => substTailVar x ps as
  | a => a

def substTailArgs (ps : List Var) (as : List Arg) (tas : List Arg) : List Arg :=
  tas.map (substTailArg ps as)

def tailArgsNotBound (ps : List Var) (tas : List Arg) (c : Code) : Bool :=
  tas.all fun
    | .var x => ps.contains x || varNotBound x c
    | _ => true

mutual
def checkTailJmps (j : JoinId) (nParams : Nat) : Code → Bool
  | .bind _ _ k => checkTailJmps j nParams k
  | .jp j' _ _ b k => j' != j && checkTailJmps j nParams b && checkTailJmps j nParams k
  | .jmp j' as => if j' == j then as.length == nParams else true
  | .case _ alts d => checkTailJmpsAlts j nParams alts && checkTailJmpsOpt j nParams d
  | .ret _ | .tcall .. | .trap => true

def checkTailJmpsAlts (j : JoinId) (nParams : Nat) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => checkTailJmps j nParams b && checkTailJmpsAlts j nParams rest

def checkTailJmpsOpt (j : JoinId) (nParams : Nat) : Option Code → Bool
  | none => true
  | some c => checkTailJmps j nParams c
end

mutual
def rewriteTailJmps (j : JoinId) (ps : List Var) (g : FunId) (tas : List Arg) : Code → Code
  | .bind x r k => .bind x r (rewriteTailJmps j ps g tas k)
  | .jp j' ps' rec b k =>
    .jp j' ps' rec (rewriteTailJmps j ps g tas b) (rewriteTailJmps j ps g tas k)
  | .jmp j' as => if j' == j then .tcall g (substTailArgs ps as tas) else .jmp j' as
  | .case s alts d =>
    .case s (rewriteTailJmpsAlts j ps g tas alts) (rewriteTailJmpsOpt j ps g tas d)
  | .ret a => .ret a
  | .tcall h as => .tcall h as
  | .trap => .trap

def rewriteTailJmpsAlts (j : JoinId) (ps : List Var) (g : FunId) (tas : List Arg) :
    List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest =>
    .mk ak (rewriteTailJmps j ps g tas ab) :: rewriteTailJmpsAlts j ps g tas rest

def rewriteTailJmpsOpt (j : JoinId) (ps : List Var) (g : FunId) (tas : List Arg) :
    Option Code → Option Code
  | none => none
  | some c => some (rewriteTailJmps j ps g tas c)
end

mutual
/-- Collapse non-recursive `.jp j ps false (.tcall g tas) k` wrappers directly into `.tcall g`
at every jump site, exposing direct self-tail-calls to downstream `UnboxProd` unboxing. -/
def foldTailJpCode : Code → Code
  | .bind x r k => .bind x r (foldTailJpCode k)
  | .jp j ps rec b k =>
    let b' := foldTailJpCode b
    let k' := foldTailJpCode k
    match rec, b' with
    | false, .tcall g tas =>
      if allDistinct ps && tailArgsNotBound ps tas k' && checkTailJmps j ps.length k' then
        rewriteTailJmps j ps g tas k'
      else .jp j ps false (.tcall g tas) k'
    | _, _ => .jp j ps rec b' k'
  | .case s alts d => .case s (foldTailJpAlts alts) (foldTailJpOpt d)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def foldTailJpAlts : List Alt → List Alt
  | [] => []
  | .mk ak ab :: rest => .mk ak (foldTailJpCode ab) :: foldTailJpAlts rest

def foldTailJpOpt : Option Code → Option Code
  | none => none
  | some c => some (foldTailJpCode c)
end

def foldTailJpFun (fd : Fun) : Fun :=
  { fd with body := foldTailJpCode fd.body }

def foldTailJpProg (P : Program) : Program :=
  { P with funs := P.funs.map foldTailJpFun }

/-! ## Stage 2: Bottom-up dead pure-binding cleanup (`dropDeadProg`) -/

mutual
/-- Drop dead `.ctor`, `.arg`, and `.proj` bindings in a single bottom-up pass while computing
the exact free-variable set of the resulting code. -/
def dropDeadPureFV : Code → Code × Src.NatSet
  | .bind x (.ctor ci as) k =>
    let (k', fv) := dropDeadPureFV k
    if !fv.contains x then (k', fv)
    else (.bind x (.ctor ci as) k', addArgsSet (fv.erase x) as)
  | .bind x (.arg a) k =>
    let (k', fv) := dropDeadPureFV k
    if !fv.contains x then (k', fv)
    else (.bind x (.arg a) k', addArgSet (fv.erase x) a)
  | .bind x (.proj y ck i) k =>
    let (k', fv) := dropDeadPureFV k
    if !fv.contains x then (k', fv)
    else (.bind x (.proj y ck i) k', Src.NatSet.insert (fv.erase x) y)
  | .bind x r k =>
    let (k', fv) := dropDeadPureFV k
    (.bind x r k', addRhsSet (fv.erase x) r)
  | .jp j ps rec b k =>
    let (b', bfv) := dropDeadPureFV b
    let (k', kfv) := dropDeadPureFV k
    (.jp j ps rec b' k', unionSet (eraseAllSet bfv ps) kfv)
  | .jmp j as => (.jmp j as, addArgsSet .leaf as)
  | .case s alts d =>
    let (alts', afv) := dropDeadPureAltsFV alts
    let (d', dfv) := dropDeadPureOptFV d
    (.case s alts' d', (unionSet afv dfv).insert s)
  | .ret a => (.ret a, addArgSet .leaf a)
  | .tcall g as => (.tcall g as, addArgsSet .leaf as)
  | .trap => (.trap, .leaf)

def dropDeadPureAltsFV : List Alt → List Alt × Src.NatSet
  | [] => ([], .leaf)
  | .mk ak ab :: rest =>
    let (ab', bfv) := dropDeadPureFV ab
    let (rest', rfv) := dropDeadPureAltsFV rest
    (.mk ak ab' :: rest', unionSet bfv rfv)

def dropDeadPureOptFV : Option Code → Option Code × Src.NatSet
  | none => (none, .leaf)
  | some c =>
    let (c', cfv) := dropDeadPureFV c
    (some c', cfv)
end

def dropDeadFun (fd : Fun) : Fun :=
  { fd with body := (dropDeadPureFV fd.body).1 }

def dropDeadProg (P : Program) : Program :=
  { P with funs := P.funs.map dropDeadFun }

/-- Combined exact-clock pass: local copy propagation + known-constructor `.proj`/`.case` folding,
non-recursive tail-call join collapse, strict-projection join unpacking (`UnpackProjJp.run`),
post-unpack copy propagation, and dead pure-binding (`.ctor`/`.arg`/`.proj`) cleanup. -/
def run (P : Program) : Program :=
  dropDeadProg (foldProg (UnpackProjJp.run (foldTailJpProg (foldProg P))))

def foldProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) foldFun P.funs }

theorem foldProg_par_eq (workers : Nat) (P : Program) :
    foldProgPar workers P = foldProg P := by
  unfold foldProgPar foldProg
  rw [Par.parMapNatMap_eq]

def foldTailJpProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) foldTailJpFun P.funs }

theorem foldTailJpProg_par_eq (workers : Nat) (P : Program) :
    foldTailJpProgPar workers P = foldTailJpProg P := by
  unfold foldTailJpProgPar foldTailJpProg
  rw [Par.parMapNatMap_eq]

def unpackProjJpPar (workers : Nat) (P : Program) : Program :=
  let f1 := Par.parMapNatMap workers (fun fd => fd.vars + 1) (UnpackProjJp.unpackFun P.known) P.funs
  let P1 : Program := { P with funs := f1 }
  let f2 := Par.parMapNatMap workers (fun fd => fd.vars + 1) (UnpackProjJp.hoistFun P1.ctors P1.known) P1.funs
  { P1 with funs := f2 }

theorem unpackProjJp_par_eq (workers : Nat) (P : Program) :
    unpackProjJpPar workers P = UnpackProjJp.run P := by
  unfold unpackProjJpPar UnpackProjJp.run UnpackProjJp.hoistProg UnpackProjJp.unpackProg
  simp only [Par.parMapNatMap_eq]

def dropDeadProgPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) dropDeadFun P.funs }

theorem dropDeadProg_par_eq (workers : Nat) (P : Program) :
    dropDeadProgPar workers P = dropDeadProg P := by
  unfold dropDeadProgPar dropDeadProg
  rw [Par.parMapNatMap_eq]

/-- Single-function fused pipeline for `CtorFold.run` (all 6 stages in one pass). -/
def runFun (ctors : List Lam.CtorInfo) (known : Lam.Known) (fd : Fun) : Fun :=
  dropDeadFun (foldFun (UnpackProjJp.hoistFun ctors known
    (UnpackProjJp.unpackFun known (foldTailJpFun (foldFun fd)))))

theorem run_eq_map (P : Program) :
    run P = { P with funs := P.funs.map (runFun P.ctors P.known) } := by
  unfold run dropDeadProg foldProg UnpackProjJp.run UnpackProjJp.hoistProg
    UnpackProjJp.unpackProg foldTailJpProg runFun
  simp only [Par.natMap_map_map]

/-- Deterministic `workers`-way fused parallel `CtorFold.run` (1 task barrier instead of 6). -/
def runPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) (runFun P.ctors P.known) P.funs }

theorem run_par_eq (workers : Nat) (P : Program) : runPar workers P = run P := by
  rw [run_eq_map]
  unfold runPar
  rw [Par.parMapNatMap_eq]

end IxCC.Own.Plain.CtorFold
