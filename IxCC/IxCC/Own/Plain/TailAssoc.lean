import IxCC.Fir.Semantics
import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.CafHoist

/-! # Certified Tail-Modulo-Associative Conversion (`IxCC.Own.Plain.TailAssoc`)

A pure, total, deterministic `Fir.Program → Fir.Program` pass that converts
self-recursive functions whose non-tail self-calls are combined by an
associative, commutative scalar binary primitive with a two-sided identity
(`natAdd`, or fixed-width `word w {add, mul, xor, lor, land}`) into
accumulator-passing tail-recursive workers:

* For an eligible function `f(ps)` and associative operator `op` with identity
  `id_op`, synthesizes a fresh worker `f_acc(ps..., acc)` at `FunId := Q.size`
  and replaces `f`'s body with `.tcall f_acc (ps ++ [.lit (.nat id_op)])`.
* Inside `f_acc`:
  - Base return `.ret (.lit (.nat id_op))` becomes `.ret (.var acc)`;
    any other base return `.ret a` becomes
    `.bind z (.prim op [.var acc, a]) (.ret (.var z))`.
  - Double self-call chains
    `r1 := call f args1; r2 := call f args2; op(..., r1, r2)` thread `acc`
    directly through both calls:
    `acc0 := fold op acc extras; acc1 := call f_acc (args1 ++ [acc0]); tcall f_acc (args2 ++ [acc1])`.
  - Single tail-modulo-`op` self-calls
    `r := call f recArgs; preBinds; op(..., e, r)` fold `e` into `acc` and emit
    `.tcall f_acc (recArgs ++ [.var acc'])`.
  - Any remaining non-tail self-call `r := call f args` calls
    `f_acc (args ++ [.lit (.nat id_op)])` directly, avoiding wrapper overhead.
* Every transformation is gated by a decidable safety check (`specOk`):
  - Every base return is statically in `op`'s scalar value domain.
  - Every operand moved before a recursive call is either statically in `op`'s
    domain (`SafetyMode.domSafe`, valid even for non-terminating or trapping
    functions), or the function is trap-free and structurally decreasing on a
    designated parameter via `.proj` peeling (`SafetyMode.decSafe`).

Semantic soundness (`tailAssoc_eval_eq`, `run_retained`, `run_refines`,
`tailAssoc_sim`, `natAdd_overflow_monotone`) is proved in
`IxCC.Own.Plain.Proof.TailAssoc` with zero `sorry` and standard axioms only. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.TailAssoc

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Fun Program CtorInfo)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt)
open IxCC.Own.Plain.CafHoist (freshBase maxCodeVar)

/-! ## Associative scalar binary primitives -/

/-- Binary scalar primitives with a two-sided identity, associativity, and
commutativity on their value domain. -/
inductive AssocOp where
  | natAdd
  | wordAdd (w : Src.Width)
  | wordMul (w : Src.Width)
  | wordXor (w : Src.Width)
  | wordOr  (w : Src.Width)
  | wordAnd (w : Src.Width)
  deriving DecidableEq, Repr, Inhabited

namespace AssocOp

/-- Underlying `Lam.Prim` for an `AssocOp`. -/
def toPrim : AssocOp → Lam.Prim
  | .natAdd    => .natAdd
  | .wordAdd w => .word w .add
  | .wordMul w => .word w .mul
  | .wordXor w => .word w .xor
  | .wordOr  w => .word w .lor
  | .wordAnd w => .word w .land

/-- Recognize a supported associative scalar binary primitive. -/
def ofPrim? : Lam.Prim → Option AssocOp
  | .natAdd        => some .natAdd
  | .word w .add   => some (.wordAdd w)
  | .word w .mul   => some (.wordMul w)
  | .word w .xor   => some (.wordXor w)
  | .word w .lor   => some (.wordOr w)
  | .word w .land  => some (.wordAnd w)
  | _              => none

/-- Two-sided identity element (as a `Nat` literal) for `op`. -/
def idNat : AssocOp → Nat
  | .natAdd    => 0
  | .wordAdd _ => 0
  | .wordMul _ => 1
  | .wordXor _ => 0
  | .wordOr  _ => 0
  | .wordAnd w => w.size - 1

/-- Value domain predicate on `Nat`: unconstrained for `natAdd`, below `w.size`
for fixed-width word operations. -/
def inDomain : AssocOp → Nat → Prop
  | .natAdd, _ => True
  | .wordAdd w, n | .wordMul w, n | .wordXor w, n | .wordOr w, n | .wordAnd w, n =>
    n < w.size

/-- Decidable check for `AssocOp.inDomain`. -/
def inDomainB : AssocOp → Nat → Bool
  | .natAdd, _ => true
  | .wordAdd w, n | .wordMul w, n | .wordXor w, n | .wordOr w, n | .wordAnd w, n =>
    decide (n < w.size)

/-- Mathematical binary operation on `Nat` matching `Fir.primResult` on `inDomain` inputs. -/
def apply : AssocOp → Nat → Nat → Nat
  | .natAdd,    a, b => a + b
  | .wordAdd w, a, b => (a + b) % w.size
  | .wordMul w, a, b => (a * b) % w.size
  | .wordXor _, a, b => a ^^^ b
  | .wordOr  _, a, b => a ||| b
  | .wordAnd _, a, b => a &&& b

/-- Whether a `Lam.Prim` always yields a `.lit (.nat n)` satisfying `op.inDomain n`
whenever `Fir.primResult` returns `.ok`. -/
def primReturnsInDomain (op : AssocOp) (p : Lam.Prim) : Bool :=
  match op with
  | .natAdd =>
    match p with
    | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPow | .natGcd
    | .natLand | .natLor | .natXor | .natShl | .natShr | .natPred => true
    | .word _ wop => !wop.isDecision
    | _ => false
  | .wordAdd w | .wordMul w | .wordXor w | .wordOr w | .wordAnd w =>
    match p with
    | .word w' wop =>
      w' == w &&
        match wop with
        | .add | .sub | .mul | .div | .mod | .land | .lor | .xor
        | .shiftLeft | .shiftRight | .complement | .neg | .ofNat => true
        | _ => false
    | _ => false

/-- Check whether an `Arg` is guaranteed to hold a value in `op`'s domain
given `domVars` (variables known to hold values in `op`'s domain). -/
def argInDomain (op : AssocOp) (domVars : List Var) : Arg → Bool
  | .lit (.nat n) => op.inDomainB n
  | .var x => domVars.contains x
  | _ => false

end AssocOp

/-! ## Helper utilities -/

/-- Whether all elements of `xs` are pairwise distinct. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

/-- Whether `fd` carries any non-default surface contract metadata. -/
def funHasWrittenContracts (fd : Fun) : Bool :=
  fd.contracts.any (!·.isDefault) || !fd.result.isDefault || !fd.letContracts.isEmpty

/-- Whether a non-call RHS cannot trap (returns only `.ok` or `.stuck`). -/
def rhsPureNoTrap : Rhs → Bool
  | .arg _ | .ctor _ _ | .proj _ _ _ => true
  | .prim p _ => !p.isArr
  | .call _ _ => false

/-- Filter `x` out of a variable list (used when a binder shadows `x`). -/
def removeVar (x : Var) (xs : List Var) : List Var :=
  xs.filter (· != x)

/-- Filter all `ps` out of a variable list. -/
def removeVars (ps : List Var) (xs : List Var) : List Var :=
  xs.filter fun v => !ps.contains v

/-- Remove a single occurrence of `.var r` from `es`, returning `some rest` when
`.var r` appears at least once and `r` does not occur anywhere in `rest`. -/
def extractSingleVar (r : Var) : List Arg → Option (List Arg)
  | [] => none
  | a :: rest =>
    if a == .var r then
      if !argsHas r rest then some rest else none
    else if argHas r a then none
    else (extractSingleVar r rest).map (a :: ·)

/-- Wrap `k` with a list of `.bind x rhs` prefix bindings. -/
def wrapBinds : List (Var × Rhs) → Code → Code
  | [], k => k
  | (x, rhs) :: rest, k => .bind x rhs (wrapBinds rest k)

/-- Fold `extras` into accumulator `acc` via `op.toPrim`, allocating fresh
variables starting at `nv`, then pass the final accumulator variable to `cont`. -/
def foldAcc (op : AssocOp) (acc : Var) (nv : Nat) : List Arg → (Var → Nat → Code) → Code × Nat
  | [], cont => (cont acc nv, nv)
  | e :: rest, cont =>
    let z := nv
    let (body, nv') := foldAcc op z (nv + 1) rest cont
    (.bind z (.prim op.toPrim [.var acc, e]) body, nv')

/-- Peel a pure chain of associative `op` bindings starting from `cur` and
ending in `.ret (.var last)`. Because `!freeInCode cur k` holds at every step,
every collected operand in `extras` evaluates identically in the entry environment. -/
def peelCombineOnly (op : AssocOp) (cur : Var) : Code → Option (List Arg)
  | .ret (.var x) => if x == cur then some [] else none
  | .bind z (.prim p [a₁, a₂]) k =>
    if p == op.toPrim && z != cur then
      if a₁ == .var cur && !argHas cur a₂ && !freeInCode cur k then
        (peelCombineOnly op z k).map (a₂ :: ·)
      else if a₂ == .var cur && !argHas cur a₁ && !freeInCode cur k then
        (peelCombineOnly op z k).map (a₁ :: ·)
      else none
    else none
  | _ => none

/-- Peel zero or more pure non-trapping prefix bindings (not mentioning `cur`)
followed by a `peelCombineOnly` chain starting at `cur`. -/
def peelAssocChain (op : AssocOp) (cur : Var) (c : Code) :
    Option (List (Var × Rhs) × List Arg) :=
  match peelCombineOnly op cur c with
  | some es => some ([], es)
  | none =>
    match c with
    | .bind z r k =>
      if rhsPureNoTrap r && !rhsHas cur r && z != cur then
        (peelAssocChain op cur k).map fun (pre, es) => ((z, r) :: pre, es)
      else none
    | _ => none

/-! ## Candidate discovery and static safety checks -/

/-- Safety justification for evaluating associative operands before a recursive self-call:
* `domSafe`: every moved operand is statically guaranteed to lie in `op`'s value domain
  (valid even for non-terminating or trapping functions).
* `decSafe decIdx`: the function is trap-free, calls only itself, has no recursive join
  points, and strictly decreases `valDepth` on parameter `decIdx` via `.proj` peeling. -/
inductive SafetyMode where
  | domSafe
  | decSafe (decIdx : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Specification of one tail-modulo-associative conversion. -/
structure Spec where
  orig : FunId
  op : AssocOp
  worker : FunId
  workerKey : Key.GKey
  mode : SafetyMode
  deriving DecidableEq, Repr

/-- Update `domVars` across a single `bind x r`. -/
def nextDomVars (f : FunId) (op : AssocOp) (domVars : List Var) (x : Var) (r : Rhs) : List Var :=
  let base := removeVar x domVars
  match r with
  | .arg a => if op.argInDomain domVars a then x :: base else base
  | .prim p _ => if op.primReturnsInDomain p then x :: base else base
  | .call g _ => if g == f then x :: base else base
  | _ => base

mutual
/-- Check that every base `.ret a` in `code` is statically guaranteed to lie in
`op`'s value domain (assuming self-calls to `f` return values in `op`'s domain),
and that no non-self `.tcall` occurs. -/
def checkReturnsInDomain (f : FunId) (arity : Nat) (op : AssocOp) (domVars : List Var) :
    Code → Bool
  | .bind x r k => checkReturnsInDomain f arity op (nextDomVars f op domVars x r) k
  | .jp _ ps _ b k =>
    checkReturnsInDomain f arity op (removeVars ps domVars) b &&
      checkReturnsInDomain f arity op domVars k
  | .jmp _ _ => true
  | .case _ alts d =>
    checkReturnsInDomainAlts f arity op domVars alts &&
      checkReturnsInDomainOpt f arity op domVars d
  | .ret a => op.argInDomain domVars a
  | .tcall g as => g == f && as.length == arity
  | .trap => true

def checkReturnsInDomainAlts (f : FunId) (arity : Nat) (op : AssocOp) (domVars : List Var) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    checkReturnsInDomain f arity op domVars b &&
      checkReturnsInDomainAlts f arity op domVars rest

def checkReturnsInDomainOpt (f : FunId) (arity : Nat) (op : AssocOp) (domVars : List Var) :
    Option Code → Bool
  | none => true
  | some c => checkReturnsInDomain f arity op domVars c
end

mutual
/-- Check `SafetyMode.decSafe decIdx`: the code is trap-free, contains only self-calls
to `f` (with `arity` arguments), has no recursive join points, and every self-call
passes a strict `.proj`-descendant (`subVars`) of `params[decIdx]` in slot `decIdx`. -/
def checkDecSafe (f : FunId) (arity decIdx : Nat) (eqVars subVars : List Var) : Code → Bool
  | .bind x (.call g as) k =>
    let decOk :=
      g == f && as.length == arity &&
        match as[decIdx]? with
        | some (.var y) => subVars.contains y
        | _ => false
    decOk && checkDecSafe f arity decIdx (removeVar x eqVars) (removeVar x subVars) k
  | .bind x (.proj y _ _) k =>
    let eq' := removeVar x eqVars
    let sub0 := removeVar x subVars
    let sub' := if eqVars.contains y || subVars.contains y then x :: sub0 else sub0
    checkDecSafe f arity decIdx eq' sub' k
  | .bind x (.arg (.var y)) k =>
    let eq0 := removeVar x eqVars
    let sub0 := removeVar x subVars
    let eq' := if eqVars.contains y then x :: eq0 else eq0
    let sub' := if subVars.contains y then x :: sub0 else sub0
    checkDecSafe f arity decIdx eq' sub' k
  | .bind x r k =>
    rhsPureNoTrap r &&
      checkDecSafe f arity decIdx (removeVar x eqVars) (removeVar x subVars) k
  | .jp _ ps rec b k =>
    !rec &&
      checkDecSafe f arity decIdx (removeVars ps eqVars) (removeVars ps subVars) b &&
      checkDecSafe f arity decIdx eqVars subVars k
  | .jmp _ _ => true
  | .case _ alts d =>
    checkDecSafeAlts f arity decIdx eqVars subVars alts &&
      checkDecSafeOpt f arity decIdx eqVars subVars d
  | .ret _ => true
  | .tcall g as =>
    g == f && as.length == arity &&
      match as[decIdx]? with
      | some (.var y) => subVars.contains y
      | _ => false
  | .trap => false

def checkDecSafeAlts (f : FunId) (arity decIdx : Nat) (eqVars subVars : List Var) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    checkDecSafe f arity decIdx eqVars subVars b &&
      checkDecSafeAlts f arity decIdx eqVars subVars rest

def checkDecSafeOpt (f : FunId) (arity decIdx : Nat) (eqVars subVars : List Var) :
    Option Code → Bool
  | none => true
  | some c => checkDecSafe f arity decIdx eqVars subVars c
end

/-! ## Worker body synthesis (`rewriteTail`) -/

mutual
/-- Rewrite `code` in tail position of `f` to accumulate into `acc` under `op`,
targeting `worker`. Returns `(code', nextVar, converted)` where `converted = true`
iff at least one non-tail self-call to `f` was rewritten to a tail call to `worker`.
When `requireDom = true` (`SafetyMode.domSafe`), only rewrites patterns whose moved
operands are statically in `domVars` and have empty `preBinds`. -/
def rewriteTail (f worker : FunId) (arity : Nat) (op : AssocOp) (acc : Var)
    (requireDom : Bool) (domVars : List Var) (nv : Nat) : Code → Code × Nat × Bool
  | .ret a =>
    if a == .lit (.nat op.idNat) then
      (.ret (.var acc), nv, false)
    else
      let z := nv
      (.bind z (.prim op.toPrim [.var acc, a]) (.ret (.var z)), nv + 1, false)
  | .tcall g as =>
    if g == f && as.length == arity then
      (.tcall worker (as ++ [.var acc]), nv, false)
    else
      (.tcall g as, nv, false)
  | .trap => (.trap, nv, false)
  | .jmp j as => (.jmp j as, nv, false)
  | .case x alts d =>
    let (alts', nv1, c1) := rewriteTailAlts f worker arity op acc requireDom domVars nv alts
    let (d', nv2, c2) := rewriteTailOpt f worker arity op acc requireDom domVars nv1 d
    (.case x alts' d', nv2, c1 || c2)
  | .jp j ps rec b k =>
    let (b', nv1, c1) := rewriteTail f worker arity op acc requireDom (removeVars ps domVars) nv b
    let (k', nv2, c2) := rewriteTail f worker arity op acc requireDom domVars nv1 k
    (.jp j ps rec b' k', nv2, c1 || c2)
  | .bind r1 (.call g1 args1) k =>
    if g1 == f && args1.length == arity then
      -- Pattern B: double self-call `r1 := call f args1; r2 := call f args2; op(extras, r1, r2)`
      let doubleMatch? : Option (Code × Nat × Bool) :=
        match k with
        | .bind r2 (.call g2 args2) k2 =>
          if g2 == f && args2.length == arity && r1 != r2 && !argsHas r1 args2 then
            match peelAssocChain op r2 k2 with
            | some ([], es) =>
              match extractSingleVar r1 es with
              | some rest =>
                let ok := !requireDom || rest.all (op.argInDomain domVars)
                if ok then
                  let (body, nv') := foldAcc op acc nv rest fun acc0 nv0 =>
                    let acc1 := nv0
                    .bind acc1 (.call worker (args1 ++ [.var acc0]))
                      (.tcall worker (args2 ++ [.var acc1]))
                  some (body, nv' + 1, true)
                else none
              | none => none
            | _ => none
          else none
        | _ => none
      match doubleMatch? with
      | some res => res
      | none =>
        -- Pattern A: single tail-modulo-assoc self-call `r1 := call f args1; pre; op(es, r1)`
        let singleMatch? : Option (Code × Nat × Bool) :=
          match peelAssocChain op r1 k with
          | some (pre, es) =>
            let ok :=
              !es.isEmpty &&
                pre.all (fun (z, _) => !argsHas z args1) &&
                (!requireDom || (pre.isEmpty && es.all (op.argInDomain domVars)))
            if ok then
              let (tail, nv') := foldAcc op acc nv es fun acc' _ =>
                .tcall worker (args1 ++ [.var acc'])
              some (wrapBinds pre tail, nv', true)
            else none
          | none => none
        match singleMatch? with
        | some res => res
        | none =>
          -- Remaining non-tail self-call: invoke worker directly with identity accumulator
          let dom' := nextDomVars f op domVars r1 (.call f args1)
          let (k', nv', conv) := rewriteTail f worker arity op acc requireDom dom' nv k
          (.bind r1 (.call worker (args1 ++ [.lit (.nat op.idNat)])) k', nv', conv)
    else
      let dom' := nextDomVars f op domVars r1 (.call g1 args1)
      let (k', nv', conv) := rewriteTail f worker arity op acc requireDom dom' nv k
      (.bind r1 (.call g1 args1) k', nv', conv)
  | .bind x r k =>
    let dom' := nextDomVars f op domVars x r
    let (k', nv', conv) := rewriteTail f worker arity op acc requireDom dom' nv k
    (.bind x r k', nv', conv)

def rewriteTailAlts (f worker : FunId) (arity : Nat) (op : AssocOp) (acc : Var)
    (requireDom : Bool) (domVars : List Var) (nv : Nat) : List Alt → List Alt × Nat × Bool
  | [] => ([], nv, false)
  | .mk key b :: rest =>
    let (b', nv1, c1) := rewriteTail f worker arity op acc requireDom domVars nv b
    let (rest', nv2, c2) := rewriteTailAlts f worker arity op acc requireDom domVars nv1 rest
    (.mk key b' :: rest', nv2, c1 || c2)

def rewriteTailOpt (f worker : FunId) (arity : Nat) (op : AssocOp) (acc : Var)
    (requireDom : Bool) (domVars : List Var) (nv : Nat) : Option Code → Option Code × Nat × Bool
  | none => (none, nv, false)
  | some c =>
    let (c', nv', conv) := rewriteTail f worker arity op acc requireDom domVars nv c
    (some c', nv', conv)
end

/-! ## Candidate operator discovery -/

mutual
/-- Collect candidate `AssocOp`s appearing in a function body, preserving first-seen order. -/
def collectOps : Code → List AssocOp
  | .bind _ (.prim p _) k =>
    match AssocOp.ofPrim? p with
    | some op => op :: collectOps k
    | none => collectOps k
  | .bind _ _ k => collectOps k
  | .jp _ _ _ b k => collectOps b ++ collectOps k
  | .case _ alts d => collectOpsAlts alts ++ collectOpsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => []

def collectOpsAlts : List Alt → List AssocOp
  | [] => []
  | .mk _ b :: rest => collectOps b ++ collectOpsAlts rest

def collectOpsOpt : Option Code → List AssocOp
  | none => []
  | some c => collectOps c
end

/-- Deduplicate a list of `AssocOp`s while preserving first-seen order. -/
def dedupOps : List AssocOp → List AssocOp
  | [] => []
  | op :: rest =>
    let r := dedupOps rest
    if r.contains op then r else op :: r

/-- Find a structurally decreasing parameter index `decIdx` for `(f, fd)`. -/
def findDecIdx (f : FunId) (fd : Fun) : Option Nat :=
  let rec go : Nat → List (Var × Fir.Rep) → Option Nat
    | _, [] => none
    | idx, (p, _) :: rest =>
      if checkDecSafe f fd.params.length idx [p] [] fd.body then some idx
      else go (idx + 1) rest
  go 0 fd.params

/-- Synthesize a fresh `Key.GKey` for `fd`'s accumulator worker that does not
collide with any existing key in `Q`. -/
def freshWorkerKey (Q : Program) (k : Key.GKey) (arity : Nat) : Key.GKey :=
  let existing := Q.funList.map (·.2.key)
  let rec go (fuel extra : Nat) : Key.GKey :=
    let cand := Key.GKey.worker k (List.replicate (arity + 1 + extra) true)
    if !existing.contains cand then cand
    else match fuel with
      | 0 => cand
      | fuel' + 1 => go fuel' (extra + 1)
  go (existing.length + 1) 0

/-- Base variable ID strictly greater than all variables in `fd` and at least `fd.vars`. -/
def workerBase (fd : Fun) : Nat :=
  max fd.vars (freshBase fd)

/-- Build the accumulator worker `Fun` for `spec` from `fd`. -/
def makeWorker (spec : Spec) (fd : Fun) : Fun :=
  let base := workerBase fd
  let acc := base
  let requireDom := match spec.mode with | .domSafe => true | .decSafe _ => false
  let (body', nvFinal, _) :=
    rewriteTail spec.orig spec.worker fd.params.length spec.op acc requireDom [] (base + 1) fd.body
  { key := spec.workerKey
    params := fd.params ++ [(acc, .tobj)]
    body := body'
    result := fd.result
    contracts := if fd.contracts.isEmpty then [] else fd.contracts ++ [.many]
    letContracts := []
    vars := nvFinal
    joins := fd.joins }

/-- Build the wrapper `Fun` replacing `spec.orig`: tail-calls `spec.worker` with
`spec.op.idNat` as the initial accumulator. -/
def makeWrapper (spec : Spec) (fd : Fun) : Fun :=
  { fd with
    body := .tcall spec.worker (fd.params.map (fun (x, _) => .var x) ++ [.lit (.nat spec.op.idNat)])
    letContracts := []
    joins := 0 }

/-- Complete decidable validity predicate for applying `spec` to `Q`. -/
def specOk (Q : Program) (spec : Spec) : Bool :=
  spec.orig < Q.size &&
  spec.worker == Q.size &&
  (Q.fun? spec.worker).isNone &&
  !(Q.funList.map (·.2.key)).contains spec.workerKey &&
  match Q.fun? spec.orig with
  | some fd =>
    fd.params.length ≤ 10 &&
    fd.params.all (·.2 == .tobj) &&
    allDistinct (fd.params.map (·.1)) &&
    !funHasWrittenContracts fd &&
    checkReturnsInDomain spec.orig fd.params.length spec.op [] fd.body &&
    (match spec.mode with
     | .domSafe =>
       let base := workerBase fd
       (rewriteTail spec.orig spec.worker fd.params.length spec.op base true [] (base + 1) fd.body).2.2
     | .decSafe decIdx =>
       match fd.params[decIdx]? with
       | some (p, _) =>
         checkDecSafe spec.orig fd.params.length decIdx [p] [] fd.body &&
           let base := workerBase fd
           (rewriteTail spec.orig spec.worker fd.params.length spec.op base false [] (base + 1) fd.body).2.2
       | none => false)
  | none => false

/-- Discover an eligible tail-modulo-associative `Spec` for function `f` in `Q`.
Prefers `SafetyMode.domSafe` when it converts at least one call, falling back to
`SafetyMode.decSafe` when `f` is trap-free and structurally decreasing. -/
def findSpec (Q : Program) (f : FunId) : Option Spec :=
  match Q.fun? f with
  | none => none
  | some fd =>
    let ops := dedupOps (collectOps fd.body)
    let wKey := freshWorkerKey Q fd.key fd.params.length
    let decIdx? := findDecIdx f fd
    ops.findSome? fun op =>
      let domCand : Spec := { orig := f, op, worker := Q.size, workerKey := wKey, mode := .domSafe }
      if specOk Q domCand then some domCand
      else match decIdx? with
        | some decIdx =>
          let decCand : Spec :=
            { orig := f, op, worker := Q.size, workerKey := wKey, mode := .decSafe decIdx }
          if specOk Q decCand then some decCand else none
        | none => none

/-- Apply a single validated `Spec` to `Q`: replace `spec.orig` with its
accumulator wrapper and append `spec.worker` at `Q.size`. -/
def applySpec (Q : Program) (spec : Spec) : Program :=
  match Q.fun? spec.orig with
  | none => Q
  | some fd =>
    let funs1 := Q.funs.insert spec.orig (makeWrapper spec fd)
    let funs2 := funs1.insert spec.worker (makeWorker spec fd)
    { Q with funs := funs2, size := Q.size + 1 }

/-- Try to convert function `f` in `Q`, leaving `Q` unchanged if ineligible. -/
def stepOne (Q : Program) (f : FunId) : Program :=
  match findSpec Q f with
  | some spec => if specOk Q spec then applySpec Q spec else Q
  | none => Q

/-- Run certified tail-modulo-associative conversion across every function `0 .. P.size - 1`. -/
def run (P : Program) : Program :=
  (List.range P.size).foldl stepOne P

end IxCC.Own.Plain.TailAssoc
