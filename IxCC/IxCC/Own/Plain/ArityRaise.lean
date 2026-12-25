import IxCC.Fir.Semantics
import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.CafHoist

/-! # Certified Worker/Wrapper Arity Raising for Record Parameters (`IxCC.Own.Plain.ArityRaise`)

A pure, deterministic `Fir.Program → Fir.Program` worker/wrapper pass that flattens
non-escaping single-constructor record/struct parameters (`2 ≤ arity ≤ 4`, `tag = 0`)
into direct scalar/object parameters:

* For any function `f` (exported or internal, without written non-default surface contracts)
  taking a non-escaping record parameter `p` at index `idx` constructed with `c`:
  - Emits an arity-raised worker `f_flat` whose parameter list replaces `p` with `c.arity`
    fresh field parameters `u_0, ..., u_{a-1}` (key `.spec fd.key (raiseSpecArgs ...)`).
  - Inside `f_flat`, eliminates all `.proj p c.key j` via alias substitution `x ↦ u_j`,
    eliminates single-constructor `.case p [.mk c.key _] none`, and rewrites direct self-calls
    passing `p` at `idx` to pass `u_0, ..., u_{a-1}` directly to `f_flat` — with zero `.ctor c`
    allocations inside the worker.
  - Rewrites direct call sites (`call f` / `tcall f`) passing a locally constructed
    `z := .ctor c es` to call `f_flat` with `es` spliced in at `idx`, and drops dead
    `z := .ctor c es` bindings.
  - When `f` is entry-strict in all fields of `(p, c)` (`entryStrictLast`), replaces `f`'s body
    with a thin wrapper projecting `u_0 .. u_{a-1}` from `p` and tail-calling `f_flat` for any
    remaining external/indirect callers.

Running two rounds (`run P := step (step P)`) flattens both two-record parameter functions and
two-level nested records. Semantic preservation (`run_sim : Sim Eq id`, `run_refines : Sem.Refines`,
`run_size_le`, `run_exports`, `run_ctors`, `run_known`) is proved in
`IxCC.Own.Plain.Proof.ArityRaise`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ArityRaise

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Fun Program CtorInfo)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt)
open IxCC.Own.Plain.CafHoist (freshBase maxCodeVar)

/-! ## Helper utilities -/

/-- Replace element at index `idx` in `xs` with `repl`. -/
def replaceAt {α : Type} : Nat → List α → List α → List α
  | _, _, [] => []
  | 0, repl, _ :: rest => repl ++ rest
  | n + 1, repl, x :: rest => x :: replaceAt n repl rest

/-- Fresh field parameter arguments `[.var base, ..., .var (base + arity - 1)]`. -/
def fieldArgs (base arity : Nat) : List Arg :=
  (List.range arity).map fun j => .var (base + j)

/-- Substitute variable aliases in an `Arg`. -/
def substArg (al : Src.NatMap Nat) : Arg → Arg
  | .var x => .var (al.getD x x)
  | a => a

def substArgs (al : Src.NatMap Nat) (as : List Arg) : List Arg :=
  as.map (substArg al)

def substRhs (al : Src.NatMap Nat) : Rhs → Rhs
  | .arg a => .arg (substArg al a)
  | .ctor c as => .ctor c (substArgs al as)
  | .proj x ck i => .proj (al.getD x x) ck i
  | .prim op as => .prim op (substArgs al as)
  | .call f as => .call f (substArgs al as)

def eraseAll {α : Type} (m : Src.NatMap α) : List Nat → Src.NatMap α
  | [] => m
  | x :: xs => eraseAll (m.erase x) xs

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

mutual
/-- Whether variable `v` is never bound (by `bind` or `jp` params) anywhere in `c`. -/
def varNotBound (v : Nat) : Code → Bool
  | .bind x _ k => (x != v) && varNotBound v k
  | .jp _ ps _ b k => !ps.contains v && varNotBound v b && varNotBound v k
  | .case _ alts d => varNotBoundAlts v alts && varNotBoundOpt v d
  | .jmp .. | .ret _ | .tcall .. | .trap => true

def varNotBoundAlts (v : Nat) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => varNotBound v b && varNotBoundAlts v rest

def varNotBoundOpt (v : Nat) : Option Code → Bool
  | none => true
  | some c => varNotBound v c
end

/-! ## Non-escaping record parameter analysis -/

/-- Whether an argument list `as` passed to callee `g` avoids escaping `p`:
if `g == orig`, `p` may appear only at argument index `idx` (as `.var p`), and nowhere else;
if `g ≠ orig`, `p` may not appear anywhere in `as`. -/
def callArgsNonEscaping (orig idx p : Nat) (g : FunId) (as : List Arg) : Bool :=
  if g == orig then
    (as.zipIdx).all fun (a, i) => if i == idx then true else !argHas p a
  else
    !argsHas p as

mutual
/-- Whether parameter `p` of function `orig` (at index `idx`) is strictly non-escaping as a
single-constructor record `(ck, arity)` throughout `code`:
* `.proj y ck' j`: if `y == p`, must have `ck' == ck && j < arity`;
* `.call g as` / `.tcall g as`: `p` may appear only at index `idx` of a direct self-call (`g == orig`);
* `.case s alts d`: if `s == p`, must be a single-constructor match `[.mk ck _]` with `d = none`;
* all other RHS forms, `.jmp`, and `.ret`: `p` must not appear. -/
def nonEscaping (orig idx p : Nat) (ck : Key.CtorKey) (arity : Nat) : Code → Bool
  | .bind x (.proj y ck' j) k =>
    (if y == p then ck' == ck && j < arity else true) &&
    (if x == p then true else nonEscaping orig idx p ck arity k)
  | .bind x (.call g as) k =>
    callArgsNonEscaping orig idx p g as &&
    (if x == p then true else nonEscaping orig idx p ck arity k)
  | .bind x r k =>
    !rhsHas p r && (if x == p then true else nonEscaping orig idx p ck arity k)
  | .jp _ ps _ b k =>
    (if ps.contains p then true else nonEscaping orig idx p ck arity b) &&
    nonEscaping orig idx p ck arity k
  | .jmp _ as => !argsHas p as
  | .case s alts d =>
    let scrOk :=
      if s == p then
        match alts, d with
        | [.mk k' _], none => k' == ck
        | _, _ => false
      else true
    scrOk && nonEscapingAlts orig idx p ck arity alts && nonEscapingOpt orig idx p ck arity d
  | .ret a => !argHas p a
  | .tcall g as => callArgsNonEscaping orig idx p g as
  | .trap => true

def nonEscapingAlts (orig idx p : Nat) (ck : Key.CtorKey) (arity : Nat) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    nonEscaping orig idx p ck arity b && nonEscapingAlts orig idx p ck arity rest

def nonEscapingOpt (orig idx p : Nat) (ck : Key.CtorKey) (arity : Nat) : Option Code → Bool
  | none => true
  | some c => nonEscaping orig idx p ck arity c
end

/-- Whether `code` unconditionally projects field index `≥ arity - 1` of `p` with key `ck`
along a straight-line prefix of `.proj` bindings (optionally inside a single-alt
`.case p [.mk ck _] none`). Because `evalRhs` on `.proj` can only return `.ok` or `.stuck`,
any argument `p` that is not a `.ctor` with key `ck` and at least `arity` fields makes
`code` evaluate immediately to `.stuck`. -/
def entryStrictLast (p : Nat) (ck : Key.CtorKey) (arity : Nat) : Code → Bool
  | .bind x (.proj y ck' j) k =>
    if y == p && ck' == ck && arity - 1 ≤ j then true
    else if x != p then entryStrictLast p ck arity k
    else false
  | .case s [.mk key body] none =>
    s == p && key == ck && entryStrictLast p ck arity body
  | _ => false

/-! ## Worker body flattening (`raiseWorkerBody`) and thin wrapper (`makeWrapper`) -/

mutual
/-- Rewrite `orig`'s body into `worker`'s body by eliminating all projections and single-ctor
`case` matches on non-escaping parameter `p` (replaced by fresh field parameters
`base .. base + c.arity - 1`), and redirecting direct self-calls passing `p` at `idx` to `worker`. -/
def raiseWorkerBody (orig worker idx p : Nat) (c : CtorInfo) (base : Nat)
    (al : Src.NatMap Nat) : Code → Code
  | .bind x (.proj y ck j) k =>
    let y' := al.getD y y
    if y' == p && ck == c.key && j < c.arity then
      raiseWorkerBody orig worker idx p c base (al.insert x (base + j)) k
    else
      .bind x (.proj y' ck j) (raiseWorkerBody orig worker idx p c base (al.erase x) k)
  | .bind x (.call g as) k =>
    let as' := substArgs al as
    let rhs' :=
      if g == orig && as'[idx]? == some (.var p) then
        .call worker (replaceAt idx (fieldArgs base c.arity) as')
      else
        .call g as'
    .bind x rhs' (raiseWorkerBody orig worker idx p c base (al.erase x) k)
  | .bind x r k =>
    .bind x (substRhs al r) (raiseWorkerBody orig worker idx p c base (al.erase x) k)
  | .jp j ps isRec b k =>
    .jp j ps isRec
      (raiseWorkerBody orig worker idx p c base (eraseAll al ps) b)
      (raiseWorkerBody orig worker idx p c base al k)
  | .jmp j as => .jmp j (substArgs al as)
  | .case x alts d =>
    let x' := al.getD x x
    if x' == p then
      match alts with
      | [.mk key body] =>
        if key == c.key then raiseWorkerBody orig worker idx p c base al body
        else .trap
      | _ => .trap
    else
      .case x'
        (raiseWorkerAlts orig worker idx p c base al alts)
        (raiseWorkerOpt orig worker idx p c base al d)
  | .ret a => .ret (substArg al a)
  | .tcall g as =>
    let as' := substArgs al as
    if g == orig && as'[idx]? == some (.var p) then
      .tcall worker (replaceAt idx (fieldArgs base c.arity) as')
    else
      .tcall g as'
  | .trap => .trap

def raiseWorkerAlts (orig worker idx p : Nat) (c : CtorInfo) (base : Nat)
    (al : Src.NatMap Nat) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest =>
    .mk key (raiseWorkerBody orig worker idx p c base al b) ::
      raiseWorkerAlts orig worker idx p c base al rest

def raiseWorkerOpt (orig worker idx p : Nat) (c : CtorInfo) (base : Nat)
    (al : Src.NatMap Nat) : Option Code → Option Code
  | none => none
  | some c' => some (raiseWorkerBody orig worker idx p c base al c')
end

/-- Specification of one arity-raised worker. -/
structure Spec where
  orig : FunId
  idx : Nat
  ctor : CtorInfo
  worker : FunId
  wrapOrig : Bool
  deriving DecidableEq, Repr

/-- Lookup a spec by original function ID. -/
def findSpec (specs : List Spec) (g : FunId) : Option Spec :=
  specs.find? (·.orig == g)

/-- Specialisation `ArgKey` list describing `makeWorker`'s parameter layout (preserving
`DefAsserts.gkeyOrigin?`, `srcKeyResult`, and index-aligned `srcKeyContracts`). -/
def raiseSpecArgs (n idx : Nat) (ck : Key.CtorKey) (arity : Nat) : List Key.ArgKey :=
  (List.range n).map fun i =>
    if i < idx then .hole i
    else if i == idx then .con ck ((List.range arity).map fun j => .hole (idx + j))
    else .hole (i + arity - 1)

/-- Build the arity-raised worker `Fun` for a `Spec`. -/
def makeWorker (s : Spec) (fd : Fun) : Fun :=
  let base := freshBase fd
  let p := (fd.params[s.idx]?).map (·.1) |>.getD 0
  let extraParams := (List.range s.ctor.arity).map fun j => (base + j, Fir.Rep.tobj)
  let extraContracts := List.replicate s.ctor.arity Ixon.V3.BinderMode.many
  { fd with
    key := .spec fd.key (raiseSpecArgs fd.params.length s.idx s.ctor.key s.ctor.arity)
    params := replaceAt s.idx extraParams fd.params
    contracts := replaceAt s.idx extraContracts fd.contracts
    body := raiseWorkerBody s.orig s.worker s.idx p s.ctor base .leaf fd.body
    vars := base + s.ctor.arity }

/-- Emit `base + j := .proj p ck j` for `j = off .. off + count - 1`, then `tail`. -/
def mkProjChain (p : Nat) (ck : Key.CtorKey) (base : Nat) : Nat → Nat → Code → Code
  | _, 0, tail => tail
  | j, n + 1, tail => .bind (base + j) (.proj p ck j) (mkProjChain p ck base (j + 1) n tail)

/-- Build the thin wrapper replacing `s.orig` when `s.wrapOrig = true`: projects `c.arity` fields
from `p` into fresh registers `base .. base + c.arity - 1` and tail-calls `s.worker`. -/
def makeWrapper (s : Spec) (fd : Fun) : Fun :=
  let base := freshBase fd
  let p := (fd.params[s.idx]?).map (·.1) |>.getD 0
  let origArgs : List Arg := fd.params.map fun (v, _) => .var v
  let callArgs : List Arg := replaceAt s.idx (fieldArgs base s.ctor.arity) origArgs
  let body := mkProjChain p s.ctor.key base 0 s.ctor.arity (.tcall s.worker callArgs)
  { fd with body, vars := base + s.ctor.arity }

/-! ## Call-site rewriting and dead constructor elimination (`rewriteCalls`) -/

def killKnown (x : Nat) (known : List (Nat × CtorInfo × List Arg)) :
    List (Nat × CtorInfo × List Arg) :=
  known.filter fun (z, _, es) => z != x && !argsHas x es

def killKnownAll (xs : List Nat) (known : List (Nat × CtorInfo × List Arg)) :
    List (Nat × CtorInfo × List Arg) :=
  xs.foldl (fun acc x => killKnown x acc) known

def lookupKnown (z : Nat) : List (Nat × CtorInfo × List Arg) → Option (CtorInfo × List Arg)
  | [] => none
  | (w, c, es) :: rest => if w == z then some (c, es) else lookupKnown z rest

/-- Rewrite `(g, as)` to `(s.worker, replaceAt s.idx es as)` when `as[s.idx]` is a locally
constructed record whose constructor key and arity match `s.ctor`. -/
def tryRewriteCall (specs : List Spec) (known : List (Nat × CtorInfo × List Arg))
    (g : FunId) (as : List Arg) : FunId × List Arg :=
  match findSpec specs g with
  | none => (g, as)
  | some s =>
    match as[s.idx]? with
    | some (.var z) =>
      match lookupKnown z known with
      | some (c', es) =>
        if c'.key == s.ctor.key && es.length == s.ctor.arity then
          (s.worker, replaceAt s.idx es as)
        else (g, as)
      | none => (g, as)
    | _ => (g, as)

mutual
/-- Rewrite direct call sites to `specs` passing locally constructed records, and drop any
`z := .ctor c es` binding that becomes dead. -/
def rewriteCalls (specs : List Spec) (known : List (Nat × CtorInfo × List Arg)) : Code → Code
  | .bind x (.ctor c es) k =>
    let known' := killKnown x known
    let known'' := if es.length == c.arity && !argsHas x es then (x, c, es) :: known' else known'
    let k' := rewriteCalls specs known'' k
    if es.length == c.arity && !freeInCode x k' then
      k'
    else
      .bind x (.ctor c es) k'
  | .bind x (.call g as) k =>
    let (g', as') := tryRewriteCall specs known g as
    .bind x (.call g' as') (rewriteCalls specs (killKnown x known) k)
  | .bind x r k =>
    .bind x r (rewriteCalls specs (killKnown x known) k)
  | .jp j ps isRec b k =>
    .jp j ps isRec (rewriteCalls specs (killKnownAll ps known) b) (rewriteCalls specs known k)
  | .jmp j as => .jmp j as
  | .case x alts d =>
    .case x (rewriteCallsAlts specs known alts) (rewriteCallsOpt specs known d)
  | .ret a => .ret a
  | .tcall g as =>
    let (g', as') := tryRewriteCall specs known g as
    .tcall g' as'
  | .trap => .trap

def rewriteCallsAlts (specs : List Spec) (known : List (Nat × CtorInfo × List Arg)) :
    List Alt → List Alt
  | [] => []
  | .mk key b :: rest =>
    .mk key (rewriteCalls specs known b) :: rewriteCallsAlts specs known rest

def rewriteCallsOpt (specs : List Spec) (known : List (Nat × CtorInfo × List Arg)) :
    Option Code → Option Code
  | none => none
  | some c => some (rewriteCalls specs known c)
end

/-! ## Candidate discovery and checked single-step transformation -/

mutual
/-- Collect all constructor keys projected from variable `p` in `c`. -/
def projKeysOf (p : Nat) : Code → List Key.CtorKey
  | .bind _ (.proj y ck _) k => if y == p then ck :: projKeysOf p k else projKeysOf p k
  | .bind _ _ k => projKeysOf p k
  | .jp _ _ _ b k => projKeysOf p b ++ projKeysOf p k
  | .case _ alts d => projKeysOfAlts p alts ++ projKeysOfOpt p d
  | .jmp .. | .ret _ | .tcall .. | .trap => []

def projKeysOfAlts (p : Nat) : List Alt → List Key.CtorKey
  | [] => []
  | .mk _ b :: rest => projKeysOf p b ++ projKeysOfAlts p rest

def projKeysOfOpt (p : Nat) : Option Code → List Key.CtorKey
  | none => []
  | some c => projKeysOf p c
end

mutual
/-- Collect `(callee, idx, ck, arity)` tuples where a call site passes a locally constructed
record `z := .ctor ci es` (`es.length = ci.arity`) at argument position `idx`. -/
def collectCtorCalls (known : List (Nat × Key.CtorKey × Nat)) :
    Code → List (FunId × Nat × Key.CtorKey × Nat)
  | .bind x (.ctor ci es) k =>
    let known' := known.filter fun (z, _, _) => z != x
    let known'' :=
      if es.length == ci.arity && !argsHas x es then (x, ci.key, ci.arity) :: known' else known'
    collectCtorCalls known'' k
  | .bind x (.call g as) k =>
    let hits := (as.zipIdx).filterMap fun (a, idx) =>
      match a with
      | .var z => (known.find? (·.1 == z)).map fun (_, ck, ar) => (g, idx, ck, ar)
      | _ => none
    hits ++ collectCtorCalls (known.filter fun (z, _, _) => z != x) k
  | .bind x _ k => collectCtorCalls (known.filter fun (z, _, _) => z != x) k
  | .jp _ ps _ b k =>
    let knownB := known.filter fun (z, _, _) => !ps.contains z
    collectCtorCalls knownB b ++ collectCtorCalls known k
  | .case _ alts d => collectCtorCallsAlts known alts ++ collectCtorCallsOpt known d
  | .tcall g as =>
    (as.zipIdx).filterMap fun (a, idx) =>
      match a with
      | .var z => (known.find? (·.1 == z)).map fun (_, ck, ar) => (g, idx, ck, ar)
      | _ => none
  | .jmp .. | .ret _ | .trap => []

def collectCtorCallsAlts (known : List (Nat × Key.CtorKey × Nat)) :
    List Alt → List (FunId × Nat × Key.CtorKey × Nat)
  | [] => []
  | .mk _ b :: rest => collectCtorCalls known b ++ collectCtorCallsAlts known rest

def collectCtorCallsOpt (known : List (Nat × Key.CtorKey × Nat)) :
    Option Code → List (FunId × Nat × Key.CtorKey × Nat)
  | none => []
  | some c => collectCtorCalls known c
end

/-- Valid single-constructor record/struct predicate (`1 ≤ arity ≤ 16`, `tag = 0`, not array,
`Nat`, or `Bool`). -/
def validRecordCtor (P : Program) (c : CtorInfo) : Bool :=
  1 ≤ c.arity && c.arity ≤ 16 && c.tag == 0 && c.key != .arr &&
  P.known.natZero != some c.key && P.known.natSucc != some c.key &&
  P.known.boolFalse != some c.key && P.known.boolTrue != some c.key

/-- Whether `fd` carries any non-default surface contract (`contracts`, `result`, or `letContracts`). -/
def funHasWrittenContracts (fd : Fun) : Bool :=
  fd.contracts.any (!·.isDefault) || !fd.result.isDefault || !fd.letContracts.isEmpty

/-- Find the first arity-raising candidate `(idx, c, wrapOrig)` for function `(f, fd)`:
parameter `p` at `idx` is projected as record `c` (`validRecordCtor`), strictly non-escaping
(`nonEscaping`), never rebound (`varNotBound`), unique in `fd.params`, and at least one call
site in `P` passes a locally constructed `c` at `(f, idx)`. -/
def findCandidate (P : Program) (allCtorCalls : List (FunId × Nat × Key.CtorKey × Nat))
    (f : FunId) (fd : Fun) : Option (Nat × CtorInfo × Bool) :=
  if fd.params.length > 24 || funHasWrittenContracts fd || !allDistinct (fd.params.map (·.1)) then none
  else
    let rec go : Nat → List (Var × Fir.Rep) → Option (Nat × CtorInfo × Bool)
      | _, [] => none
      | idx, (p, _) :: rest =>
        if varNotBound p fd.body && (fd.params.map (·.1)).count p == 1 then
          let keys := projKeysOf p fd.body
          let hit := keys.findSome? fun ck =>
            match CtorInfo.ofKey P.ctors ck with
            | some c =>
              let hasCaller := allCtorCalls.any fun (g, i, ck', ar') =>
                g == f && i == idx && ck' == c.key && ar' == c.arity
              if validRecordCtor P c &&
                 fd.params.length + c.arity ≤ 40 &&
                 nonEscaping f idx p c.key c.arity fd.body &&
                 hasCaller then
                some (idx, c, entryStrictLast p c.key c.arity fd.body)
              else none
            | none => none
          match hit with
          | some res => some res
          | none => go (idx + 1) rest
        else go (idx + 1) rest
    go 0 fd.params

/-- Discover all arity-raising specs for one pass over `P`, assigning fresh worker IDs
starting at `P.size`. -/
def discoverSpecs (P : Program) : List Spec :=
  let allCtorCalls : List (FunId × Nat × Key.CtorKey × Nat) :=
    (List.range P.size).flatMap fun g =>
      match P.fun? g with
      | some fd => collectCtorCalls [] fd.body
      | none => []
  let rec go : List FunId → Nat → List Spec
    | [], _ => []
    | f :: rest, nextId =>
      match P.fun? f with
      | some fd =>
        match findCandidate P allCtorCalls f fd with
        | some (idx, c, wrapOrig) =>
          { orig := f, idx, ctor := c, worker := nextId, wrapOrig } :: go rest (nextId + 1)
        | none => go rest nextId
      | none => go rest nextId
  go (List.range P.size) P.size

/-- Fail-closed decidable validator for a batch of arity-raising `Spec`s. -/
def specsOk (P : Program) (specs : List Spec) : Bool :=
  !specs.isEmpty &&
  specs.all (fun s =>
    s.orig < P.size &&
    P.size ≤ s.worker &&
    s.worker < P.size + specs.length &&
    (P.fun? s.worker).isNone &&
    validRecordCtor P s.ctor &&
    match P.fun? s.orig with
    | some fd =>
      s.idx < fd.params.length &&
      allDistinct (fd.params.map (·.1)) &&
      match fd.params[s.idx]? with
      | some (p, _) =>
        varNotBound p fd.body &&
        (fd.params.map (·.1)).count p == 1 &&
        nonEscaping s.orig s.idx p s.ctor.key s.ctor.arity fd.body &&
        (!s.wrapOrig || entryStrictLast p s.ctor.key s.ctor.arity fd.body)
      | none => false
    | none => false) &&
  allDistinct (specs.map (·.worker)) &&
  allDistinct (specs.map (·.orig))

/-- Micro-step 1: insert arity-raised workers at `s.worker` (`P.size .. P.size + specs.length - 1`),
leaving all original functions untouched. -/
def addWorkers (P : Program) (specs : List Spec) : Program :=
  let funs' := specs.foldl (fun m s =>
    match P.fun? s.orig with
    | some fd => m.insert s.worker (makeWorker s fd)
    | none => m) P.funs
  { P with funs := funs', size := P.size + specs.length }

/-- Micro-step 2: rewrite direct call sites passing locally constructed records to `s.worker`
and drop dead constructor bindings across every function. -/
def rewriteProgram (Q : Program) (specs : List Spec) : Program :=
  { Q with funs := Q.funs.map fun fd => { fd with body := rewriteCalls specs [] fd.body } }

/-- Micro-step 3: replace each entry-strict original function (`s.wrapOrig = true`) with a
thin wrapper projecting fields from `p` and tail-calling `s.worker`. -/
def wrapStrictProgram (Q : Program) (specs : List Spec) : Program :=
  let funs' := specs.foldl (fun m s =>
    if s.wrapOrig then
      match Q.fun? s.orig with
      | some fd => m.insert s.orig (makeWrapper s fd)
      | none => m
    else m) Q.funs
  { Q with funs := funs' }

/-- Apply a checked batch of arity-raising specs. -/
def applySpecs (P : Program) (specs : List Spec) : Program :=
  wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs

/-- One certified arity-raising pass over `P`. -/
def step (P : Program) : Program :=
  let specs := discoverSpecs P
  if specsOk P specs then applySpecs P specs else P

/-- Two-round certified arity-raising pass (flattens multi-record and 2-level nested records). -/
def run (P : Program) : Program :=
  step (step P)

end IxCC.Own.Plain.ArityRaise
