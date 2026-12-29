import IxCC.Fir.Semantics
import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.CafHoist
import IxCC.Own.Plain.Par

/-! # Certified Loop-Carried Product Unboxing (`IxCC.Own.Plain.UnboxProd`)

A pure, deterministic `Fir.Program → Fir.Program` worker-wrapper pass run after
`Own.Plain.CafHoist.run`:

For a self-recursive non-exported function `f` whose parameter `p` (at index `idx`)
is projected via a small constructor `c` (`1 ≤ c.arity ≤ 4`, e.g. `Prod`), creates a
fresh worker function `wf` taking `c`'s fields directly as scalar/object parameters
`u_0, ..., u_{a-1}`:
* Projections `x := p.c.j` inside `wf` are eliminated via alias substitution `x ↦ u_j`
  (zero copies, enabling a second pass to immediately unbox nested `Prod a (Prod b c)`).
* Any non-projection use of `p` (such as returning `p` on loop exit) materializes
  `p := ctor c [u_0, ..., u_{a-1}]` lazily on that path only.
* Call sites (`call f as` and recursive `tcall f as`) passing a locally constructed
  `z := ctor c es` are rewritten to `call wf` / `tcall wf` passing `es` directly, and
  dead `z := ctor c es` bindings are dropped.

Running two iterations (`run P := step (step P)`) completely unboxes 2-level nested
`Prod` loop state (e.g. `fannkuch` `reversePrefix` `Prod a (Prod lo hi)` and
`array-qsort` `mkArray` `Prod arr seed`), eliminating millions of per-iteration heap
allocations and unlocking in-place unique array mutation.

Semantic preservation (`UnboxProd.run_sim : Sim Eq id ...`, `run_size_le`,
`run_exports`, `run_ctors`, `run_known`) is proved in `IxCC.Own.Plain.Proof.UnboxProd`
with zero `sorry` and zero new axioms. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UnboxProd

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Fun Program CtorInfo)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt)
open IxCC.Own.Plain.CafHoist (freshBase maxCodeVar mapWithKeyAux)

/-! ## Helper utilities -/

/-- Replace element at index `idx` in `xs` with `repl`. -/
def replaceAt {α : Type} : Nat → List α → List α → List α
  | _, _, [] => []
  | 0, repl, _ :: rest => repl ++ rest
  | n + 1, repl, x :: rest => x :: replaceAt n repl rest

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

mutual
/-- Whether `p` has a non-projection, non-matching-`case` use in `code` that requires
materializing `p := ctor c [u_0..]` rather than unpacking projections lazily. -/
def needsMaterialize (p : Nat) (ck : Key.CtorKey) : Code → Bool
  | .bind x (.proj y ck' _) k =>
    (y == p && ck' != ck) || (x != p && needsMaterialize p ck k)
  | .bind x r k => rhsHas p r || (x != p && needsMaterialize p ck k)
  | .jp _ ps _ b k => (!ps.contains p && needsMaterialize p ck b) || needsMaterialize p ck k
  | .jmp _ as | .tcall _ as => argsHas p as
  | .case s alts d =>
    (s == p && !alts.any (fun a => a.key == ck)) ||
      needsMaterializeAlts p ck alts || needsMaterializeOpt p ck d
  | .ret a => argHas p a
  | .trap => false

def needsMaterializeAlts (p : Nat) (ck : Key.CtorKey) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => needsMaterialize p ck b || needsMaterializeAlts p ck rest

def needsMaterializeOpt (p : Nat) (ck : Key.CtorKey) : Option Code → Bool
  | none => false
  | some c => needsMaterialize p ck c
end

/-- Fresh constructor arguments `[.var base, ..., .var (base + arity - 1)]`. -/
def fieldArgs (base arity : Nat) : List Arg :=
  (List.range arity).map fun j => .var (base + j)

/-! ## Worker body unpacking (`unpackCode`) -/

mutual
/-- Unpack parameter `p` (represented by fresh vars `base .. base + c.arity - 1`) in a
function body. While `pBound = false`, projections `x := p.c.j` are dropped and recorded
as aliases `x ↦ base + j`; any other use of `p` materializes `p := ctor c [u_0..]` once
and switches to `pBound = true`. -/
def unpackCode (p : Nat) (c : CtorInfo) (base : Nat)
    (al : Src.NatMap Nat) (pBound : Bool) (code : Code) : Code :=
  match code with
  | .bind x (.proj y ck j) k =>
    if !pBound && y == p && ck == c.key && j < c.arity then
      unpackCode p c base (al.insert x (base + j)) false k
    else
      let r' := substRhs al (.proj y ck j)
      if !pBound && rhsHas p r' then
        .bind p (.ctor c (fieldArgs base c.arity))
          (.bind x r' (unpackCode p c base (al.erase x) true k))
      else
        .bind x r' (unpackCode p c base (al.erase x) pBound k)
  | .bind x r k =>
    let r' := substRhs al r
    if !pBound && rhsHas p r' then
      .bind p (.ctor c (fieldArgs base c.arity))
        (.bind x r' (unpackCode p c base (al.erase x) true k))
    else
      .bind x r' (unpackCode p c base (al.erase x) pBound k)
  | .jp j ps rec b k =>
    let alB := eraseAll al ps
    if !pBound && needsMaterialize p c.key b then
      .bind p (.ctor c (fieldArgs base c.arity))
        (.jp j ps rec (unpackCode p c base alB true b) (unpackCode p c base al true k))
    else
      .jp j ps rec (unpackCode p c base alB pBound b) (unpackCode p c base al pBound k)
  | .jmp j as =>
    let as' := substArgs al as
    if !pBound && argsHas p as' then
      .bind p (.ctor c (fieldArgs base c.arity)) (.jmp j as')
    else
      .jmp j as'
  | .case x alts d =>
    let x' := al.getD x x
    if !pBound && x' == p then
      unpackCaseP p c base al alts d
    else
      .case x' (unpackAlts p c base al pBound alts) (unpackOpt p c base al pBound d)
  | .ret a =>
    let a' := substArg al a
    if !pBound && argHas p a' then
      .bind p (.ctor c (fieldArgs base c.arity)) (.ret a')
    else
      .ret a'
  | .tcall g as =>
    let as' := substArgs al as
    if !pBound && argsHas p as' then
      .bind p (.ctor c (fieldArgs base c.arity)) (.tcall g as')
    else
      .tcall g as'
  | .trap => .trap
termination_by sizeOf code

def unpackCaseP (p : Nat) (c : CtorInfo) (base : Nat) (al : Src.NatMap Nat)
    (alts : List Alt) (d : Option Code) : Code :=
  match alts, d with
  | [], some arm => unpackCode p c base al false arm
  | [], none => .trap
  | .mk key b :: rest, d =>
    if key = c.key then unpackCode p c base al false b
    else unpackCaseP p c base al rest d
termination_by sizeOf alts + sizeOf d

def unpackAlts (p : Nat) (c : CtorInfo) (base : Nat)
    (al : Src.NatMap Nat) (pBound : Bool) (alts : List Alt) : List Alt :=
  match alts with
  | [] => []
  | .mk key b :: rest =>
    .mk key (unpackCode p c base al pBound b) :: unpackAlts p c base al pBound rest
termination_by sizeOf alts

def unpackOpt (p : Nat) (c : CtorInfo) (base : Nat)
    (al : Src.NatMap Nat) (pBound : Bool) (opt : Option Code) : Option Code :=
  match opt with
  | none => none
  | some c' => some (unpackCode p c base al pBound c')
termination_by sizeOf opt
end

/-! ## Call-site rewriting and dead constructor elimination (`rewriteCalls`) -/

/-- Specification of one unboxed worker: calling `orig` with `ctor c es` at argument
index `idx` can be replaced by calling `worker` with `es` spliced in at `idx`. -/
structure Spec where
  orig : FunId
  idx : Nat
  ctor : CtorInfo
  worker : FunId
  deriving DecidableEq, Repr

/-- Lookup a spec by original function ID. -/
def findSpec (specs : List Spec) (g : FunId) : Option Spec :=
  specs.find? (·.orig == g)

/-- Drop all `known` entries whose key or RHS args mention variable `x`. -/
def killKnown (x : Nat) (known : List (Nat × CtorInfo × List Arg)) :
    List (Nat × CtorInfo × List Arg) :=
  known.filter fun (z, _, es) => z != x && !argsHas x es

def killKnownAll (xs : List Nat) (known : List (Nat × CtorInfo × List Arg)) :
    List (Nat × CtorInfo × List Arg) :=
  xs.foldl (fun acc x => killKnown x acc) known

def lookupKnown (z : Nat) : List (Nat × CtorInfo × List Arg) → Option (CtorInfo × List Arg)
  | [] => none
  | (w, c, es) :: rest => if w == z then some (c, es) else lookupKnown z rest

/-- Try to rewrite `(g, as)` to `(s.worker, replaceAt s.idx es as)` using `known`. -/
def tryRewriteCall (specs : List Spec) (known : List (Nat × CtorInfo × List Arg))
    (g : FunId) (as : List Arg) : FunId × List Arg :=
  match findSpec specs g with
  | none => (g, as)
  | some s =>
    match as[s.idx]? with
    | some (.var z) =>
      match lookupKnown z known with
      | some (c', es) =>
        if c' == s.ctor && es.length == s.ctor.arity then
          (s.worker, replaceAt s.idx es as)
        else (g, as)
      | none => (g, as)
    | _ => (g, as)

mutual
/-- Rewrite calls to functions in `specs` when the target argument is a locally known
constructor of matching shape, and drop any `z := ctor c es` that becomes dead. -/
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
  | .jp j ps rec b k =>
    .jp j ps rec (rewriteCalls specs (killKnownAll ps known) b) (rewriteCalls specs known k)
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
/-- Collect constructor keys projected from variable `p` inside `c`. -/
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
/-- Whether `c` has a self-call/tcall to `f` passing a locally constructed `ctor c` at `idx`. -/
def hasSelfCtorCall (f idx : Nat) (ck : Key.CtorKey) (known : List (Nat × Key.CtorKey)) :
    Code → Bool
  | .bind x (.ctor ci es) k =>
    let known' := known.filter fun (z, _) => z != x
    let known'' := if es.length == ci.arity && !argsHas x es then (x, ci.key) :: known' else known'
    hasSelfCtorCall f idx ck known'' k
  | .bind x (.call g as) k =>
    let hit := g == f && match as[idx]? with
      | some (.var z) => (known.find? (·.1 == z)).any (·.2 == ck)
      | _ => false
    hit || hasSelfCtorCall f idx ck (known.filter fun (z, _) => z != x) k
  | .bind x _ k => hasSelfCtorCall f idx ck (known.filter fun (z, _) => z != x) k
  | .jp _ ps _ b k =>
    let knownB := known.filter fun (z, _) => !ps.contains z
    hasSelfCtorCall f idx ck knownB b || hasSelfCtorCall f idx ck known k
  | .case _ alts d => hasSelfCtorCallAlts f idx ck known alts || hasSelfCtorCallOpt f idx ck known d
  | .tcall g as =>
    g == f && match as[idx]? with
      | some (.var z) => (known.find? (·.1 == z)).any (·.2 == ck)
      | _ => false
  | .jmp .. | .ret _ | .trap => false

def hasSelfCtorCallAlts (f idx : Nat) (ck : Key.CtorKey) (known : List (Nat × Key.CtorKey)) :
    List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasSelfCtorCall f idx ck known b || hasSelfCtorCallAlts f idx ck known rest

def hasSelfCtorCallOpt (f idx : Nat) (ck : Key.CtorKey) (known : List (Nat × Key.CtorKey)) :
    Option Code → Bool
  | none => false
  | some c => hasSelfCtorCall f idx ck known c
end

/-- Valid product constructor predicate (`1 ≤ arity ≤ 16`, not array or Nat zero/succ). -/
def validProdCtor (P : Program) (c : CtorInfo) : Bool :=
  1 ≤ c.arity && c.arity ≤ 16 && c.key != .arr &&
  P.known.natZero != some c.key && P.known.natSucc != some c.key

mutual
/-- Whether `p` is directly scrutinized by a `case p` matching `ck` inside `c`. -/
def scrutinizesKey (p : Nat) (ck : Key.CtorKey) : Code → Bool
  | .bind x _ k => x != p && scrutinizesKey p ck k
  | .jp _ ps _ b k => (!ps.contains p && scrutinizesKey p ck b) || scrutinizesKey p ck k
  | .case s alts d =>
    (s == p && alts.any (fun a => a.key == ck)) ||
      scrutinizesKeyAlts p ck alts || scrutinizesKeyOpt p ck d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def scrutinizesKeyAlts (p : Nat) (ck : Key.CtorKey) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => scrutinizesKey p ck b || scrutinizesKeyAlts p ck rest

def scrutinizesKeyOpt (p : Nat) (ck : Key.CtorKey) : Option Code → Bool
  | none => false
  | some c => scrutinizesKey p ck c
end

mutual
/-- Collect `(callee, idx, ck)` triples where a call passes a locally constructed `ctor` to
`callee` at argument index `idx`. -/
def collectCtorCalls (known : List (Nat × Key.CtorKey)) : Code → List (FunId × Nat × Key.CtorKey)
  | .bind x (.ctor ci es) k =>
    let known' := known.filter fun (z, _) => z != x
    let known'' := if es.length == ci.arity && !argsHas x es then (x, ci.key) :: known' else known'
    collectCtorCalls known'' k
  | .bind x (.call g as) k =>
    let hits := (as.zipIdx).filterMap fun (a, idx) =>
      match a with
      | .var z => (known.find? (·.1 == z)).map fun (_, ck) => (g, idx, ck)
      | _ => none
    hits ++ collectCtorCalls (known.filter fun (z, _) => z != x) k
  | .bind x _ k => collectCtorCalls (known.filter fun (z, _) => z != x) k
  | .jp _ ps _ b k =>
    let knownB := known.filter fun (z, _) => !ps.contains z
    collectCtorCalls knownB b ++ collectCtorCalls known k
  | .case _ alts d => collectCtorCallsAlts known alts ++ collectCtorCallsOpt known d
  | .tcall g as =>
    (as.zipIdx).filterMap fun (a, idx) =>
      match a with
      | .var z => (known.find? (·.1 == z)).map fun (_, ck) => (g, idx, ck)
      | _ => none
  | .jmp .. | .ret _ | .trap => []

def collectCtorCallsAlts (known : List (Nat × Key.CtorKey)) : List Alt → List (FunId × Nat × Key.CtorKey)
  | [] => []
  | .mk _ b :: rest => collectCtorCalls known b ++ collectCtorCallsAlts known rest

def collectCtorCallsOpt (known : List (Nat × Key.CtorKey)) : Option Code → List (FunId × Nat × Key.CtorKey)
  | none => []
  | some c => collectCtorCalls known c
end

/-- Whether `fd` carries any non-default surface contract (`contracts`, `result`, or `letContracts`).
Functions with written contracts are skipped by worker-wrapper unboxing so worker parameter
indices and return types never diverge from `fd.key`'s source-level contracts. -/
def funHasWrittenContracts (fd : Fun) : Bool :=
  fd.contracts.any (!·.isDefault) || !fd.result.isDefault || !fd.letContracts.isEmpty

/-- Find one candidate `(idx, c)` to unbox for function `(f, fd)`:
1. Self-recursive product parameter (projected via `c`, called recursively with a local `ctor c`), OR
2. Small non-exported helper (`body.size ≤ 60`, `params ≤ 6`) whose parameter `p` is scrutinized
   by `case p` on `c` and called with a locally constructed `ctor c` elsewhere in `P`. -/
def findParamCandidate (P : Program) (allCtorCalls : List (FunId × Nat × Key.CtorKey))
    (f : FunId) (fd : Fun) : Option (Nat × CtorInfo) :=
  if P.exports.contains f || fd.params.length > 24 || funHasWrittenContracts fd then none
  else
    let rec goSelf : Nat → List (Var × Fir.Rep) → Option (Nat × CtorInfo)
      | _, [] => none
      | idx, (p, _) :: rest =>
        if varNotBound p fd.body then
          let keys := projKeysOf p fd.body
          let hit := keys.findSome? fun ck =>
            match CtorInfo.ofKey P.ctors ck with
            | some c =>
              if validProdCtor P c && fd.params.length + c.arity ≤ 36 && hasSelfCtorCall f idx ck [] fd.body then some (idx, c)
              else none
            | none => none
          match hit with
          | some res => some res
          | none => goSelf (idx + 1) rest
        else goSelf (idx + 1) rest
    match goSelf 0 fd.params with
    | some res => some res
    | none =>
      if fd.params.length ≤ 16 && fd.body.size ≤ 120 then
        allCtorCalls.findSome? fun (g, idx, ck) =>
          if g == f then
            match fd.params[idx]?, CtorInfo.ofKey P.ctors ck with
            | some (p, _), some c =>
              if validProdCtor P c && fd.params.length + c.arity ≤ 36 && varNotBound p fd.body && scrutinizesKey p ck fd.body then
                some (idx, c)
              else none
            | _, _ => none
          else none
      else none

/-- Discover all unbox specs for one pass over `P`, assigning fresh worker IDs starting at `P.size`. -/
def discoverSpecs (P : Program) : List Spec :=
  let allCtorCalls : List (FunId × Nat × Key.CtorKey) :=
    (List.range P.size).flatMap fun g =>
      match P.fun? g with
      | some fd => collectCtorCalls [] fd.body
      | none => []
  let rec go : List FunId → Nat → List Spec
    | [], _ => []
    | f :: rest, nextId =>
      match P.fun? f with
      | some fd =>
        match findParamCandidate P allCtorCalls f fd with
        | some (idx, c) =>
          { orig := f, idx := idx, ctor := c, worker := nextId } :: go rest (nextId + 1)
        | none => go rest nextId
      | none => go rest nextId
  go (List.range P.size) P.size

/-- Build the P4 specialisation `ArgKey` list describing `makeWorker`'s parameter layout:
parameter `idx` is unpacked into `ck` with `arity` holes (`idx .. idx + arity - 1`),
parameters before `idx` keep their indices, and parameters after `idx` shift by `arity - 1`.
Using `.spec fd.key args` as the worker key preserves `DefAsserts.gkeyOrigin?`, `srcKeyResult`,
and exact index-aligned `srcKeyContracts` (including Pi-type-only written contracts). -/
def unboxSpecArgs (n idx : Nat) (ck : Key.CtorKey) (arity : Nat) : List Key.ArgKey :=
  (List.range n).map fun i =>
    if i < idx then .hole i
    else if i == idx then .con ck ((List.range arity).map fun j => .hole (idx + j))
    else .hole (i + arity - 1)

/-- Build the worker `Fun` for a `Spec` (before call-site rewriting). -/
def makeWorker (s : Spec) (fd : Fun) : Fun :=
  let base := freshBase fd
  let p := (fd.params[s.idx]?).map (·.1) |>.getD 0
  let extraParams := (List.range s.ctor.arity).map fun j => (base + j, Fir.Rep.tobj)
  let extraContracts := List.replicate s.ctor.arity Ixon.V3.BinderMode.many
  { fd with
    key := .spec fd.key (unboxSpecArgs fd.params.length s.idx s.ctor.key s.ctor.arity)
    params := replaceAt s.idx extraParams fd.params
    contracts := replaceAt s.idx extraContracts fd.contracts
    body := unpackCode p s.ctor base .leaf false fd.body
    vars := base + s.ctor.arity }

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

/-- Checked invariant for a list of `Spec`s in one pass. -/
def specsOk (P : Program) (specs : List Spec) : Bool :=
  !specs.isEmpty &&
  specs.all (fun s =>
    s.orig < P.size &&
    !P.exports.contains s.orig &&
    P.size ≤ s.worker &&
    validProdCtor P s.ctor &&
    match P.fun? s.orig with
    | some fd =>
      s.idx < fd.params.length &&
      match fd.params[s.idx]? with
      | some (p, _) =>
        varNotBound p fd.body &&
        (fd.params.map (·.1)).count p == 1
      | none => false
    | none => false) &&
  allDistinct (specs.map (·.worker)) &&
  specs.all (fun s => s.worker < P.size + specs.length && (P.fun? s.worker).isNone) &&
  allDistinct (specs.map (·.orig))

/-- Step A: insert unpacked worker functions at `s.worker` (`P.size .. P.size + specs.length - 1`),
leaving all original functions untouched. -/
def addWorkers (P : Program) (specs : List Spec) : Program :=
  let funs' := specs.foldl (fun m s =>
    match P.fun? s.orig with
    | some fd => m.insert s.worker (makeWorker s fd)
    | none => m) P.funs
  { P with funs := funs', size := P.size + specs.length }

/-- Step B: rewrite call sites to `specs` and drop dead constructors across every function. -/
def rewriteProgram (Q : Program) (specs : List Spec) : Program :=
  { Q with funs := Q.funs.map fun fd => { fd with body := rewriteCalls specs [] fd.body } }

/-- Apply a checked `specs` list in one pass. -/
def applySpecs (P : Program) (specs : List Spec) : Program :=
  rewriteProgram (addWorkers P specs) specs

/-- One pass of loop-carried product unboxing. -/
def step (P : Program) : Program :=
  let specs := discoverSpecs P
  if specsOk P specs then applySpecs P specs else P

/-! ## Single-field return projection worker-wrapper (`retStep`) -/

/-- Specification of a return-projection worker: calling `orig` and only projecting field
`fieldIdx` of constructor `ctor` can be replaced by calling `worker`, which returns that field
directly without allocating `ctor` (or dead nested constructors). -/
structure RetSpec where
  orig : FunId
  ctor : CtorInfo
  fieldIdx : Nat
  worker : FunId
  deriving DecidableEq, Repr

def findRetSpec (specs : List RetSpec) (g : FunId) : Option RetSpec :=
  specs.find? (·.orig == g)

mutual
/-- Rewrite a function body so every `ret z` (where `z` is locally known to be `ctor c es`)
returns `es[fieldIdx]` directly, every self-`tcall orig` targets `worker`, and dead local
constructors are dropped. Returns `none` if any return path does not construct `c`. -/
def projRetCode (orig worker : FunId) (c : CtorInfo) (fieldIdx : Nat)
    (known : List (Nat × CtorInfo × List Arg)) : Code → Option Code
  | .bind x (.ctor ci es) k =>
    let known' := killKnown x known
    let known'' := if es.length == ci.arity && !argsHas x es then (x, ci, es) :: known' else known'
    match projRetCode orig worker c fieldIdx known'' k with
    | none => none
    | some k' =>
      if es.length == ci.arity && !freeInCode x k' then some k'
      else some (.bind x (.ctor ci es) k')
  | .bind x r k =>
    match projRetCode orig worker c fieldIdx (killKnown x known) k with
    | some k' => some (.bind x r k')
    | none => none
  | .jp j ps rec b k =>
    match projRetCode orig worker c fieldIdx (killKnownAll ps known) b,
          projRetCode orig worker c fieldIdx known k with
    | some b', some k' => some (.jp j ps rec b' k')
    | _, _ => none
  | .jmp j as => some (.jmp j as)
  | .case x alts d =>
    match projRetAlts orig worker c fieldIdx known alts,
          projRetOpt orig worker c fieldIdx known d with
    | some alts', some d' => some (.case x alts' d')
    | _, _ => none
  | .ret (.var z) =>
    match lookupKnown z known with
    | some (c', es) =>
      if c' == c && es.length == c.arity then
        match es[fieldIdx]? with
        | some a => some (.ret a)
        | none => none
      else none
    | none => none
  | .ret _ => none
  | .tcall g as => if g == orig then some (.tcall worker as) else none
  | .trap => some .trap

def projRetAlts (orig worker : FunId) (c : CtorInfo) (fieldIdx : Nat)
    (known : List (Nat × CtorInfo × List Arg)) : List Alt → Option (List Alt)
  | [] => some []
  | .mk key b :: rest =>
    match projRetCode orig worker c fieldIdx known b,
          projRetAlts orig worker c fieldIdx known rest with
    | some b', some rest' => some (.mk key b' :: rest')
    | _, _ => none

def projRetOpt (orig worker : FunId) (c : CtorInfo) (fieldIdx : Nat)
    (known : List (Nat × CtorInfo × List Arg)) : Option Code → Option (Option Code)
  | none => some none
  | some c' => (projRetCode orig worker c fieldIdx known c').map some
end

mutual
/-- Whether every free occurrence of `x` in `c` is a projection `x.ck.idx`. -/
def onlyProjUse (x : Var) (ck : Key.CtorKey) (idx : Nat) : Code → Bool
  | .bind y (.proj z ck' i) k =>
    let okHere := if z == x then ck' == ck && i == idx else true
    okHere && (if y == x then true else onlyProjUse x ck idx k)
  | .bind y r k =>
    !rhsHas x r && (if y == x then true else onlyProjUse x ck idx k)
  | .jp _ ps _ b k =>
    (if ps.contains x then true else onlyProjUse x ck idx b) && onlyProjUse x ck idx k
  | .jmp _ as => !argsHas x as
  | .case s alts d => s != x && onlyProjUseAlts x ck idx alts && onlyProjUseOpt x ck idx d
  | .ret a => !argHas x a
  | .tcall _ as => !argsHas x as
  | .trap => true

def onlyProjUseAlts (x : Var) (ck : Key.CtorKey) (idx : Nat) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => onlyProjUse x ck idx b && onlyProjUseAlts x ck idx rest

def onlyProjUseOpt (x : Var) (ck : Key.CtorKey) (idx : Nat) : Option Code → Bool
  | none => true
  | some c => onlyProjUse x ck idx c
end

mutual
/-- Replace every free projection `y := x.ck.idx` in `c` with `y := .arg (.var x)`. -/
def replaceProjWithArg (x : Var) (ck : Key.CtorKey) (idx : Nat) : Code → Code
  | .bind y (.proj z ck' i) k =>
    let r' := if z == x && ck' == ck && i == idx then .arg (.var x) else .proj z ck' i
    .bind y r' (if y == x then k else replaceProjWithArg x ck idx k)
  | .bind y r k =>
    .bind y r (if y == x then k else replaceProjWithArg x ck idx k)
  | .jp j ps rec b k =>
    .jp j ps rec (if ps.contains x then b else replaceProjWithArg x ck idx b)
      (replaceProjWithArg x ck idx k)
  | .case s alts d =>
    .case s (replaceProjAlts x ck idx alts) (replaceProjOpt x ck idx d)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def replaceProjAlts (x : Var) (ck : Key.CtorKey) (idx : Nat) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest => .mk key (replaceProjWithArg x ck idx b) :: replaceProjAlts x ck idx rest

def replaceProjOpt (x : Var) (ck : Key.CtorKey) (idx : Nat) : Option Code → Option Code
  | none => none
  | some c => some (replaceProjWithArg x ck idx c)
end

mutual
/-- Rewrite call sites `x := call g as` whose result `x` is only projected via `(s.ctor.key, s.fieldIdx)`
to call `s.worker` directly and turn projections into variable moves. -/
def rewriteRetCalls (specs : List RetSpec) : Code → Code
  | .bind x (.call g as) k =>
    let k' := rewriteRetCalls specs k
    match findRetSpec specs g with
    | some s =>
      if onlyProjUse x s.ctor.key s.fieldIdx k' then
        .bind x (.call s.worker as) (replaceProjWithArg x s.ctor.key s.fieldIdx k')
      else .bind x (.call g as) k'
    | none => .bind x (.call g as) k'
  | .bind x r k => .bind x r (rewriteRetCalls specs k)
  | .jp j ps rec b k => .jp j ps rec (rewriteRetCalls specs b) (rewriteRetCalls specs k)
  | .case s alts d => .case s (rewriteRetCallsAlts specs alts) (rewriteRetCallsOpt specs d)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .tcall g as => .tcall g as
  | .trap => .trap

def rewriteRetCallsAlts (specs : List RetSpec) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest => .mk key (rewriteRetCalls specs b) :: rewriteRetCallsAlts specs rest

def rewriteRetCallsOpt (specs : List RetSpec) : Option Code → Option Code
  | none => none
  | some c => some (rewriteRetCalls specs c)
end

mutual
/-- Find the first projection `(ck, idx)` of variable `x` inside `c`. -/
def firstProjOf (x : Var) : Code → Option (Key.CtorKey × Nat)
  | .bind y (.proj z ck i) k =>
    if z == x then some (ck, i)
    else if y == x then none
    else firstProjOf x k
  | .bind y _ k => if y == x then none else firstProjOf x k
  | .jp _ ps _ b k =>
    match if ps.contains x then none else firstProjOf x b with
    | some r => some r
    | none => firstProjOf x k
  | .case _ alts d =>
    match firstProjOfAlts x alts with
    | some r => some r
    | none => firstProjOfOpt x d
  | .jmp .. | .ret _ | .tcall .. | .trap => none

def firstProjOfAlts (x : Var) : List Alt → Option (Key.CtorKey × Nat)
  | [] => none
  | .mk _ b :: rest =>
    match firstProjOf x b with
    | some r => some r
    | none => firstProjOfAlts x rest

def firstProjOfOpt (x : Var) : Option Code → Option (Key.CtorKey × Nat)
  | none => none
  | some c => firstProjOf x c
end

mutual
/-- Collect `(callee, ck, idx)` triples where a call result is only ever projected via `(ck, idx)`. -/
def collectRetProjCalls : Code → List (FunId × Key.CtorKey × Nat)
  | .bind x (.call g _) k =>
    let here := match firstProjOf x k with
      | some (ck, idx) => if onlyProjUse x ck idx k then [(g, ck, idx)] else []
      | none => []
    here ++ collectRetProjCalls k
  | .bind _ _ k => collectRetProjCalls k
  | .jp _ _ _ b k => collectRetProjCalls b ++ collectRetProjCalls k
  | .case _ alts d => collectRetProjCallsAlts alts ++ collectRetProjCallsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => []

def collectRetProjCallsAlts : List Alt → List (FunId × Key.CtorKey × Nat)
  | [] => []
  | .mk _ b :: rest => collectRetProjCalls b ++ collectRetProjCallsAlts rest

def collectRetProjCallsOpt : Option Code → List (FunId × Key.CtorKey × Nat)
  | none => []
  | some c => collectRetProjCalls c
end

def discoverRetSpecs (P : Program) : List RetSpec :=
  let allCalls : List (FunId × Key.CtorKey × Nat) :=
    (List.range P.size).flatMap fun g =>
      match P.fun? g with
      | some fd => collectRetProjCalls fd.body
      | none => []
  let rec go : List FunId → Nat → List RetSpec
    | [], _ => []
    | f :: rest, nextId =>
      if P.exports.contains f then go rest nextId
      else
        match P.fun? f with
        | some fd =>
          if funHasWrittenContracts fd then go rest nextId else
          let hit := allCalls.findSome? fun (g, ck, idx) =>
            if g == f then
              match CtorInfo.ofKey P.ctors ck with
              | some c =>
                if validProdCtor P c && idx < c.arity &&
                    (projRetCode f nextId c idx [] fd.body).isSome then
                  some (c, idx)
                else none
              | none => none
            else none
          match hit with
          | some (c, idx) =>
            { orig := f, ctor := c, fieldIdx := idx, worker := nextId } :: go rest (nextId + 1)
          | none => go rest nextId
        | none => go rest nextId
  go (List.range P.size) P.size

def retSpecsOk (P : Program) (specs : List RetSpec) : Bool :=
  !specs.isEmpty &&
  specs.all (fun s =>
    s.orig < P.size &&
    !P.exports.contains s.orig &&
    P.size ≤ s.worker &&
    validProdCtor P s.ctor &&
    s.fieldIdx < s.ctor.arity &&
    match P.fun? s.orig with
    | some fd => (projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body).isSome
    | none => false) &&
  allDistinct (specs.map (·.worker)) &&
  specs.all (fun s => s.worker < P.size + specs.length && (P.fun? s.worker).isNone) &&
  allDistinct (specs.map (·.orig))

def addRetWorkers (P : Program) (specs : List RetSpec) : Program :=
  let funs' := specs.foldl (fun m s =>
    match P.fun? s.orig with
    | some fd =>
      match projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body with
      | some body' => m.insert s.worker { fd with body := body' }
      | none => m
    | none => m) P.funs
  { P with funs := funs', size := P.size + specs.length }

def rewriteRetProgram (Q : Program) (specs : List RetSpec) : Program :=
  { Q with funs := Q.funs.map fun fd => { fd with body := rewriteRetCalls specs fd.body } }

def applyRetSpecs (P : Program) (specs : List RetSpec) : Program :=
  rewriteRetProgram (addRetWorkers P specs) specs

def retStep (P : Program) : Program :=
  let specs := discoverRetSpecs P
  if retSpecsOk P specs then applyRetSpecs P specs else P

/-! ## Polymorphic `arrEmpty` unsharing (`splitEmptyProg`) -/

def countArg (x : Var) : Arg → Nat
  | .var y => if y == x then 1 else 0
  | _ => 0

def countArgs (x : Var) : List Arg → Nat
  | [] => 0
  | a :: rest => countArg x a + countArgs x rest

def countRhs (x : Var) : Rhs → Nat
  | .arg a => countArg x a
  | .ctor _ as | .prim _ as | .call _ as => countArgs x as
  | .proj y _ _ => if y == x then 1 else 0

mutual
def countUsesCode (x : Var) : Code → Nat
  | .bind y r k => countRhs x r + (if y == x then 0 else countUsesCode x k)
  | .jp _ ps _ b k => (if ps.contains x then 0 else countUsesCode x b) + countUsesCode x k
  | .jmp _ as | .tcall _ as => countArgs x as
  | .case s alts d => (if s == x then 1 else 0) + countUsesAlts x alts + countUsesOpt x d
  | .ret a => countArg x a
  | .trap => 0

def countUsesAlts (x : Var) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countUsesCode x b + countUsesAlts x rest

def countUsesOpt (x : Var) : Option Code → Nat
  | none => 0
  | some c => countUsesCode x c
end

def lookupEmpty (y : Var) : List (Var × Nat) → Option Nat
  | [] => none
  | (z, cap) :: rest => if z == y then some cap else lookupEmpty y rest

def splitArgs (empties : List (Var × Nat)) (nv : Nat) :
    List Arg → List Arg × List (Var × Nat) × Nat
  | [] => ([], [], nv)
  | .var y :: rest =>
    match lookupEmpty y empties with
    | some cap =>
      let (rest', binds, nv') := splitArgs empties (nv + 1) rest
      (.var nv :: rest', (nv, cap) :: binds, nv')
    | none =>
      let (rest', binds, nv') := splitArgs empties nv rest
      (.var y :: rest', binds, nv')
  | a :: rest =>
    let (rest', binds, nv') := splitArgs empties nv rest
    (a :: rest', binds, nv')

def splitRhs (empties : List (Var × Nat)) (nv : Nat) : Rhs → Rhs × List (Var × Nat) × Nat
  | .arg a =>
    let (as', binds, nv') := splitArgs empties nv [a]
    (.arg (as'.headD a), binds, nv')
  | .ctor c as =>
    let (as', binds, nv') := splitArgs empties nv as
    (.ctor c as', binds, nv')
  | .proj y ck i => (.proj y ck i, [], nv)
  | .prim op as =>
    let (as', binds, nv') := splitArgs empties nv as
    (.prim op as', binds, nv')
  | .call g as =>
    let (as', binds, nv') := splitArgs empties nv as
    (.call g as', binds, nv')

def wrapEmpties : List (Var × Nat) → Code → Code
  | [], c => c
  | (z, cap) :: rest, c => .bind z (.prim (.arr .empty) [.lit (.nat cap)]) (wrapEmpties rest c)

mutual
/-- Unshare multi-use `x := arrEmpty (lit cap)` bindings by materializing fresh `arrEmpty cap`
at each use site, eliminating cross-type polymorphic empty-array aliasing in `ShapeInfer`. -/
def splitEmptyCode (empties : List (Var × Nat)) (nv : Nat) : Code → Code × Nat
  | .bind x (.prim (.arr .empty) [.lit (.nat cap)]) k =>
    let empties' := empties.filter (·.1 != x)
    if countUsesCode x k ≥ 2 then
      let (k', nv') := splitEmptyCode ((x, cap) :: empties') nv k
      if !freeInCode x k' then (k', nv')
      else (.bind x (.prim (.arr .empty) [.lit (.nat cap)]) k', nv')
    else
      let (k', nv') := splitEmptyCode empties' nv k
      (.bind x (.prim (.arr .empty) [.lit (.nat cap)]) k', nv')
  | .bind x r k =>
    let (r', binds, nv1) := splitRhs empties nv r
    let (k', nv2) := splitEmptyCode (empties.filter (·.1 != x)) nv1 k
    (wrapEmpties binds (.bind x r' k'), nv2)
  | .jp j ps rec b k =>
    let (b', nv1) := splitEmptyCode (empties.filter fun e => !ps.contains e.1) nv b
    let (k', nv2) := splitEmptyCode empties nv1 k
    (.jp j ps rec b' k', nv2)
  | .jmp j as =>
    let (as', binds, nv1) := splitArgs empties nv as
    (wrapEmpties binds (.jmp j as'), nv1)
  | .case s alts d =>
    let (alts', nv1) := splitEmptyAlts empties nv alts
    let (d', nv2) := splitEmptyOpt empties nv1 d
    (.case s alts' d', nv2)
  | .ret a =>
    let (as', binds, nv1) := splitArgs empties nv [a]
    (wrapEmpties binds (.ret (as'.headD a)), nv1)
  | .tcall g as =>
    let (as', binds, nv1) := splitArgs empties nv as
    (wrapEmpties binds (.tcall g as'), nv1)
  | .trap => (.trap, nv)

def splitEmptyAlts (empties : List (Var × Nat)) (nv : Nat) : List Alt → List Alt × Nat
  | [] => ([], nv)
  | .mk key b :: rest =>
    let (b', nv1) := splitEmptyCode empties nv b
    let (rest', nv2) := splitEmptyAlts empties nv1 rest
    (.mk key b' :: rest', nv2)

def splitEmptyOpt (empties : List (Var × Nat)) (nv : Nat) : Option Code → Option Code × Nat
  | none => (none, nv)
  | some c =>
    let (c', nv1) := splitEmptyCode empties nv c
    (some c', nv1)
end

def splitEmptyFun (fd : Fun) : Fun :=
  let base := freshBase fd
  let (body', nv') := splitEmptyCode [] base fd.body
  { fd with body := body', vars := max fd.vars nv' }

/-! ## Cross-function constant `arrEmpty` parameter unsharing -/

/-- Map parameter-index specifications `[(idx, cap)]` to `(paramVar, cap)` entries for `fd`. -/
def seedEmpties (fd : Fun) : List (Nat × Nat) → List (Var × Nat)
  | [] => []
  | (idx, cap) :: rest =>
    match fd.params[idx]? with
    | some (p, _) => (p, cap) :: seedEmpties fd rest
    | none => seedEmpties fd rest

/-- Check that every constant empty-array parameter required by `ep` for callee `g` is supplied
by a variable currently tracked in `envEmpty` with the exact matching capacity literal. -/
def checkEmptyCallArgs (ep : Src.NatMap (List (Nat × Nat))) (envEmpty : List (Var × Nat))
    (g : FunId) (as : List Arg) : Bool :=
  (ep.getD g []).all fun (idx, cap) =>
    match as[idx]? with
    | some (.var y) => lookupEmpty y envEmpty == some cap
    | _ => false

mutual
/-- Sound whole-body checker verifying that every `call` and `tcall` respects the constant
empty-array parameter table `ep`. -/
def checkEmptyCalls (ep : Src.NatMap (List (Nat × Nat))) (envEmpty : List (Var × Nat)) :
    Code → Bool
  | .bind x (.prim (.arr .empty) [.lit (.nat cap)]) k =>
    checkEmptyCalls ep ((x, cap) :: envEmpty.filter (·.1 != x)) k
  | .bind x (.arg (.var y)) k =>
    let env' :=
      match lookupEmpty y envEmpty with
      | some cap => (x, cap) :: envEmpty.filter (·.1 != x)
      | none => envEmpty.filter (·.1 != x)
    checkEmptyCalls ep env' k
  | .bind x (.call g as) k =>
    checkEmptyCallArgs ep envEmpty g as &&
    checkEmptyCalls ep (envEmpty.filter (·.1 != x)) k
  | .bind x _ k =>
    checkEmptyCalls ep (envEmpty.filter (·.1 != x)) k
  | .jp _ ps _ b k =>
    checkEmptyCalls ep (envEmpty.filter fun e => !ps.contains e.1) b &&
    checkEmptyCalls ep envEmpty k
  | .jmp _ _ => true
  | .case _ alts d =>
    checkEmptyCallsAlts ep envEmpty alts && checkEmptyCallsOpt ep envEmpty d
  | .ret _ => true
  | .tcall g as => checkEmptyCallArgs ep envEmpty g as
  | .trap => true

def checkEmptyCallsAlts (ep : Src.NatMap (List (Nat × Nat))) (envEmpty : List (Var × Nat)) :
    List Alt → Bool
  | [] => true
  | .mk _ b :: rest => checkEmptyCalls ep envEmpty b && checkEmptyCallsAlts ep envEmpty rest

def checkEmptyCallsOpt (ep : Src.NatMap (List (Nat × Nat))) (envEmpty : List (Var × Nat)) :
    Option Code → Bool
  | none => true
  | some c => checkEmptyCalls ep envEmpty c
end

/-- Verify `ep` on every function stored in a `Src.NatMap Fun`. -/
def checkEmptyFunsMap (ep : Src.NatMap (List (Nat × Nat))) :
    Nat → Nat → Src.NatMap Fun → Bool
  | _, _, .leaf => true
  | k, w, .node v z o =>
    (match v with
     | none => true
     | some fd =>
       let specs := ep.getD k []
       (specs.isEmpty ||
         (allDistinct (fd.params.map (·.1)) && specs.all fun p => p.1 < fd.params.length)) &&
       checkEmptyCalls ep (seedEmpties fd specs) fd.body) &&
    checkEmptyFunsMap ep k (2 * w) z &&
    checkEmptyFunsMap ep (k + w) (2 * w) o

/-- Whole-program sound verifier for cross-function constant `arrEmpty` parameter specs `ep`:
exports are unconstrained, every specified function has distinct parameters and in-bounds
indices, and every call/tail-call supplies matching `arrEmpty (lit cap)` arguments. -/
def emptyParamsValid (P : Program) (ep : Src.NatMap (List (Nat × Nat))) : Bool :=
  P.exports.all (fun e => (ep.getD e []).isEmpty) &&
  checkEmptyFunsMap ep 0 1 P.funs

/-- Lattice state for untrusted constant `arrEmpty` parameter inference. -/
inductive EmptyCap where
  | unseen
  | exact (cap : Nat)
  | conflict
  deriving BEq, DecidableEq

def EmptyCap.join : EmptyCap → EmptyCap → EmptyCap
  | .unseen, x => x
  | x, .unseen => x
  | .exact a, .exact b => if a == b then .exact a else .conflict
  | _, _ => .conflict

private def setCapAt (caps : Src.NatMap (List EmptyCap)) (g idx : Nat) (v : EmptyCap) :
    Src.NatMap (List EmptyCap) :=
  match caps.get? g with
  | none => caps
  | some cs =>
    if h : idx < cs.length then
      let cur := cs[idx]
      let nxt := cur.join v
      if nxt == cur then caps else caps.insert g (cs.set idx nxt)
    else caps

private def recordEmptyCall (self : FunId) (localEmpties paramIdx : List (Var × Nat))
    (g : FunId) (as : List Arg)
    (st : Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat))) :
    Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat)) :=
  (as.zipIdx).foldl (fun (caps, edges) (a, j) =>
    match a with
    | .var y =>
      match lookupEmpty y localEmpties with
      | some cap => (setCapAt caps g j (.exact cap), edges)
      | none =>
        match lookupEmpty y paramIdx with
        | some i => (caps, ((self, i), (g, j)) :: edges)
        | none => (setCapAt caps g j .conflict, edges)
    | _ => (setCapAt caps g j .conflict, edges)) st

mutual
private def collectEmptySitesCode (self : FunId) (localEmpties paramIdx : List (Var × Nat))
    (st : Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat))) :
    Code → Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat))
  | .bind x (.prim (.arr .empty) [.lit (.nat cap)]) k =>
    collectEmptySitesCode self ((x, cap) :: localEmpties.filter (·.1 != x))
      (paramIdx.filter (·.1 != x)) st k
  | .bind x (.arg (.var y)) k =>
    let le' :=
      match lookupEmpty y localEmpties with
      | some cap => (x, cap) :: localEmpties.filter (·.1 != x)
      | none => localEmpties.filter (·.1 != x)
    let pi' :=
      match lookupEmpty y paramIdx with
      | some i => (x, i) :: paramIdx.filter (·.1 != x)
      | none => paramIdx.filter (·.1 != x)
    collectEmptySitesCode self le' pi' st k
  | .bind x (.call g as) k =>
    let st1 := recordEmptyCall self localEmpties paramIdx g as st
    collectEmptySitesCode self (localEmpties.filter (·.1 != x)) (paramIdx.filter (·.1 != x)) st1 k
  | .bind x _ k =>
    collectEmptySitesCode self (localEmpties.filter (·.1 != x)) (paramIdx.filter (·.1 != x)) st k
  | .jp _ ps _ b k =>
    let st1 := collectEmptySitesCode self
      (localEmpties.filter fun e => !ps.contains e.1)
      (paramIdx.filter fun e => !ps.contains e.1) st b
    collectEmptySitesCode self localEmpties paramIdx st1 k
  | .case _ alts d =>
    let st1 := collectEmptySitesAlts self localEmpties paramIdx st alts
    collectEmptySitesOpt self localEmpties paramIdx st1 d
  | .tcall g as => recordEmptyCall self localEmpties paramIdx g as st
  | .jmp .. | .ret _ | .trap => st

private def collectEmptySitesAlts (self : FunId) (localEmpties paramIdx : List (Var × Nat))
    (st : Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat))) :
    List Alt → Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat))
  | [] => st
  | .mk _ b :: rest =>
    let st1 := collectEmptySitesCode self localEmpties paramIdx st b
    collectEmptySitesAlts self localEmpties paramIdx st1 rest

private def collectEmptySitesOpt (self : FunId) (localEmpties paramIdx : List (Var × Nat))
    (st : Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat))) :
    Option Code → Src.NatMap (List EmptyCap) × List ((FunId × Nat) × (FunId × Nat))
  | none => st
  | some c => collectEmptySitesCode self localEmpties paramIdx st c
end

private def propEmptyEdges (edges : List ((FunId × Nat) × (FunId × Nat))) :
    Nat → Src.NatMap (List EmptyCap) → Src.NatMap (List EmptyCap)
  | 0, caps => caps
  | fuel + 1, caps =>
    let (caps', changed) := edges.foldl (fun (acc, ch) ((sf, si), (df, di)) =>
      let sv := (acc.getD sf []).getD si .conflict
      match sv with
      | .unseen => (acc, ch)
      | _ =>
        let cur := (acc.getD df []).getD di .unseen
        let nxt := cur.join sv
        if nxt == cur then (acc, ch) else (setCapAt acc df di sv, true)) (caps, false)
    if changed then propEmptyEdges edges fuel caps' else caps'

private def pruneCallArgs (ep : Src.NatMap (List (Nat × Nat))) (envEmpty : List (Var × Nat))
    (g : FunId) (as : List Arg) : Src.NatMap (List (Nat × Nat)) × Bool :=
  let specs := ep.getD g []
  if specs.isEmpty then (ep, false)
  else
    let kept := specs.filter fun (idx, cap) =>
      match as[idx]? with
      | some (.var y) => lookupEmpty y envEmpty == some cap
      | _ => false
    if kept.length == specs.length then (ep, false)
    else (ep.insert g kept, true)

mutual
private def pruneEmptyCalls (envEmpty : List (Var × Nat))
    (st : Src.NatMap (List (Nat × Nat)) × Bool) :
    Code → Src.NatMap (List (Nat × Nat)) × Bool
  | .bind x (.prim (.arr .empty) [.lit (.nat cap)]) k =>
    pruneEmptyCalls ((x, cap) :: envEmpty.filter (·.1 != x)) st k
  | .bind x (.arg (.var y)) k =>
    let env' :=
      match lookupEmpty y envEmpty with
      | some cap => (x, cap) :: envEmpty.filter (·.1 != x)
      | none => envEmpty.filter (·.1 != x)
    pruneEmptyCalls env' st k
  | .bind x (.call g as) k =>
    let (ep1, ch1) := pruneCallArgs st.1 envEmpty g as
    pruneEmptyCalls (envEmpty.filter (·.1 != x)) (ep1, st.2 || ch1) k
  | .bind x _ k =>
    pruneEmptyCalls (envEmpty.filter (·.1 != x)) st k
  | .jp _ ps _ b k =>
    let st1 := pruneEmptyCalls (envEmpty.filter fun e => !ps.contains e.1) st b
    pruneEmptyCalls envEmpty st1 k
  | .case _ alts d =>
    let st1 := pruneEmptyCallsAlts envEmpty st alts
    pruneEmptyCallsOpt envEmpty st1 d
  | .tcall g as =>
    let (ep1, ch1) := pruneCallArgs st.1 envEmpty g as
    (ep1, st.2 || ch1)
  | .jmp .. | .ret _ | .trap => st

private def pruneEmptyCallsAlts (envEmpty : List (Var × Nat))
    (st : Src.NatMap (List (Nat × Nat)) × Bool) :
    List Alt → Src.NatMap (List (Nat × Nat)) × Bool
  | [] => st
  | .mk _ b :: rest =>
    pruneEmptyCallsAlts envEmpty (pruneEmptyCalls envEmpty st b) rest

private def pruneEmptyCallsOpt (envEmpty : List (Var × Nat))
    (st : Src.NatMap (List (Nat × Nat)) × Bool) :
    Option Code → Src.NatMap (List (Nat × Nat)) × Bool
  | none => st
  | some c => pruneEmptyCalls envEmpty st c
end

private def pruneEmptyLoop (funs : List (FunId × Fun)) :
    Nat → Src.NatMap (List (Nat × Nat)) → Src.NatMap (List (Nat × Nat))
  | 0, ep => ep
  | fuel + 1, ep =>
    let (ep', changed) := funs.foldl (fun st (f, fd) =>
      pruneEmptyCalls (seedEmpties fd (st.1.getD f [])) st fd.body) (ep, false)
    if changed then pruneEmptyLoop funs fuel ep' else ep'

/-- Untrusted oracle inferring non-exported function parameters that only ever receive a
matching `arrEmpty (lit cap)` value across all callers (including transitive forwarding). -/
def inferEmptyParams (P : Program) : Src.NatMap (List (Nat × Nat)) :=
  let funs := P.funList
  let initCaps : Src.NatMap (List EmptyCap) := funs.foldl (fun m (f, fd) =>
    let init := if P.exports.contains f || !allDistinct (fd.params.map (·.1)) then .conflict else .unseen
    m.insert f (List.replicate fd.params.length init)) .leaf
  let (caps0, edges) := funs.foldl (fun st (f, fd) =>
    let paramIdx :=
      if allDistinct (fd.params.map (·.1)) then
        (fd.params.zipIdx).map fun ((p, _), i) => (p, i)
      else []
    collectEmptySitesCode f [] paramIdx st fd.body) (initCaps, [])
  let caps1 := propEmptyEdges edges 16 caps0
  let ep0 : Src.NatMap (List (Nat × Nat)) := funs.foldl (fun m (f, fd) =>
    if P.exports.contains f || !allDistinct (fd.params.map (·.1)) then m
    else
      let specs := ((caps1.getD f []).zipIdx).filterMap fun (c, idx) =>
        match c with
        | .exact cap => some (idx, cap)
        | _ => none
      if specs.isEmpty then m else m.insert f specs) .leaf
  pruneEmptyLoop funs 8 ep0

def splitEmptyFunWith (ep : Src.NatMap (List (Nat × Nat))) (f : FunId) (fd : Fun) : Fun :=
  let base := freshBase fd
  let (body', nv') := splitEmptyCode (seedEmpties fd (ep.getD f [])) base fd.body
  { fd with body := body', vars := max fd.vars nv' }

def splitEmptyProgWith (ep : Src.NatMap (List (Nat × Nat))) (P : Program) : Program :=
  { P with funs := mapWithKeyAux (splitEmptyFunWith ep) 0 1 P.funs }

def splitEmptyProg (P : Program) : Program :=
  let ep := inferEmptyParams P
  let ep' := if emptyParamsValid P ep then ep else .leaf
  splitEmptyProgWith ep' P

/-- **Entry point**: run two passes of loop-carried product unboxing, followed by single-field
return-projection worker-wrapper (`retStep`) and polymorphic `arrEmpty` unsharing (both local
and cross-function constant empty-array parameters, `splitEmptyProg`). Preserves `exports`,
`ctors`, `known`, `P.size ≤ (run P).size`, and exact same-clock `Fir.eval` semantics
(`Own.Plain.Proof.UnboxProd`). -/
def run (P : Program) : Program :=
  splitEmptyProg (retStep (step (step P)))

private theorem cafMapWithKeyAux_eq_par {α β : Type} (f : Nat → α → β) :
    ∀ (k w : Nat) (m : Src.NatMap α),
      mapWithKeyAux f k w m = Par.mapWithKeyAux f k w m
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    simp only [mapWithKeyAux, Par.mapWithKeyAux, cafMapWithKeyAux_eq_par f k (2 * w) z,
      cafMapWithKeyAux_eq_par f (k + w) (2 * w) o]

/-- Deterministic `workers`-way parallel `splitEmptyProgWith`. -/
def splitEmptyProgWithPar (workers : Nat) (ep : Src.NatMap (List (Nat × Nat))) (P : Program) :
    Program :=
  let funs' := Par.parMapWithKeyNatMap workers (fun _ fd => fd.vars + 1)
    (splitEmptyFunWith ep) P.funs
  { P with funs := funs' }

theorem splitEmptyProgWith_par_eq (workers : Nat) (ep : Src.NatMap (List (Nat × Nat)))
    (P : Program) :
    splitEmptyProgWithPar workers ep P = splitEmptyProgWith ep P := by
  unfold splitEmptyProgWithPar splitEmptyProgWith
  rw [Par.parMapWithKeyNatMap_eq, ← cafMapWithKeyAux_eq_par]

/-- Deterministic `workers`-way parallel `splitEmptyProg`. -/
def splitEmptyProgPar (workers : Nat) (P : Program) : Program :=
  let ep := inferEmptyParams P
  let ep' := if emptyParamsValid P ep then ep else .leaf
  splitEmptyProgWithPar workers ep' P

theorem splitEmptyProg_par_eq (workers : Nat) (P : Program) :
    splitEmptyProgPar workers P = splitEmptyProg P := by
  unfold splitEmptyProgPar splitEmptyProg
  exact splitEmptyProgWith_par_eq workers _ P

/-- Deterministic `workers`-way parallel `UnboxProd.run`. -/
def runPar (workers : Nat) (P : Program) : Program :=
  splitEmptyProgPar workers (retStep (step (step P)))

theorem run_par_eq (workers : Nat) (P : Program) : runPar workers P = run P := by
  unfold runPar run
  exact splitEmptyProg_par_eq workers _

end IxCC.Own.Plain.UnboxProd
