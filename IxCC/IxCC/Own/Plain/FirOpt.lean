import IxCC.Own.Plain.Sink
import IxCC.Own.Plain.CafHoist
import IxCC.Own.Plain.UnboxProd
import IxCC.Own.Plain.SpecInline
import IxCC.Own.Plain.NatDemand
import IxCC.Own.Plain.AlphaRename

/-! # Combined certified FIR optimization pipeline (`IxCC.Own.Plain.FirOpt`)

Composes the formally proved `Fir.Program → Fir.Program` passes before ownership placement:
1. `Own.Plain.Sink`: sinks pure bindings into branches;
2. `Own.Plain.CafHoist`: hoists 0-arity pure CAFs (direct or bundled) to program exports;
3. `Own.Plain.UnboxProd`: loop-carried constructed-product worker-wrapper unboxing;
4. `Own.Plain.SpecInline`: known-constructor dispatch reduction, leaf wrapper inlining, and dead pure binding elimination;
5. `Own.Plain.Sink` (second pass): sinks constructor allocations left dead on hot arms after unboxing/inlining;
6. `Own.Plain.NatDemand`: static Nat-demand immediate narrowing for borrowed loads (`arrGet`/`proj`);
7. `Own.Plain.AlphaRename`: restores monotone binder IDs and tight `fd.vars` bounds for `Cfg.Rc`.

`unTailBorrow` (available & proved, disabled in `run` to avoid double-pass DRAM traversal on large
dead trees) converts non-mutually-recursive tail calls into pure read-only callees into non-tail calls.

`Own.Plain.Sink.run` and `Own.Plain.Sink.run_sim` remain untouched for existing callers and
fence tests. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir (Var FunId Arg Rhs Code Alt Fun Program)

/-! ## Non-recursive tail-call un-tailing for read-only callees (`unTailBorrow`) -/

mutual
def directCallees : Code → List FunId
  | .bind _ (.call g _) k => g :: directCallees k
  | .bind _ _ k => directCallees k
  | .jp _ _ _ b k => directCallees b ++ directCallees k
  | .case _ alts d => directCalleesAlts alts ++ directCalleesOpt d
  | .tcall g _ => [g]
  | .jmp .. | .ret _ | .trap => []

def directCalleesAlts : List Alt → List FunId
  | [] => []
  | .mk _ b :: rest => directCallees b ++ directCalleesAlts rest

def directCalleesOpt : Option Code → List FunId
  | none => []
  | some c => directCallees c
end

def canReachAux (adj : Src.NatMap (List FunId)) (target : FunId) :
    Nat → Src.NatSet → List FunId → Bool
  | 0, _, _ => true
  | _, _, [] => false
  | fuel + 1, seen, f :: rest =>
    if f == target then true
    else if seen.contains f then canReachAux adj target fuel seen rest
    else canReachAux adj target fuel (seen.insert f) (adj.getD f [] ++ rest)

def canReach (adj : Src.NatMap (List FunId)) (limit : Nat) (src target : FunId) : Bool :=
  canReachAux adj target limit .leaf [src]

mutual
def hasHeapCtor : Code → Bool
  | .bind _ (.ctor c _) k => c.arity > 0 || hasHeapCtor k
  | .bind _ _ k => hasHeapCtor k
  | .jp _ _ _ b k => hasHeapCtor b || hasHeapCtor k
  | .case _ alts d => hasHeapCtorAlts alts || hasHeapCtorOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def hasHeapCtorAlts : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => hasHeapCtor b || hasHeapCtorAlts rest

def hasHeapCtorOpt : Option Code → Bool
  | none => false
  | some c => hasHeapCtor c
end

mutual
def paramScrutinized (p : Var) : Code → Bool
  | .bind _ (.proj y _ _) k => y == p || paramScrutinized p k
  | .bind _ _ k => paramScrutinized p k
  | .jp _ ps _ b k => (!ps.contains p && paramScrutinized p b) || paramScrutinized p k
  | .case s alts d => s == p || paramScrutinizedAlts p alts || paramScrutinizedOpt p d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def paramScrutinizedAlts (p : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => paramScrutinized p b || paramScrutinizedAlts p rest

def paramScrutinizedOpt (p : Var) : Option Code → Bool
  | none => false
  | some c => paramScrutinized p c
end

mutual
def paramEscapes (p : Var) : Code → Bool
  | .bind _ (.ctor c as) k => (c.arity > 0 && Sink.argsHas p as) || paramEscapes p k
  | .bind _ (.prim (.arr _) as) k => Sink.argsHas p as || paramEscapes p k
  | .bind _ _ k => paramEscapes p k
  | .jp _ ps _ b k => (!ps.contains p && paramEscapes p b) || paramEscapes p k
  | .jmp _ as => Sink.argsHas p as
  | .case _ alts d => paramEscapesAlts p alts || paramEscapesOpt p d
  | .ret a => Sink.argHas p a
  | .tcall .. | .trap => false

def paramEscapesAlts (p : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => paramEscapes p b || paramEscapesAlts p rest

def paramEscapesOpt (p : Var) : Option Code → Bool
  | none => false
  | some c => paramEscapes p c
end

def readOnlyMask (P : Program) (g : FunId) : List Bool :=
  if P.exports.contains g then []
  else match P.fun? g with
  | none => []
  | some gfd =>
    if hasHeapCtor gfd.body then []
    else gfd.params.map fun (p, _) => paramScrutinized p gfd.body && !paramEscapes p gfd.body

mutual
def unTailCode (shouldUnTail : FunId → List Arg → Bool) (fresh : Var) : Code → Code
  | .bind x r k => .bind x r (unTailCode shouldUnTail fresh k)
  | .jp j ps rec b k => .jp j ps rec (unTailCode shouldUnTail fresh b) (unTailCode shouldUnTail fresh k)
  | .case s alts d => .case s (unTailAlts shouldUnTail fresh alts) (unTailOpt shouldUnTail fresh d)
  | .tcall g as =>
    if shouldUnTail g as then .bind fresh (.call g as) (.ret (.var fresh))
    else .tcall g as
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .trap => .trap

def unTailAlts (shouldUnTail : FunId → List Arg → Bool) (fresh : Var) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (unTailCode shouldUnTail fresh b) :: unTailAlts shouldUnTail fresh rest

def unTailOpt (shouldUnTail : FunId → List Arg → Bool) (fresh : Var) : Option Code → Option Code
  | none => none
  | some c => some (unTailCode shouldUnTail fresh c)
end

def unTailBorrow (P : Program) : Program :=
  let adj : Src.NatMap (List FunId) := P.funs.map fun fd => directCallees fd.body
  let roMasks : Src.NatMap (List Bool) :=
    (List.range P.size).foldl (fun m g => m.insert g (readOnlyMask P g)) .leaf
  let funs' := CafHoist.mapWithKeyAux (fun f fd =>
    let isExp := P.exports.contains f
    let pvars := fd.params.map (·.1)
    let fresh := CafHoist.freshBase fd
    let shouldUnTail (g : FunId) (as : List Arg) : Bool :=
      g != f && !canReach adj (P.size + 1) g f &&
        ((roMasks.getD g []).zip as).any fun (ro, a) =>
          ro && match a with
          | .var v => isExp || !pvars.contains v
          | _ => false
    { fd with body := unTailCode shouldUnTail fresh fd.body }) 0 1 P.funs
  { P with funs := funs' }

/-- Structural predicate over all `(key, value)` entries in a `Src.NatMap`. -/
def allWithKeyAux {α : Type} (p : Nat → α → Bool) : Nat → Nat → Src.NatMap α → Bool
  | _, _, .leaf => true
  | k, w, .node v z o =>
    (match v with | none => true | some a => p k a) &&
    allWithKeyAux p k (2 * w) z &&
    allWithKeyAux p (k + w) (2 * w) o

/-- Whether every direct callee in every function of `P` is strictly below `P.size`. -/
def allCalleesBelow (P : Program) : Bool :=
  allWithKeyAux (fun _ fd => (directCallees fd.body).all (· < P.size)) 0 1 P.funs &&
  P.exports.all (· < P.size)

/-! ## Constant 0-arity constructor / closure specialization (`SpecConstCtor`)

For any call or tail-call passing locally bound 0-arity non-`Nat` constructors (such as
defunctionalized match-continuation closures `clo#k []`, constant `Bool` flags, or `List.nil` /
`Option.none`), creates a specialized clone dropping those constant parameters and prefixing
`bind p_i (.ctor ci [])` to its body (rewriting recursive self-calls too). Downstream `SpecInline`
then collapses known-ctor `apply` dispatchers and `case`s directly and drops the dead bindings. -/

namespace SpecConstCtor

/-- Maximum number of distinct specialization masks per callee function. -/
def maxSpecsPerFun : Nat := 8

/-- Maximum total specialized clones created in one pass. -/
def maxTotalSpecs : Nat := 128

/-- Maximum callee body size eligible for specialization. -/
def maxSpecBodySz : Nat := 2500

/-- Whether `ci` is a valid 0-arity non-`Nat` constructor safe to materialize in a specialized body. -/
def isSpecCtor0 (known : Lam.Known) (ci : Fir.CtorInfo) : Bool :=
  ci.arity == 0 && ci.nscalar == 0 && ci.fieldKinds.isEmpty && SpecInline.isNonNatCtor known ci

/-- One specialization specification: specialize callee `orig` under `mask` as fresh function `specId`. -/
structure Spec where
  orig : FunId
  mask : List (Option Fir.CtorInfo)
  specId : FunId
  deriving DecidableEq

/-- Keep elements of `xs` whose corresponding `mask` entry is `none`. -/
def keepUnmasked {α : Type} : List α → List (Option Fir.CtorInfo) → List α
  | [], _ => []
  | xs, [] => xs
  | x :: xs, none :: ms => x :: keepUnmasked xs ms
  | _ :: xs, some _ :: ms => keepUnmasked xs ms

/-- Prefix `.bind p (.ctor ci [])` for each `some ci` entry in `mask`. -/
def prefixCtor0 : List (Var × Fir.Rep) → List (Option Fir.CtorInfo) → Code → Code
  | (p, _) :: ps, some ci :: ms, body => .bind p (.ctor ci []) (prefixCtor0 ps ms body)
  | _ :: ps, none :: ms, body => prefixCtor0 ps ms body
  | _, _, body => body

/-- Seed `cenv` with `p ↦ ci` for each `some ci` entry in `mask`. -/
def seedCEnv0 : List (Var × Fir.Rep) → List (Option Fir.CtorInfo) → Src.NatMap Fir.CtorInfo
  | (p, _) :: ps, some ci :: ms => (seedCEnv0 ps ms).insert p ci
  | _ :: ps, none :: ms => seedCEnv0 ps ms
  | _, _ => .leaf

/-- Update `cenv` after binding `x := r` (tracking only valid 0-arity non-`Nat` constructors). -/
def nextCEnv0 (known : Lam.Known) (cenv : Src.NatMap Fir.CtorInfo) (x : Var) :
    Rhs → Src.NatMap Fir.CtorInfo
  | .ctor ci [] => if isSpecCtor0 known ci then cenv.insert x ci else cenv.erase x
  | .arg (.var y) =>
    match cenv.get? y with
    | some ci => cenv.insert x ci
    | none => cenv.erase x
  | _ => cenv.erase x

/-- Check whether `as` matches `mask` under `cenv`. -/
def argsMatchMask (cenv : Src.NatMap Fir.CtorInfo) :
    List Arg → List (Option Fir.CtorInfo) → Bool
  | [], [] => true
  | .var v :: as, some ci :: ms => (cenv.get? v == some ci) && argsMatchMask cenv as ms
  | _ :: as, none :: ms => argsMatchMask cenv as ms
  | _, _ => false

/-- Look up the first matching specialization for `(g, as)` under `cenv`. -/
def findSpec (cenv : Src.NatMap Fir.CtorInfo) (g : FunId) (as : List Arg) :
    List Spec → Option (FunId × List Arg)
  | [] => none
  | s :: rest =>
    if s.orig == g && argsMatchMask cenv as s.mask then
      some (s.specId, keepUnmasked as s.mask)
    else
      findSpec cenv g as rest

/-- Whether `g`'s body immediately scrutinizes its `argIdx`-th parameter (e.g. a defunctionalized
`apply` dispatcher). -/
def isCaseDispatcher (P : Program) (g : FunId) (argIdx : Nat) : Bool :=
  match P.fun? g with
  | none => false
  | some gfd =>
    match gfd.params[argIdx]? with
    | none => false
    | some (q, _) =>
      match gfd.body with
      | .case s _ _ => s == q
      | _ => false

/-- Whether `p` is passed to a case-dispatcher `g` at a parameter position it switches on. -/
def argPassedToDispatcher (P : Program) (p : Var) (g : FunId) (as : List Arg) : Bool :=
  (as.zipIdx).any fun (a, i) => a == .var p && isCaseDispatcher P g i

mutual
/-- Whether parameter `p` is scrutinized by `case` (when `allowCase` is true) or passed directly
to a case-dispatcher (`apply`) in `Code`. -/
def paramDispatched (P : Program) (allowCase : Bool) (p : Var) : Code → Bool
  | .bind _ (.call g as) k => argPassedToDispatcher P p g as || paramDispatched P allowCase p k
  | .bind _ _ k => paramDispatched P allowCase p k
  | .jp _ ps _ b k =>
    (!ps.contains p && paramDispatched P allowCase p b) || paramDispatched P allowCase p k
  | .case s alts d =>
    (allowCase && s == p) || paramDispatchedAlts P allowCase p alts ||
      paramDispatchedOpt P allowCase p d
  | .tcall g as => argPassedToDispatcher P p g as
  | .jmp .. | .ret _ | .trap => false

def paramDispatchedAlts (P : Program) (allowCase : Bool) (p : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => paramDispatched P allowCase p b || paramDispatchedAlts P allowCase p rest

def paramDispatchedOpt (P : Program) (allowCase : Bool) (p : Var) : Option Code → Bool
  | none => false
  | some c => paramDispatched P allowCase p c
end

/-- Whether `p` is forwarded to a callee `g` whose corresponding parameter is passed to a
case-dispatcher (`apply`). -/
def argForwardedToDispatcher (P : Program) (p : Var) (g : FunId) (as : List Arg) : Bool :=
  (as.zipIdx).any fun (a, i) =>
    a == .var p &&
      match P.fun? g with
      | none => false
      | some gfd =>
        match gfd.params[i]? with
        | none => false
        | some (q, _) => paramDispatched P false q gfd.body

mutual
/-- Whether `p` is forwarded 1 hop to a callee that passes it to a case-dispatcher (`apply`). -/
def paramForwarded (P : Program) (p : Var) : Code → Bool
  | .bind _ (.call g as) k => argForwardedToDispatcher P p g as || paramForwarded P p k
  | .bind _ _ k => paramForwarded P p k
  | .jp _ ps _ b k => (!ps.contains p && paramForwarded P p b) || paramForwarded P p k
  | .case _ alts d => paramForwardedAlts P p alts || paramForwardedOpt P p d
  | .tcall g as => argForwardedToDispatcher P p g as
  | .jmp .. | .ret _ | .trap => false

def paramForwardedAlts (P : Program) (p : Var) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => paramForwarded P p b || paramForwardedAlts P p rest

def paramForwardedOpt (P : Program) (p : Var) : Option Code → Bool
  | none => false
  | some c => paramForwarded P p c
end

/-- Whether parameter `p` is worth specializing: directly scrutinized by `case`, passed to a
case-dispatcher (`apply`), or forwarded 1 hop to a callee that passes it to a case-dispatcher. -/
def paramWorthSpec (P : Program) (body : Code) (p : Var) : Bool :=
  paramDispatched P true p body || paramForwarded P p body

mutual
/-- Whether every recursive self-call (`.call self as` or `.tcall self as`) in `Code` passes
parameter `p` unchanged at argument position `idx`. Prevents specializing loop-variant parameters
(e.g. a toggling `Bool` flag) of self-tail-recursive loops into mutual non-tail calls. -/
def paramSelfInvariant (self : FunId) (idx : Nat) (p : Var) : Code → Bool
  | .bind _ (.call g as) k =>
    (g != self || as[idx]? == some (.var p)) && paramSelfInvariant self idx p k
  | .bind _ _ k => paramSelfInvariant self idx p k
  | .jp _ _ _ b k =>
    paramSelfInvariant self idx p b && paramSelfInvariant self idx p k
  | .case _ alts d =>
    paramSelfInvariantAlts self idx p alts && paramSelfInvariantOpt self idx p d
  | .tcall g as => g != self || as[idx]? == some (.var p)
  | .jmp .. | .ret _ | .trap => true

def paramSelfInvariantAlts (self : FunId) (idx : Nat) (p : Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    paramSelfInvariant self idx p b && paramSelfInvariantAlts self idx p rest

def paramSelfInvariantOpt (self : FunId) (idx : Nat) (p : Var) : Option Code → Bool
  | none => true
  | some c => paramSelfInvariant self idx p c
end

/-- Record a candidate `(g, mask)` if distinct and within per-function and total budgets. -/
def recordCand (acc : List (FunId × List (Option Fir.CtorInfo)))
    (g : FunId) (mask : List (Option Fir.CtorInfo)) :
    List (FunId × List (Option Fir.CtorInfo)) :=
  if acc.length ≥ maxTotalSpecs then acc
  else if acc.any (fun p => p.1 == g && p.2 == mask) then acc
  else if (acc.filter (fun p => p.1 == g)).length ≥ maxSpecsPerFun then acc
  else acc ++ [(g, mask)]

/-- Build a specialization mask for call `(g, as)` under `cenv` if profitable. -/
def tryCand (P : Program) (cenv : Src.NatMap Fir.CtorInfo) (g : FunId) (as : List Arg)
    (acc : List (FunId × List (Option Fir.CtorInfo))) :
    List (FunId × List (Option Fir.CtorInfo)) :=
  match P.fun? g with
  | none => acc
  | some gfd =>
    if as.length == gfd.params.length && gfd.body.size ≤ maxSpecBodySz &&
        SpecInline.allDistinct (gfd.params.map (·.1)) then
      let mask := ((gfd.params.zip as).zipIdx).map fun (((p, _), a), idx) =>
        match a with
        | .var v =>
          match cenv.get? v with
          | some ci =>
            if isSpecCtor0 P.known ci && paramWorthSpec P gfd.body p &&
                paramSelfInvariant g idx p gfd.body &&
                UnboxProd.varNotBound p gfd.body then
              some ci
            else none
          | none => none
        | _ => none
      if mask.any Option.isSome then recordCand acc g mask else acc
    else acc

mutual
def discoverCode (P : Program) (cenv : Src.NatMap Fir.CtorInfo)
    (acc : List (FunId × List (Option Fir.CtorInfo))) :
    Code → List (FunId × List (Option Fir.CtorInfo))
  | .bind x r k =>
    let acc := match r with
      | .call g as => tryCand P cenv g as acc
      | _ => acc
    discoverCode P (nextCEnv0 P.known cenv x r) acc k
  | .jp _ ps _ b k =>
    let acc := discoverCode P (SpecInline.eraseAll cenv ps) acc b
    discoverCode P cenv acc k
  | .case _ alts d =>
    let acc := discoverAlts P cenv acc alts
    discoverOpt P cenv acc d
  | .tcall g as => tryCand P cenv g as acc
  | .jmp .. | .ret _ | .trap => acc

def discoverAlts (P : Program) (cenv : Src.NatMap Fir.CtorInfo)
    (acc : List (FunId × List (Option Fir.CtorInfo))) :
    List Alt → List (FunId × List (Option Fir.CtorInfo))
  | [] => acc
  | .mk _ b :: rest => discoverAlts P cenv (discoverCode P cenv acc b) rest

def discoverOpt (P : Program) (cenv : Src.NatMap Fir.CtorInfo)
    (acc : List (FunId × List (Option Fir.CtorInfo))) :
    Option Code → List (FunId × List (Option Fir.CtorInfo))
  | none => acc
  | some c => discoverCode P cenv acc c
end

/-- Discover all candidate constant 0-arity constructor specializations across `P`. -/
def discoverSpecs (P : Program) : List Spec :=
  let raw := (List.range P.size).foldl (fun acc f =>
    match P.fun? f with
    | none => acc
    | some fd => discoverCode P .leaf acc fd.body) []
  (raw.zipIdx).map fun ((g, mask), idx) =>
    { orig := g, mask, specId := P.size + idx }

/-- Checked validity predicate for a list of `Spec`s in one pass. -/
def specsOk (P : Program) (specs : List Spec) : Bool :=
  !specs.isEmpty &&
  allCalleesBelow P &&
  specs.all (fun s =>
    s.orig < P.size &&
    P.size ≤ s.specId &&
    s.specId < P.size + specs.length &&
    (P.fun? s.specId).isNone &&
    s.mask.any Option.isSome &&
    s.mask.all (fun
      | none => true
      | some ci => isSpecCtor0 P.known ci) &&
    match P.fun? s.orig with
    | none => false
    | some gfd =>
      s.mask.length == gfd.params.length &&
      SpecInline.allDistinct (gfd.params.map (·.1)) &&
      (gfd.params.zip s.mask).all fun
        | ((p, _), some _) => UnboxProd.varNotBound p gfd.body
        | (_, none) => true) &&
  SpecInline.allDistinct (specs.map (·.specId))

mutual
/-- Rewrite calls and tail calls matching `specs` under `cenv`. -/
def rewriteCode (known : Lam.Known) (specs : List Spec) (cenv : Src.NatMap Fir.CtorInfo) :
    Code → Code
  | .bind x r k =>
    let r' := match r with
      | .call g as =>
        match findSpec cenv g as specs with
        | some (newId, dynAs) => .call newId dynAs
        | none => r
      | _ => r
    .bind x r' (rewriteCode known specs (nextCEnv0 known cenv x r') k)
  | .jp j ps rec b k =>
    .jp j ps rec
      (rewriteCode known specs (SpecInline.eraseAll cenv ps) b)
      (rewriteCode known specs cenv k)
  | .case s alts d =>
    .case s (rewriteAlts known specs cenv alts) (rewriteOpt known specs cenv d)
  | .tcall g as =>
    match findSpec cenv g as specs with
    | some (newId, dynAs) => .tcall newId dynAs
    | none => .tcall g as
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .trap => .trap

def rewriteAlts (known : Lam.Known) (specs : List Spec) (cenv : Src.NatMap Fir.CtorInfo) :
    List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (rewriteCode known specs cenv b) :: rewriteAlts known specs cenv rest

def rewriteOpt (known : Lam.Known) (specs : List Spec) (cenv : Src.NatMap Fir.CtorInfo) :
    Option Code → Option Code
  | none => none
  | some c => some (rewriteCode known specs cenv c)
end

/-- Build a specialized clone of `gfd` under `s` with calls rewritten against `specs`. -/
def makeSpecFun (known : Lam.Known) (specs : List Spec) (s : Spec) (gfd : Fun) : Fun :=
  let cenv0 := seedCEnv0 gfd.params s.mask
  { gfd with
    params := keepUnmasked gfd.params s.mask
    contracts := if gfd.contracts.length == gfd.params.length then keepUnmasked gfd.contracts s.mask else gfd.contracts
    body := prefixCtor0 gfd.params s.mask (rewriteCode known specs cenv0 gfd.body) }

/-- Apply a checked `specs` list in one pass. -/
def applySpecs (P : Program) (specs : List Spec) : Program :=
  let rewritten := P.funs.map fun fd => { fd with body := rewriteCode P.known specs .leaf fd.body }
  let funs' := specs.foldl (fun m s =>
    match P.fun? s.orig with
    | some gfd => m.insert s.specId (makeSpecFun P.known specs s gfd)
    | none => m) rewritten
  { P with funs := funs', size := P.size + specs.length }

/-- One pass of constant 0-arity constructor / closure specialization. -/
def step (P : Program) : Program :=
  let specs := discoverSpecs P
  let ok := specsOk P specs
  { P with
    funs := if ok then (applySpecs P specs).funs else P.funs
    size := if ok then P.size + specs.length else P.size }

/-- Run two passes to specialize chained match-continuation / higher-order helpers. -/
def run (P : Program) : Program :=
  step (step P)

end SpecConstCtor

/-! ## Unreachable non-exported function stubbing (`DeadFunStub`)

Computes the set of functions reachable from `P.exports`, verifies reachability closure, and
replaces the bodies of unreachable functions (such as dead defunctionalized `apply` dispatchers
and unspecialized clones) with `.trap`, preserving `size`, `exports`, `ctors`, `known`, and exact
same-clock semantics. -/

namespace DeadFunStub

def bfsAux (adj : Src.NatMap (List FunId)) : Nat → Src.NatSet → List FunId → Src.NatSet
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | fuel + 1, seen, f :: rest =>
    if seen.contains f then bfsAux adj fuel seen rest
    else bfsAux adj fuel (seen.insert f) (adj.getD f [] ++ rest)

/-- Check that `reach` contains all exports and is closed under `directCallees` over all functions in `P.funs`. -/
def isReachClosed (P : Program) (reach : Src.NatSet) : Bool :=
  P.exports.all (reach.contains ·) &&
  allWithKeyAux (fun f fd =>
    if !reach.contains f then true
    else (directCallees fd.body).all (reach.contains ·)) 0 1 P.funs

def applyStub (P : Program) (reach : Src.NatSet) : Program :=
  { P with
    funs := CafHoist.mapWithKeyAux (fun f fd =>
      if reach.contains f then fd else { fd with body := .trap }) 0 1 P.funs }

def run (P : Program) : Program :=
  let adj : Src.NatMap (List FunId) := P.funs.map fun fd => directCallees fd.body
  let reach := bfsAux adj (P.size * 4 + P.exports.length + 1) .leaf P.exports
  { P with funs := if isReachClosed P reach then (applyStub P reach).funs else P.funs }

end DeadFunStub

/-! ## Certified 1-constructor Tail Recursion Modulo Cons (`Trmc`)

Transforms linear recursive functions whose recursive calls are immediately wrapped in a single
non-`Nat` constructor `C [a_0, ..., r, ..., a_{k-1}]` (such as `List.append`, `List.map`,
`List.filter`, list builders, and recursive list mappers) into two O(1)-stack tail-recursive loops
(`loop1`: forward accumulate reversed spine; `loop2`: reverse accumulated spine onto the base
result). Both loops place `.reset` immediately before `.reuse`, triggering `fusedResetReuse` in
`Cfg.Rc.Inline` with zero stack frames, zero spills, and zero shell zeroing. -/

namespace Trmc

/-- One verified 1-constructor TRMC transformation target. -/
structure Spec where
  orig : FunId
  loop1Id : FunId
  loop2Id : FunId
  consCtor : Fir.CtorInfo
  nilCtor : Fir.CtorInfo
  pos : Nat
  accVar : Var
  accNext : Var
  baseRes : Var
  nilVar : Var
  deriving DecidableEq

/-- Whether `ci` is a valid positive-arity non-`Nat` constructor for TRMC accumulation. -/
def validConsCtor (P : Program) (ci : Fir.CtorInfo) (pos : Nat) : Bool :=
  0 < ci.arity && ci.arity ≤ 61 && pos < ci.arity &&
  ci.nscalar == 0 && ci.fieldKinds.length == ci.nobj &&
  ci.fieldKinds.all (· == .shared) &&
  SpecInline.isNonNatCtor P.known ci &&
  Fir.CtorInfo.ofKey P.ctors ci.key == some ci

/-- Whether `nilCtor` is a valid 0-arity non-`Nat` sentinel constructor distinct from `consKey`. -/
def validNilCtor (P : Program) (consKey : Key.CtorKey) (nilCtor : Fir.CtorInfo) : Bool :=
  nilCtor.arity == 0 && nilCtor.nscalar == 0 && nilCtor.fieldKinds.isEmpty &&
  nilCtor.key != consKey && SpecInline.isNonNatCtor P.known nilCtor &&
  Fir.CtorInfo.ofKey P.ctors nilCtor.key == some nilCtor

/-- Pick a valid 0-arity non-`Nat` sentinel constructor from `P.ctors` (preferring `List.nil`). -/
def findNilCtor (P : Program) (consKey : Key.CtorKey) : Option Fir.CtorInfo :=
  let fromTable := P.ctors.findSome? fun lc =>
    match Fir.CtorInfo.ofKey P.ctors lc.key with
    | some c => if validNilCtor P consKey c then some c else none
    | none => none
  match P.known.listNil >>= Fir.CtorInfo.ofKey P.ctors with
  | some c0 => if validNilCtor P consKey c0 then some c0 else fromTable
  | none => fromTable

/-- Find the unique index in `args` equal to `.var r` (returning `none` if 0 or >1 occurrences). -/
def findUniqueVarPos (r : Var) (args : List Arg) : Option Nat :=
  let hits := (args.zipIdx).filter fun (a, _) => a == .var r
  match hits with
  | [(_, pos)] => some pos
  | _ => none

/-- Check that every argument in `args` at index `j ≠ pos` is bound in `bound` and not `.var r`. -/
def otherArgsBound (bound : Src.NatSet) (pos : Nat) (r : Var) (args : List Arg) : Bool :=
  (args.zipIdx).all fun (a, j) =>
    if j == pos then a == .var r
    else match a with
      | .var v => v != r && bound.contains v
      | _ => true

mutual
/-- Find the first `(consCtor, pos)` TRMC leaf in `Code`. -/
def findFirstTrmc (f : FunId) : Code → Option (Fir.CtorInfo × Nat)
  | .bind r (.call g _) (.bind res (.ctor ci cargs) (.ret (.var res'))) =>
    if g == f && res == res' && r != res then
      (findUniqueVarPos r cargs).map (ci, ·)
    else none
  | .bind _ _ k => findFirstTrmc f k
  | .case _ alts d =>
    match findFirstTrmcAlts f alts with
    | some p => some p
    | none => findFirstTrmcOpt f d
  | .jp .. | .jmp .. | .ret _ | .tcall .. | .trap => none

def findFirstTrmcAlts (f : FunId) : List Alt → Option (Fir.CtorInfo × Nat)
  | [] => none
  | .mk _ b :: rest =>
    match findFirstTrmc f b with
    | some p => some p
    | none => findFirstTrmcAlts f rest

def findFirstTrmcOpt (f : FunId) : Option Code → Option (Fir.CtorInfo × Nat)
  | none => none
  | some c => findFirstTrmc f c
end

mutual
/-- Verify that `Code` is a pure 1-ctor TRMC body for `(f, arity, ci, pos)` with no `.jp`/`.jmp`
and no non-TRMC calls to `f`. Returns `(ok, hasAtLeastOneTrmcLeaf)`. -/
def checkTrmcBody (f : FunId) (arity : Nat) (ci : Fir.CtorInfo) (pos : Nat)
    (bound : Src.NatSet) : Code → Bool × Bool
  | .bind r (.call g recArgs) (.bind res (.ctor ci' cargs) (.ret (.var res'))) =>
    if g == f then
      let ok :=
        recArgs.length == arity && ci' == ci && res == res' && r != res &&
        cargs.length == ci.arity && otherArgsBound bound pos r cargs
      (ok, ok)
    else
      -- Non-self call followed by ctor+ret is just a regular prefix + base leaf!
      (true, false)
  | .bind x r k =>
    match r with
    | .call g _ =>
      if g == f then (false, false)
      else checkTrmcBody f arity ci pos (bound.insert x) k
    | _ => checkTrmcBody f arity ci pos (bound.insert x) k
  | .case _ alts d =>
    let (okA, hasA) := checkTrmcAlts f arity ci pos bound alts
    let (okD, hasD) := checkTrmcOpt f arity ci pos bound d
    (okA && okD, hasA || hasD)
  | .ret _ => (true, false)
  | .tcall g as => (if g == f then as.length == arity else true, false)
  | .trap => (true, false)
  | .jp .. | .jmp .. => (false, false)

def checkTrmcAlts (f : FunId) (arity : Nat) (ci : Fir.CtorInfo) (pos : Nat)
    (bound : Src.NatSet) : List Alt → Bool × Bool
  | [] => (true, false)
  | .mk _ b :: rest =>
    let (okB, hasB) := checkTrmcBody f arity ci pos bound b
    let (okR, hasR) := checkTrmcAlts f arity ci pos bound rest
    (okB && okR, hasB || hasR)

def checkTrmcOpt (f : FunId) (arity : Nat) (ci : Fir.CtorInfo) (pos : Nat)
    (bound : Src.NatSet) : Option Code → Bool × Bool
  | none => (true, false)
  | some c => checkTrmcBody f arity ci pos bound c
end

/-- Insert a list of variables into a `Src.NatSet`. -/
def insertVars (s : Src.NatSet) : List Var → Src.NatSet
  | [] => s
  | x :: xs => insertVars (s.insert x) xs

/-- Check whether `fd` is eligible for TRMC and return `(consCtor, nilCtor, pos)` if so. -/
def matchTrmcFun (P : Program) (f : FunId) (fd : Fun) :
    Option (Fir.CtorInfo × Fir.CtorInfo × Nat) :=
  if !(SpecInline.allDistinct (fd.params.map (·.1)) &&
       fd.params.all (fun p => p.2 == .tobj) &&
       fd.result.isDefault &&
       fd.contracts.all (·.isDefault) &&
       fd.letContracts.all (fun p => p.2.isDefault)) then
    none
  else
    match findFirstTrmc f fd.body with
    | none => none
    | some (ci, pos) =>
      if !validConsCtor P ci pos then none
      else match findNilCtor P ci.key with
      | none => none
      | some nilCtor =>
        let bound := insertVars .leaf (fd.params.map (·.1))
        let (ok, hasLeaf) := checkTrmcBody f fd.params.length ci pos bound fd.body
        if ok && hasLeaf then some (ci, nilCtor, pos) else none

/-- Discover all TRMC specifications in `P`, assigning contiguous IDs `P.size + 2*i`, `P.size + 2*i + 1`. -/
def discoverSpecs (P : Program) : List Spec :=
  let raw := (List.range P.size).filterMap fun f =>
    match P.fun? f with
    | none => none
    | some fd =>
      (matchTrmcFun P f fd).map fun (consCtor, nilCtor, pos) =>
        let base := CafHoist.freshBase fd
        (f, consCtor, nilCtor, pos, base)
  (raw.zipIdx).map fun ((f, consCtor, nilCtor, pos, base), idx) =>
    { orig := f
      loop1Id := P.size + 2 * idx
      loop2Id := P.size + 2 * idx + 1
      consCtor, nilCtor, pos
      accVar := base
      accNext := base + 1
      baseRes := base + 2
      nilVar := base + 3 }

/-- Checked validity predicate for a list of TRMC `Spec`s. -/
def specsOk (P : Program) (specs : List Spec) : Bool :=
  !specs.isEmpty &&
  allCalleesBelow P &&
  specs.all (fun s =>
    s.orig < P.size &&
    P.size ≤ s.loop1Id && s.loop1Id < P.size + 2 * specs.length &&
    P.size ≤ s.loop2Id && s.loop2Id < P.size + 2 * specs.length &&
    s.loop1Id != s.loop2Id &&
    (P.fun? s.loop1Id).isNone && (P.fun? s.loop2Id).isNone &&
    validConsCtor P s.consCtor s.pos &&
    validNilCtor P s.consCtor.key s.nilCtor &&
    match P.fun? s.orig with
    | none => false
    | some fd =>
      let base := CafHoist.freshBase fd
      s.accVar == base && s.accNext == base + 1 &&
      s.baseRes == base + 2 && s.nilVar == base + 3 &&
      SpecInline.allDistinct (fd.params.map (·.1)) &&
      fd.params.all (fun p => p.2 == .tobj) &&
      fd.result.isDefault &&
      fd.contracts.all (·.isDefault) &&
      fd.letContracts.all (fun p => p.2.isDefault) &&
      let bound := insertVars .leaf (fd.params.map (·.1))
      let (ok, hasLeaf) := checkTrmcBody s.orig fd.params.length s.consCtor s.pos bound fd.body
      ok && hasLeaf) &&
  SpecInline.allDistinct (specs.map (·.orig)) &&
  SpecInline.allDistinct (specs.flatMap fun s => [s.loop1Id, s.loop2Id])

mutual
/-- Rewrite `fd.body` into the tail-recursive accumulator loop `loop1`. -/
def rewriteLoop1 (s : Spec) : Code → Code
  | .bind r (.call g recArgs) (.bind res (.ctor ci' cargs) (.ret (.var res'))) =>
    if g == s.orig then
      .bind s.accNext (.ctor s.consCtor (cargs.set s.pos (.var s.accVar)))
        (.tcall s.loop1Id (recArgs ++ [.var s.accNext]))
    else
      .bind r (.call g recArgs)
        (.bind res (.ctor ci' cargs) (.tcall s.loop2Id [.var s.accVar, .var res']))
  | .bind x r k => .bind x r (rewriteLoop1 s k)
  | .case scrut alts d => .case scrut (rewriteLoop1Alts s alts) (rewriteLoop1Opt s d)
  | .ret a => .tcall s.loop2Id [.var s.accVar, a]
  | .tcall g as =>
    if g == s.orig then .tcall s.loop1Id (as ++ [.var s.accVar])
    else .bind s.baseRes (.call g as) (.tcall s.loop2Id [.var s.accVar, .var s.baseRes])
  | .trap => .trap
  | c => c

def rewriteLoop1Alts (s : Spec) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (rewriteLoop1 s b) :: rewriteLoop1Alts s rest

def rewriteLoop1Opt (s : Spec) : Option Code → Option Code
  | none => none
  | some c => some (rewriteLoop1 s c)
end

/-- Bind projections `2 + j := proj 0 consCtor.key j` for `j = idx .. arity - 1`, then continuation `k`. -/
def bindProjs (key : Key.CtorKey) (idx : Nat) : Nat → Code → Code
  | 0, k => k
  | rem + 1, k => .bind (2 + idx) (.proj 0 key idx) (bindProjs key (idx + 1) rem k)

/-- Build the `cons` arm of `loop2(0 = cur, 1 = base)`: project fields into `2..2+arity-1`,
rebuild `consCtor` with `base` at `pos`, and tail-call `loop2 [nextCur, nextBase]`. -/
def makeLoop2ConsBody (s : Spec) : Code :=
  let arity := s.consCtor.arity
  let ctorArgs := (List.range arity).map fun j =>
    if j == s.pos then Arg.var 1 else Arg.var (2 + j)
  let nextBase := 2 + arity
  bindProjs s.consCtor.key 0 arity
    (.bind nextBase (.ctor s.consCtor ctorArgs)
      (.tcall s.loop2Id [.var (2 + s.pos), .var nextBase]))

/-- Build the reverse-onto-base loop `loop2(0 = cur, 1 = base)`. -/
def makeLoop2Fun (s : Spec) (origFd : Fun) : Fun :=
  { key := origFd.key
    params := [(0, .tobj), (1, .tobj)]
    body := .case 0
      [ .mk s.nilCtor.key (.ret (.var 1)),
        .mk s.consCtor.key (makeLoop2ConsBody s) ]
      none
    result := .shared
    contracts := []
    letContracts := []
    vars := 3 + s.consCtor.arity
    joins := 0 }

/-- Build the forward accumulation loop `loop1(ps ++ [accVar])`. -/
def makeLoop1Fun (s : Spec) (origFd : Fun) : Fun :=
  { origFd with
    params := origFd.params ++ [(s.accVar, .tobj)]
    body := rewriteLoop1 s origFd.body
    contracts := []
    letContracts := []
    vars := s.nilVar + 1 }

/-- Build the entry wrapper body for `orig`: bind `nil0` and tail-call `loop1 (ps ++ [nil0])`. -/
def makeWrapperFun (s : Spec) (origFd : Fun) : Fun :=
  { origFd with
    body := .bind s.nilVar (.ctor s.nilCtor [])
      (.tcall s.loop1Id ((origFd.params.map fun p => .var p.1) ++ [.var s.nilVar]))
    vars := s.nilVar + 1 }

/-- Apply a checked TRMC `specs` list to `P`. -/
def applySpecs (P : Program) (specs : List Spec) : Program :=
  let funs' := specs.foldl (fun m s =>
    match P.fun? s.orig with
    | none => m
    | some fd =>
      let m := m.insert s.orig (makeWrapperFun s fd)
      let m := m.insert s.loop1Id (makeLoop1Fun s fd)
      m.insert s.loop2Id (makeLoop2Fun s fd)) P.funs
  { P with funs := funs', size := P.size + 2 * specs.length }

/-- Run certified 1-constructor TRMC over `P`. -/
def run (P : Program) : Program :=
  let specs := discoverSpecs P
  let ok := specsOk P specs
  { P with
    funs := if ok then (applySpecs P specs).funs else P.funs
    size := if ok then P.size + 2 * specs.length else P.size }

end Trmc

/-! ## Certified identical function deduplication (`DedupFun`)

After specialization and alpha-renaming, multiple specialized clones or leaf match continuations
often collapse to byte-for-byte identical `(params, body)` definitions. `DedupFun` canonicalizes
every duplicate function `f` to an earlier identical `g`, rewrites all calls/tail-calls from `f`
to `g`, and preserves `size`, `exports`, `ctors`, `known`, and exact same-clock semantics. A
following `DeadFunStub` pass stubs the now-unreachable duplicates to `.trap`. -/

namespace DedupFun

mutual
/-- Structural equality on `Fir.Code`. -/
def codeEq : Code → Code → Bool
  | .bind x1 r1 k1, .bind x2 r2 k2 => x1 == x2 && r1 == r2 && codeEq k1 k2
  | .jp j1 ps1 rec1 b1 k1, .jp j2 ps2 rec2 b2 k2 =>
    j1 == j2 && ps1 == ps2 && rec1 == rec2 && codeEq b1 b2 && codeEq k1 k2
  | .jmp j1 as1, .jmp j2 as2 => j1 == j2 && as1 == as2
  | .case s1 alts1 d1, .case s2 alts2 d2 =>
    s1 == s2 && altsEq alts1 alts2 && optEq d1 d2
  | .ret a1, .ret a2 => a1 == a2
  | .tcall g1 as1, .tcall g2 as2 => g1 == g2 && as1 == as2
  | .trap, .trap => true
  | _, _ => false

def altsEq : List Alt → List Alt → Bool
  | [], [] => true
  | .mk k1 b1 :: r1, .mk k2 b2 :: r2 => k1 == k2 && codeEq b1 b2 && altsEq r1 r2
  | _, _ => false

def optEq : Option Code → Option Code → Bool
  | none, none => true
  | some c1, some c2 => codeEq c1 c2
  | _, _ => false
end

/-- Resolve `f` through a redirect map `canon`, defaulting to `f`. -/
def resolve (canon : Src.NatMap FunId) (f : FunId) : FunId :=
  canon.getD f f

mutual
/-- Rewrite all direct `.call` and `.tcall` targets through `canon`. -/
def rewriteCode (canon : Src.NatMap FunId) : Code → Code
  | .bind x (.call g as) k => .bind x (.call (resolve canon g) as) (rewriteCode canon k)
  | .bind x r k => .bind x r (rewriteCode canon k)
  | .jp j ps rec b k => .jp j ps rec (rewriteCode canon b) (rewriteCode canon k)
  | .case s alts d => .case s (rewriteAlts canon alts) (rewriteOpt canon d)
  | .tcall g as => .tcall (resolve canon g) as
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .trap => .trap

def rewriteAlts (canon : Src.NatMap FunId) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (rewriteCode canon b) :: rewriteAlts canon rest

def rewriteOpt (canon : Src.NatMap FunId) : Option Code → Option Code
  | none => none
  | some c => some (rewriteCode canon c)
end

/-- Whether `canon` has no entries. -/
def isEmpty {α : Type} : Src.NatMap α → Bool
  | .leaf => true
  | .node .. => false

/-- Discover duplicate non-`.trap` functions in `P` with identical parameters, body, and contracts. -/
def discoverCanon (P : Program) : Src.NatMap FunId :=
  let live := (List.range P.size).filterMap fun f =>
    match P.fun? f with
    | none => none
    | some fd =>
      match fd.body with
      | .trap => none
      | _ => some (f, fd.params.length, fd.body.size, fd)
  let rec go (seen : List (FunId × Nat × Nat × Fun)) (canon : Src.NatMap FunId) :
      List (FunId × Nat × Nat × Fun) → Src.NatMap FunId
    | [] => canon
    | (f, plen, bsz, fd) :: rest =>
      match seen.find? fun (_, plen', bsz', gd) =>
        plen == plen' && bsz == bsz' &&
        fd.params == gd.params && codeEq fd.body gd.body &&
        fd.result == gd.result && fd.contracts == gd.contracts &&
        fd.letContracts == gd.letContracts with
      | some (g, _, _, _) => go seen (canon.insert f g) rest
      | none => go ((f, plen, bsz, fd) :: seen) canon rest
  go [] .leaf live

/-- Checked validity predicate: every `f ↦ g` in `canon` maps to an existing function with the
exact same `params` and `body`. -/
def canonOk (P : Program) (canon : Src.NatMap FunId) : Bool :=
  allWithKeyAux (fun f g =>
    match P.fun? f, P.fun? g with
    | some fd, some gd => fd.params == gd.params && codeEq fd.body gd.body
    | _, _ => false) 0 1 canon

/-- Apply `canon` to every function body in `P`. -/
def applyCanon (P : Program) (canon : Src.NatMap FunId) : Program :=
  { P with
    funs := CafHoist.mapWithKeyAux
      (fun _ fd => { fd with body := rewriteCode canon fd.body }) 0 1 P.funs }

/-- Run one certified deduplication pass. -/
def step (P : Program) : Program :=
  let canon := discoverCanon P
  let ok := !isEmpty canon && canonOk P canon
  { P with funs := if ok then (applyCanon P canon).funs else P.funs }

/-- Run three passes (bottom-up over leaf helpers → callers → outer wrappers; fixed-point passes
short-circuit immediately on empty `canon`). -/
def run (P : Program) : Program :=
  step (step (step P))

end DedupFun

/-- Run the certified FIR optimization pipeline (internal helper). -/
def runCore (P : Program) : Program :=
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P3 := UnboxProd.run P2
  let P4 := SpecInline.run P3
  let P5 := SpecConstCtor.run P4
  let P6 := SpecInline.run P5
  let P7 := Trmc.run P6
  let P8 := DeadFunStub.run P7
  let P9 := AlphaRename.run P8
  let P10 := DedupFun.run P9
  let P11 := DeadFunStub.run P10
  let P12 := Sink.run P11
  let P13 := NatDemand.run P12
  AlphaRename.run P13

/-- Run the certified FIR optimization pipeline, keeping `exports`, `ctors`, and `known`
definitionally equal to `P` in O(1) `whnf` steps. -/
def run (P : Program) : Program :=
  let Q := runCore P
  { P with funs := Q.funs, size := Q.size }

end IxCC.Own.Plain.FirOpt
