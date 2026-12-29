import IxCC.Fir.Semantics
import IxCC.Own.Plain.Par

/-! # Certified Zero-Arity Pure CAF Hoisting (`IxCC.Own.Plain.CafHoist`)

A pure, deterministic `Fir.Program → Fir.Program` pass run right after `Own.Plain.Sink.run`
before ownership placement (`Own.Plain.Live` / `Own.Plain.checkOwned`):

Detects closed, 0-arity, non-exported functions whose bodies are pure, acyclic, total
heap-object builders (constructor trees and `arrOfList` of statically verified `List` chains,
such as AES `sbox`/`invSbox`, BLAKE3 `iv`/`sched*`/`vkCtxBytes`, and Boyer `lemmas*`), evaluates
each such CAF **once** at entry (`F.exports`), and threads the resulting value(s) down to every
callee that needs them:
* **Direct mode** (when every function needs at most `maxDirectCafs = 6` CAFs): appends one
  extra parameter per needed CAF directly to each callee (zero boxing, zero projections).
* **Bundled mode** (when a function needs more than `maxDirectCafs` CAFs and `F.ctors` provides
  a valid 2-arity shared constructor `c2`): packs all hoisted CAFs into a balanced binary tree
  of `c2` nodes once at entry and threads a single `bundle` parameter through every callee that
  needs any CAF, projecting along the `O(log m)` tree path at each CAF call site.

Because hoisted CAF parameters are never mutated or consumed in read-only consumers,
`Own.Plain.Live` automatically infers `@borrowed` for them across the entire call graph,
eliminating all per-call allocation, `inc`, and `dec` overhead.

Semantic preservation (`CafHoist.run_sim : Sim Eq (fun k => k + 1) ...`) is proved in
`IxCC.Own.Plain.Proof.CafHoist` with zero `sorry` and zero new axioms. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.CafHoist

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Fun Program CtorInfo)

/-! ## Maximum fresh variable computation -/

def maxArgVar : Arg → Nat
  | .var x => x
  | _ => 0

def maxArgsVar : List Arg → Nat
  | [] => 0
  | a :: as => max (maxArgVar a) (maxArgsVar as)

def maxRhsVar : Rhs → Nat
  | .arg a => maxArgVar a
  | .ctor _ as | .prim _ as | .call _ as => maxArgsVar as
  | .proj x _ _ => x

mutual
def maxCodeVar : Code → Nat
  | .bind x r k => max (max x (maxRhsVar r)) (maxCodeVar k)
  | .jp _ ps _ b k => max (ps.foldl max 0) (max (maxCodeVar b) (maxCodeVar k))
  | .jmp _ as => maxArgsVar as
  | .case x alts d => max x (max (maxAltsVar alts) (maxOptVar d))
  | .ret a => maxArgVar a
  | .tcall _ as => maxArgsVar as
  | .trap => 0

def maxAltsVar : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (maxCodeVar b) (maxAltsVar rest)

def maxOptVar : Option Code → Nat
  | none => 0
  | some c => maxCodeVar c
end

/-- A variable strictly greater than `fd.vars` and every variable occurring in `fd`. -/
def freshBase (fd : Fun) : Nat :=
  let pMax := fd.params.foldl (fun m (x, _) => max m x) 0
  let lMax := fd.letContracts.foldl (fun m (x, _) => max m x) 0
  let bMax := maxCodeVar fd.body
  max fd.vars (max pMax (max lMax bMax) + 1)

/-! ## Pure, total, acyclic 0-arity CAF recognition -/

def argDefined (defined : Src.NatSet) : Arg → Bool
  | .var x => defined.contains x
  | .lit _ => true
  | .erased => true

def argsDefined (defined : Src.NatSet) : List Arg → Bool
  | [] => true
  | a :: as => argDefined defined a && argsDefined defined as

/-- Recognise a pure, acyclic, total 0-arity heap-allocating body (constructor allocations,
variable/literal moves, and `arrOfList` of a statically verified `List` chain) that allocates
at least one heap cell (`allocs = true`). Every accepted body evaluates to a unique value
in 0 clock steps for every clock `k`. -/
def isPureCafCode (lc : Option (CtorInfo × CtorInfo))
    (defined isList : Src.NatSet) (allocs : Bool) : Code → Bool
  | .bind x (.arg a) k =>
    argDefined defined a &&
      let isList' := match a with
        | .var y => if isList.contains y then isList.insert x else isList.erase x
        | _ => isList.erase x
      isPureCafCode lc (defined.insert x) isList' allocs k
  | .bind x (.ctor c args) k =>
    args.length == c.arity && argsDefined defined args &&
      let allocs' := allocs || c.arity > 0
      let isList' :=
        match lc with
        | some (nilC, consC) =>
          if c == nilC && args.isEmpty then isList.insert x
          else
            match args with
            | [_, .var tl] =>
              if c == consC && isList.contains tl then isList.insert x
              else isList.erase x
            | _ => isList.erase x
        | none => isList.erase x
      isPureCafCode lc (defined.insert x) isList' allocs' k
  | .bind x (.prim (.arr .ofList) [.var xs]) k =>
    lc.isSome && isList.contains xs &&
      isPureCafCode lc (defined.insert x) (isList.erase x) true k
  | .ret a => allocs && argDefined defined a
  | _ => false

/-- Whether function `f` in `P` is a hoistable pure total 0-arity CAF. -/
def isPureCaf (P : Program) (f : FunId) : Bool :=
  !P.exports.contains f &&
  match P.fun? f with
  | some fd =>
    fd.params.isEmpty &&
      isPureCafCode (Fir.listCtors P.ctors P.known) .leaf .leaf false fd.body
  | none => false

/-! ## Call-graph inspection -/

mutual
def directCalls : Code → List FunId
  | .bind _ (.call g _) k => g :: directCalls k
  | .bind _ _ k => directCalls k
  | .jp _ _ _ b k => directCalls b ++ directCalls k
  | .case _ alts d => directCallsAlts alts ++ directCallsOpt d
  | .tcall g _ => [g]
  | .jmp .. | .ret _ | .trap => []

def directCallsAlts : List Alt → List FunId
  | [] => []
  | .mk _ b :: rest => directCalls b ++ directCallsAlts rest

def directCallsOpt : Option Code → List FunId
  | none => []
  | some c => directCalls c
end

mutual
/-- Whether every call/tail-call of a CAF in `c` has empty argument list `[]`. -/
def cafCallsNullary (isCaf : FunId → Bool) : Code → Bool
  | .bind _ (.call g as) k => (!isCaf g || as.isEmpty) && cafCallsNullary isCaf k
  | .bind _ _ k => cafCallsNullary isCaf k
  | .jp _ _ _ b k => cafCallsNullary isCaf b && cafCallsNullary isCaf k
  | .case _ alts d => cafCallsNullaryAlts isCaf alts && cafCallsNullaryOpt isCaf d
  | .tcall g as => !isCaf g || as.isEmpty
  | .jmp .. | .ret _ | .trap => true

def cafCallsNullaryAlts (isCaf : FunId → Bool) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => cafCallsNullary isCaf b && cafCallsNullaryAlts isCaf rest

def cafCallsNullaryOpt (isCaf : FunId → Bool) : Option Code → Bool
  | none => true
  | some c => cafCallsNullary isCaf c
end

/-! ## Balanced binary tree for bundled CAFs (`> maxDirectCafs`) -/

/-- Maximum number of CAFs passed as separate direct parameters before switching to
single-parameter balanced binary tree bundling. -/
def maxDirectCafs : Nat := 6

/-- Maximum number of CAFs hoisted in bundled mode. -/
def maxBundledCafs : Nat := 64

inductive CafTree where
  | leaf (g : FunId)
  | node (left right : CafTree)
  deriving DecidableEq, Repr, Inhabited

/-- Build a balanced binary tree over a non-empty list of CAF IDs. -/
def buildCafTreeFuel : Nat → List FunId → Option CafTree
  | _, [] => none
  | _, [g] => some (.leaf g)
  | 0, g :: _ => some (.leaf g)
  | fuel + 1, gs =>
    let mid := gs.length / 2
    match buildCafTreeFuel fuel (gs.take mid), buildCafTreeFuel fuel (gs.drop mid) with
    | some l, some r => some (.node l r)
    | _, _ => none

def buildCafTree (gs : List FunId) : Option CafTree :=
  buildCafTreeFuel gs.length gs

/-- Projection path (`false` = field 0 / left, `true` = field 1 / right) to `g` in `t`. -/
def cafTreePath (g : FunId) : CafTree → Option (List Bool)
  | .leaf h => if h == g then some [] else none
  | .node l r =>
    match cafTreePath g l with
    | some p => some (false :: p)
    | none => (cafTreePath g r).map (true :: ·)

/-- Number of internal constructor nodes in a `CafTree`. -/
def cafTreeNodes : CafTree → Nat
  | .leaf _ => 0
  | .node l r => 1 + cafTreeNodes l + cafTreeNodes r

/-- Whether every leaf of `t` appears in `allCafs`. -/
def cafTreeLeavesIn (allCafs : List FunId) : CafTree → Bool
  | .leaf g => allCafs.contains g
  | .node l r => cafTreeLeavesIn allCafs l && cafTreeLeavesIn allCafs r

/-- CPS-style tree builder: emits constructor bindings for `t`, passing the root `Var` and
updated `next` fresh counter into `cont`. -/
def buildTreeCode (c2 : CtorInfo) (varOf : FunId → Nat) :
    CafTree → Nat → (Nat → Nat → Code) → Code
  | .leaf g, next, cont => cont (varOf g) next
  | .node l r, next, cont =>
    buildTreeCode c2 varOf l next fun vl next1 =>
      buildTreeCode c2 varOf r next1 fun vr next2 =>
        .bind next2 (.ctor c2 [.var vl, .var vr]) (cont next2 (next2 + 1))

/-- Emit projection chain down `path` from `cur`, binding the leaf to `dst` and continuing
with `k` (using fresh variables starting at `next`). -/
def emitProjPath (c2 : CtorInfo) (dst : Nat) (cur : Nat) :
    List Bool → Nat → Code → Code
  | [], _, k => .bind dst (.arg (.var cur)) k
  | [dir], _, k => .bind dst (.proj cur c2.key (if dir then 1 else 0)) k
  | dir :: rest, next, k =>
    .bind next (.proj cur c2.key (if dir then 1 else 0))
      (emitProjPath c2 dst next rest (next + 1) k)

/-- Count intermediate variables needed by `emitProjPath`. -/
def projPathVars : List Bool → Nat
  | [] | [_] => 0
  | _ :: rest => 1 + projPathVars rest

/-- Find a valid 2-arity shared constructor in `P.ctors` for bundling (`> maxDirectCafs` CAFs). -/
def findPairCtor (P : Program) : Option CtorInfo :=
  P.ctors.findSome? fun row =>
    if row.arity == 2 && row.key != .arr &&
        P.known.natZero != some row.key && P.known.natSucc != some row.key then
      match CtorInfo.ofKey P.ctors row.key with
      | some c => if c.arity == 2 && c.tag ≤ 0x7EFF then some c else none
      | none => none
    else none

/-! ## Hoisting plan and verification gate -/

/-- Index of `x` in `xs`. -/
def indexOf (x : FunId) : List FunId → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexOf x ys).map (· + 1)

/-- Insert `x` into a sorted deduplicated list. -/
def insertSorted (x : FunId) : List FunId → List FunId
  | [] => [x]
  | y :: ys => if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertSorted x ys

/-- Union of two sorted deduplicated lists. -/
def unionSorted : List FunId → List FunId → List FunId
  | [], ys => ys
  | x :: xs, ys => unionSorted xs (insertSorted x ys)

/-- Compute transitive needed CAFs per function via bounded fixpoint. -/
def computeNeedStep (P : Program) (cafSet : Src.NatSet) (cur : Src.NatMap (List FunId)) :
    Src.NatMap (List FunId) × Bool :=
  (List.range P.size).foldl (fun (acc, ch) f =>
    if cafSet.contains f then (acc, ch)
    else
      match P.fun? f with
      | none => (acc, ch)
      | some fd =>
        let old := cur.getD f []
        let next := (directCalls fd.body).foldl (fun s g =>
          if cafSet.contains g then insertSorted g s
          else unionSorted (cur.getD g []) s) old
        if next == old then (acc, ch) else (acc.insert f next, true)) (cur, false)

def computeNeedLoop (P : Program) (cafSet : Src.NatSet) :
    Nat → Src.NatMap (List FunId) → Src.NatMap (List FunId)
  | 0, m => m
  | fuel + 1, m =>
    let (m', ch) := computeNeedStep P cafSet m
    if ch then computeNeedLoop P cafSet fuel m' else m'

def computeNeed (P : Program) (cafSet : Src.NatSet) : Src.NatMap (List FunId) :=
  computeNeedLoop P cafSet (P.size + 1) .leaf

/-- Hoisting plan: either direct per-CAF parameters or single-parameter binary-tree bundle. -/
inductive Plan where
  | direct (cafSet : Src.NatSet) (need : Src.NatMap (List FunId))
  | bundled (cafSet : Src.NatSet) (allCafs : List FunId) (c2 : CtorInfo) (tree : CafTree)
      (usesCaf : Src.NatSet)

/-- Checked invariants guaranteeing exact `Fir.eval` simulation without trusting fixpoint logic. -/
def planOk (P : Program) : Plan → Bool
  | .direct cafSet need =>
    P.exports.all (· < P.size) &&
    -- Every marked CAF is a pure total 0-arity non-export CAF.
    (List.range P.size).all (fun f => !cafSet.contains f || isPureCaf P f) &&
    -- Every export is never called internally, every callee is in range, and every CAF call is nullary.
    (List.range P.size).all (fun f =>
      match P.fun? f with
      | none => true
      | some fd =>
        cafCallsNullary (cafSet.contains ·) fd.body &&
        (directCalls fd.body).all (fun g => !P.exports.contains g && g < P.size) &&
        (if cafSet.contains f then (need.getD f []).isEmpty
         else
           let nf := need.getD f []
           nf.all (fun c => cafSet.contains c && c < P.size) &&
           (directCalls fd.body).all fun g =>
             if cafSet.contains g then nf.contains g
             else (need.getD g []).all (nf.contains ·)))
  | .bundled cafSet allCafs c2 tree usesCaf =>
    P.exports.all (· < P.size) &&
    c2.arity == 2 &&
    P.known.natZero != some c2.key && P.known.natSucc != some c2.key &&
    cafTreeLeavesIn allCafs tree &&
    allCafs.all (fun c => cafSet.contains c && c < P.size && (cafTreePath c tree).isSome) &&
    (List.range P.size).all (fun f => !cafSet.contains f || isPureCaf P f) &&
    (List.range P.size).all (fun f =>
      match P.fun? f with
      | none => true
      | some fd =>
        cafCallsNullary (cafSet.contains ·) fd.body &&
        (directCalls fd.body).all (fun g => !P.exports.contains g && g < P.size) &&
        (if cafSet.contains f then !usesCaf.contains f
         else
           (directCalls fd.body).all fun g =>
             if cafSet.contains g then usesCaf.contains f && allCafs.contains g
             else !usesCaf.contains g || usesCaf.contains f))

/-! ## Code rewriting -/

mutual
/-- Rewrite one body in direct mode: replace `call g []` (for `g ∈ cafSet`) with
`arg (.var (base + idx))`, and append caller's CAF vars to calls/tcalls to callees needing CAFs. -/
def rewriteDirect (cafSet : Src.NatSet) (need : Src.NatMap (List FunId))
    (selfNeed : List FunId) (base : Nat) : Code → Code
  | .bind x (.call g as) k =>
    let k' := rewriteDirect cafSet need selfNeed base k
    if cafSet.contains g then
      match indexOf g selfNeed with
      | some idx => .bind x (.arg (.var (base + idx))) k'
      | none => .bind x (.call g as) k'
    else
      let gNeed := need.getD g []
      let extra := gNeed.map fun c => .var (base + (indexOf c selfNeed).getD 0)
      .bind x (.call g (as ++ extra)) k'
  | .bind x r k => .bind x r (rewriteDirect cafSet need selfNeed base k)
  | .jp j ps rec b k =>
    .jp j ps rec (rewriteDirect cafSet need selfNeed base b)
      (rewriteDirect cafSet need selfNeed base k)
  | .jmp j as => .jmp j as
  | .case x alts d =>
    .case x (rewriteDirectAlts cafSet need selfNeed base alts)
      (rewriteDirectOpt cafSet need selfNeed base d)
  | .ret a => .ret a
  | .tcall g as =>
    if cafSet.contains g then
      match indexOf g selfNeed with
      | some idx => .ret (.var (base + idx))
      | none => .tcall g as
    else
      let gNeed := need.getD g []
      let extra := gNeed.map fun c => .var (base + (indexOf c selfNeed).getD 0)
      .tcall g (as ++ extra)
  | .trap => .trap

def rewriteDirectAlts (cafSet : Src.NatSet) (need : Src.NatMap (List FunId))
    (selfNeed : List FunId) (base : Nat) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest =>
    .mk key (rewriteDirect cafSet need selfNeed base b) ::
      rewriteDirectAlts cafSet need selfNeed base rest

def rewriteDirectOpt (cafSet : Src.NatSet) (need : Src.NatMap (List FunId))
    (selfNeed : List FunId) (base : Nat) : Option Code → Option Code
  | none => none
  | some c => some (rewriteDirect cafSet need selfNeed base c)
end

/-- Prepend `base + idx := call c []` bindings for `cs` starting at `idx`. -/
def prependCafCalls (base : Nat) : Nat → List FunId → Code → Code
  | _, [], body => body
  | idx, c :: cs, body => .bind (base + idx) (.call c []) (prependCafCalls base (idx + 1) cs body)

mutual
/-- Rewrite one body in bundled mode: replace `call g []` (for `g ∈ cafSet`) with
projection chain from `bundleVar`, and append `.var bundleVar` to calls/tcalls to callees
in `usesCaf`. Thread `next` fresh variable counter so intermediate projection vars are unique. -/
def rewriteBundled (cafSet usesCaf : Src.NatSet) (c2 : CtorInfo) (tree : CafTree)
    (bundleVar : Nat) : Code → Nat → Code × Nat
  | .bind x (.call g as) k, next =>
    let (k', next1) := rewriteBundled cafSet usesCaf c2 tree bundleVar k next
    if cafSet.contains g then
      match cafTreePath g tree with
      | some path =>
        let used := projPathVars path
        (emitProjPath c2 x bundleVar path next1 k', next1 + used)
      | none => (.bind x (.call g as) k', next1)
    else
      let as' := if usesCaf.contains g then as ++ [.var bundleVar] else as
      (.bind x (.call g as') k', next1)
  | .bind x r k, next =>
    let (k', next1) := rewriteBundled cafSet usesCaf c2 tree bundleVar k next
    (.bind x r k', next1)
  | .jp j ps rec b k, next =>
    let (b', next1) := rewriteBundled cafSet usesCaf c2 tree bundleVar b next
    let (k', next2) := rewriteBundled cafSet usesCaf c2 tree bundleVar k next1
    (.jp j ps rec b' k', next2)
  | .jmp j as, next => (.jmp j as, next)
  | .case x alts d, next =>
    let (alts', next1) := rewriteBundledAlts cafSet usesCaf c2 tree bundleVar alts next
    let (d', next2) := rewriteBundledOpt cafSet usesCaf c2 tree bundleVar d next1
    (.case x alts' d', next2)
  | .ret a, next => (.ret a, next)
  | .tcall g as, next =>
    if cafSet.contains g then
      match cafTreePath g tree with
      | some path =>
        let dst := next
        let used := projPathVars path
        (emitProjPath c2 dst bundleVar path (next + 1) (.ret (.var dst)), next + 1 + used)
      | none => (.tcall g as, next)
    else
      let as' := if usesCaf.contains g then as ++ [.var bundleVar] else as
      (.tcall g as', next)
  | .trap, next => (.trap, next)

def rewriteBundledAlts (cafSet usesCaf : Src.NatSet) (c2 : CtorInfo) (tree : CafTree)
    (bundleVar : Nat) : List Alt → Nat → List Alt × Nat
  | [], next => ([], next)
  | .mk key b :: rest, next =>
    let (b', next1) := rewriteBundled cafSet usesCaf c2 tree bundleVar b next
    let (rest', next2) := rewriteBundledAlts cafSet usesCaf c2 tree bundleVar rest next1
    (.mk key b' :: rest', next2)

def rewriteBundledOpt (cafSet usesCaf : Src.NatSet) (c2 : CtorInfo) (tree : CafTree)
    (bundleVar : Nat) : Option Code → Nat → Option Code × Nat
  | none, next => (none, next)
  | some c, next =>
    let (c', next1) := rewriteBundled cafSet usesCaf c2 tree bundleVar c next
    (some c', next1)
end

/-- Apply a checked `Plan` to one function `(f, fd)`. -/
def transformFun (P : Program) (plan : Plan) (f : FunId) (fd : Fun) : Fun :=
  match plan with
  | .direct cafSet need =>
    if cafSet.contains f then fd
    else
      let ns := need.getD f []
      if ns.isEmpty then fd
      else
        let base := freshBase fd
        let body' := rewriteDirect cafSet need ns base fd.body
        if P.exports.contains f then
          { fd with
            body := prependCafCalls base 0 ns body'
            vars := base + ns.length }
        else
          let extraParams := (List.range ns.length).map fun i => (base + i, Fir.Rep.tobj)
          let extraContracts := List.replicate ns.length Ixon.V3.BinderMode.many
          { fd with
            params := fd.params ++ extraParams
            contracts := fd.contracts ++ extraContracts
            body := body'
            vars := base + ns.length }
  | .bundled cafSet allCafs c2 tree usesCaf =>
    if cafSet.contains f || !usesCaf.contains f then fd
    else
      let base := freshBase fd
      if P.exports.contains f then
        -- Allocate allCafs at `base + 0 .. base + m - 1`, build tree starting at `base + m`,
        -- then rewrite body using the tree's root variable.
        let m := allCafs.length
        let varOf (g : FunId) : Nat := base + (indexOf g allCafs).getD 0
        let afterTree := base + m + cafTreeNodes tree
        let rootVar := if cafTreeNodes tree == 0 then varOf (allCafs.headD 0) else afterTree - 1
        let (_, finalVars) := rewriteBundled cafSet usesCaf c2 tree rootVar fd.body afterTree
        let buildWith := buildTreeCode c2 varOf tree (base + m) fun rv nt =>
          (rewriteBundled cafSet usesCaf c2 tree rv fd.body nt).1
        { fd with body := prependCafCalls base 0 allCafs buildWith, vars := finalVars }
      else
        let bundleVar := base
        let (body', nextVars) := rewriteBundled cafSet usesCaf c2 tree bundleVar fd.body (base + 1)
        { fd with
          params := fd.params ++ [(bundleVar, Fir.Rep.tobj)]
          contracts := fd.contracts ++ [Ixon.V3.BinderMode.many]
          body := body'
          vars := nextVars }

/-- Map a `Src.NatMap` preserving its exact trie shape while passing each entry's key. -/
def mapWithKeyAux {α β : Type} (f : Nat → α → β) : Nat → Nat → Src.NatMap α → Src.NatMap β
  | _, _, .leaf => .leaf
  | k, w, .node v z o =>
    .node (v.map (f k)) (mapWithKeyAux f k (2 * w) z) (mapWithKeyAux f (k + w) (2 * w) o)

/-- Apply a checked `Plan` to `P`. -/
def applyPlan (P : Program) (plan : Plan) : Program :=
  { P with funs := mapWithKeyAux (transformFun P plan) 0 1 P.funs }

/-- Build a hoisting plan for `P` (or `none` if no hoistable CAFs exist or checks decline). -/
def buildPlan (P : Program) : Option Plan :=
  let cafs := (List.range P.size).filter (isPureCaf P)
  if cafs.isEmpty then none
  else
    let cafSet := cafs.foldl (fun s g => s.insert g) .leaf
    let need := computeNeed P cafSet
    let anyUsed := (List.range P.size).any fun f => !(need.getD f []).isEmpty
    if !anyUsed then none
    else
      let maxNeed := (List.range P.size).foldl (fun m f => max m (need.getD f []).length) 0
      if maxNeed ≤ maxDirectCafs then
        let plan := Plan.direct cafSet need
        if planOk P plan then some plan else none
      else
        -- Too many CAFs for direct params: bundle CAFs reachable from exports into a binary tree.
        let usedCafs := (List.range P.size).foldl (fun s f =>
          if P.exports.contains f then unionSorted (need.getD f []) s else s) []
        let activeCafs := usedCafs.take maxBundledCafs
        if activeCafs.isEmpty then none
        else
          let activeSet := activeCafs.foldl (fun s g => s.insert g) .leaf
          let need' := computeNeed P activeSet
          let usesCaf := (List.range P.size).foldl (fun s f =>
            if !(need'.getD f []).isEmpty then s.insert f else s) .leaf
          match findPairCtor P, buildCafTree activeCafs with
          | some c2, some tree =>
            let plan := Plan.bundled activeSet activeCafs c2 tree usesCaf
            if planOk P plan then some plan else none
          | _, _ => none

/-- **Entry point**: hoist pure total 0-arity CAFs in `P` to entry, preserving `exports`,
`size`, `ctors`, `known`, and exact `Fir.eval` semantics (`Own.Plain.Proof.CafHoist`). -/
def run (P : Program) : Program :=
  match buildPlan P with
  | some plan => applyPlan P plan
  | none => P

private theorem mapWithKeyAux_eq_par {α β : Type} (f : Nat → α → β) :
    ∀ (k w : Nat) (m : Src.NatMap α),
      mapWithKeyAux f k w m = Par.mapWithKeyAux f k w m
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    simp only [mapWithKeyAux, Par.mapWithKeyAux, mapWithKeyAux_eq_par f k (2 * w) z,
      mapWithKeyAux_eq_par f (k + w) (2 * w) o]

/-- Deterministic `workers`-way parallel `applyPlan`. -/
def applyPlanPar (workers : Nat) (P : Program) (plan : Plan) : Program :=
  let funs' := Par.parMapWithKeyNatMap workers (fun _ fd => fd.vars + 1)
    (transformFun P plan) P.funs
  { P with funs := funs' }

theorem applyPlan_par_eq (workers : Nat) (P : Program) (plan : Plan) :
    applyPlanPar workers P plan = applyPlan P plan := by
  unfold applyPlanPar applyPlan
  rw [Par.parMapWithKeyNatMap_eq, ← mapWithKeyAux_eq_par]

/-- Deterministic `workers`-way parallel `CafHoist.run`. -/
def runPar (workers : Nat) (P : Program) : Program :=
  match buildPlan P with
  | some plan => applyPlanPar workers P plan
  | none => P

theorem run_par_eq (workers : Nat) (P : Program) : runPar workers P = run P := by
  unfold runPar run
  cases buildPlan P with
  | none => rfl
  | some plan => exact applyPlan_par_eq workers P plan

end IxCC.Own.Plain.CafHoist
