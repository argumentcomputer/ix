import IxCC.Fir.Syntax
import IxCC.Own.Plain.PrimSig

/-! # Certified Non-Self Tail-Call Borrow Untailing (`IxCC.Own.Plain.UntailBorrow`)

A pure, total, directly-proved `Fir.Program → Fir.Program` pass run in `Own.Plain.FirOpt`
(immediately before `AlphaRename`) that eliminates asymmetric borrow poisoning caused by
non-self, acyclic tail calls passing caller-owned locals into borrowable callee parameters.

In `Own.Plain.Live.checkCallArgsBorrow`, a tail call `.tcall g args` clears callee `g`'s
parameter `k` from `@borrowed` to owned whenever `args[k]` is a variable that is neither
immediate nor derived from a borrowed parameter of the caller (for example, an `arrGet`
cache lookup, a freshly computed local, or a parameter of an exported wrapper). A single such
tail call forces `g` (e.g., a recursive structural equality predicate `hexprEqFO`, `levelEqFO`,
`keyEqArr`) to own parameter `k` at every recursive step and emit `decRef` calls on every
early exit.

`UntailBorrow` computes:
1. The direct call graph `adj` and fuel-bounded reachability `reaches adj g f` to guarantee
   strict SCC-DAG acyclicity (`g ≠ f` and `!reaches adj g f`), ensuring zero unbounded stack
   growth and preserving all self- and mutually-recursive tail calls.
2. Two borrowability bounds mirroring `Own.Plain.Live`:
   - `canBorrows` (`inferOptBorrows P adj expSet false`): upper bound on what a callee `g` may
     borrow when callers keep its parameters live (clears only exported/unique params, consuming
     array primitive arguments, and cyclic tail-call poisoning — matching `Live.lean`'s
     `onlyMoved = false` rules so a kept-live callee that allocates a temporary `List.cons` or
     jumps to an internal join point still counts as borrowable).
   - `mustBorrows` (`inferOptBorrows P adj expSet true`): conservative lower bound on what a
     caller `f` is guaranteed to borrow even if `f`'s parameters are moved (`onlyMoved = true`
     rules: clears on non-nullary `ctor`, `jmp`, `ret`, owned `call`, consuming array ops, and
     cyclic `tcall`).
3. In each function `f`, rewrites any non-self, non-exported, acyclic `.tcall g args` into
   `.bind fresh (.call g args) (.ret (.var fresh))` whenever some argument `args[k] = .var v`
   could poison a borrowable parameter `(g, k)` (`canBorrows[g][k] = true`, `v` neither
   immediate nor derived from a guaranteed-borrowed `mustBorrows[f]` parameter).

Soundness (`IxCC.Own.Plain.Proof.UntailBorrow`) proves **exact equality** of `Fir.eval` at
the exact same clock (`Sim Eq id`), preserving `size`, `exports`, `ctors`, `known`, and
`params`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UntailBorrow

open IxCC.Fir (Var FunId Arg Rhs Code Alt Fun Program)
open IxCC.Own.Plain (PrimSig ArgUse arrSig lamSig)

/-! ## Strict upper bound on variable IDs -/

def maxArgVar : Arg → Nat
  | .var x => x + 1
  | .lit _ | .erased => 0

def maxArgsVar : List Arg → Nat
  | [] => 0
  | a :: rest => max (maxArgVar a) (maxArgsVar rest)

def maxRhsVar : Rhs → Nat
  | .arg a => maxArgVar a
  | .ctor _ as | .call _ as | .prim _ as => maxArgsVar as
  | .proj x _ _ => x + 1

def maxListVar : List Var → Nat
  | [] => 0
  | x :: rest => max (x + 1) (maxListVar rest)

mutual
def maxCodeVar : Code → Nat
  | .bind x r k => max (max (x + 1) (maxRhsVar r)) (maxCodeVar k)
  | .jp _ ps _ b k => max (max (maxListVar ps) (maxCodeVar b)) (maxCodeVar k)
  | .jmp _ as | .tcall _ as => maxArgsVar as
  | .case s alts d => max (max (s + 1) (maxAltsVar alts)) (maxOptVar d)
  | .ret a => maxArgVar a
  | .trap => 0

def maxAltsVar : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => max (maxCodeVar b) (maxAltsVar rest)

def maxOptVar : Option Code → Nat
  | none => 0
  | some c => maxCodeVar c
end

def funVarBound (fd : Fun) : Nat :=
  max fd.vars (max (maxListVar (fd.params.map (·.1))) (maxCodeVar fd.body))

/-! ## Direct call graph & fuel-bounded SCC-acyclicity check -/

private def addCallee (g : FunId) (st : Src.NatSet × List FunId) : Src.NatSet × List FunId :=
  if st.1.contains g then st else (st.1.insert g, g :: st.2)

mutual
private def collectCalleesCode (st : Src.NatSet × List FunId) : Code → Src.NatSet × List FunId
  | .bind _ (.call g _) k => collectCalleesCode (addCallee g st) k
  | .bind _ _ k => collectCalleesCode st k
  | .jp _ _ _ b k => collectCalleesCode (collectCalleesCode st b) k
  | .case _ alts d => collectCalleesOpt (collectCalleesAlts st alts) d
  | .tcall g _ => addCallee g st
  | .jmp .. | .ret _ | .trap => st

private def collectCalleesAlts (st : Src.NatSet × List FunId) : List Alt → Src.NatSet × List FunId
  | [] => st
  | .mk _ b :: rest => collectCalleesAlts (collectCalleesCode st b) rest

private def collectCalleesOpt (st : Src.NatSet × List FunId) : Option Code → Src.NatSet × List FunId
  | none => st
  | some c => collectCalleesCode st c
end

/-- Direct call graph adjacency map (each function's deduplicated direct `call`/`tcall` targets). -/
def buildAdj (P : Program) : Src.NatMap (List FunId) :=
  P.funs.map fun fd => (collectCalleesCode (.leaf, []) fd.body).2

private def pushUnvisited (vis : Src.NatSet) (queue : List FunId) :
    List FunId → Src.NatSet × List FunId
  | [] => (vis, queue)
  | g :: gs =>
    if vis.contains g then pushUnvisited vis queue gs
    else pushUnvisited (vis.insert g) (g :: queue) gs

private def reachesAux (adj : Src.NatMap (List FunId)) (target : FunId) :
    Nat → Src.NatSet → List FunId → Bool
  | 0, _, _ => true
  | _, _, [] => false
  | fuel + 1, vis, cur :: rest =>
    if cur == target then true
    else
      let (vis', rest') := pushUnvisited vis rest (adj.getD cur [])
      reachesAux adj target fuel vis' rest'

/-- Whether `target` is reachable from `start` in `adj` (returns `true` conservatively if fuel
is exhausted; with `fuel = size + 1` and push-time `vis` marking, every finite graph of `size`
nodes terminates exactly). -/
def reaches (size : Nat) (adj : Src.NatMap (List FunId)) (start target : FunId) : Bool :=
  reachesAux adj target (size + 1) (Src.NatSet.insert .leaf start) [start]

/-! ## Optimistic borrowability analysis (ignoring non-self acyclic tail-call poisoning) -/

private abbrev BorrowSigs := Src.NatMap (List Bool)

private def clearBorrow (bs : BorrowSigs) (f idx : Nat) : BorrowSigs × Bool :=
  match bs.get? f with
  | none => (bs, false)
  | some mask =>
    if mask.getD idx false then (bs.insert f (mask.set idx false), true)
    else (bs, false)

private def clearVar (f : FunId) (pbrwSrc : Src.NatMap Nat) (v : Var)
    (st : BorrowSigs × Bool) : BorrowSigs × Bool :=
  match pbrwSrc.get? v with
  | some i =>
    let (bs', ch) := clearBorrow st.1 f i
    (bs', st.2 || ch)
  | none => st

private def clearArgs (f : FunId) (pbrwSrc : Src.NatMap Nat) (args : List Arg)
    (st : BorrowSigs × Bool) : BorrowSigs × Bool :=
  args.foldl (fun acc a =>
    match a with
    | .var v => clearVar f pbrwSrc v acc
    | _ => acc) st

private def selectConsumeArgs : List ArgUse → List Arg → List Arg
  | [], _ | _, [] => []
  | .consume :: us, a :: as => a :: selectConsumeArgs us as
  | _ :: us, _ :: as => selectConsumeArgs us as

private def eraseListMap {α : Type} (m : Src.NatMap α) : List Var → Src.NatMap α
  | [] => m
  | x :: xs => eraseListMap (m.erase x) xs

private def eraseListSet (s : Src.NatSet) : List Var → Src.NatSet
  | [] => s
  | x :: xs => eraseListSet (s.erase x) xs

mutual
private def refineCode (P : Program) (adj : Src.NatMap (List FunId)) (clearMoved : Bool)
    (f : FunId) (imm : Src.NatSet) (pbrwSrc : Src.NatMap Nat) (st : BorrowSigs × Bool) :
    Code → BorrowSigs × Bool
  | .bind x r k =>
    match r with
    | .arg (.var y) =>
      if imm.contains y then
        refineCode P adj clearMoved f (imm.insert x) (pbrwSrc.erase x) st k
      else
        let pbrw' := match pbrwSrc.get? y with
          | some i => pbrwSrc.insert x i
          | none => pbrwSrc.erase x
        refineCode P adj clearMoved f (imm.erase x) pbrw' st k
    | .arg _ =>
      refineCode P adj clearMoved f (imm.insert x) (pbrwSrc.erase x) st k
    | .ctor c args =>
      if c.arity == 0 then
        refineCode P adj clearMoved f (imm.insert x) (pbrwSrc.erase x) st k
      else
        let st' := if clearMoved then clearArgs f pbrwSrc args st else st
        refineCode P adj clearMoved f (imm.erase x) (pbrwSrc.erase x) st' k
    | .proj y key idx =>
      if P.known.natSucc == some key && idx == 0 then
        refineCode P adj clearMoved f (imm.erase x) (pbrwSrc.erase x) st k
      else if imm.contains y then
        refineCode P adj clearMoved f (imm.insert x) (pbrwSrc.erase x) st k
      else
        let pbrw' := match pbrwSrc.get? y with
          | some i => pbrwSrc.insert x i
          | none => pbrwSrc.erase x
        refineCode P adj clearMoved f (imm.erase x) pbrw' st k
    | .prim (.arr op) args =>
      let sig := arrSig op
      let st' := clearArgs f pbrwSrc (selectConsumeArgs sig.args args) st
      let imm' := match sig.result with
        | .imm => imm.insert x
        | _ => imm.erase x
      refineCode P adj clearMoved f imm' (pbrwSrc.erase x) st' k
    | .prim op args =>
      let imm' :=
        if (lamSig op args.length true).result == .imm then imm.insert x
        else imm.erase x
      refineCode P adj clearMoved f imm' (pbrwSrc.erase x) st k
    | .call g args =>
      let st' :=
        if clearMoved then
          let gbs := st.1.getD g []
          args.zipIdx.foldl (fun acc (a, idx) =>
            if gbs.getD idx false then acc
            else match a with
              | .var v => clearVar f pbrwSrc v acc
              | _ => acc) st
        else st
      refineCode P adj clearMoved f (imm.erase x) (pbrwSrc.erase x) st' k
  | .jp _ ps _ b k =>
    let st1 := refineCode P adj clearMoved f (eraseListSet imm ps) (eraseListMap pbrwSrc ps) st b
    refineCode P adj clearMoved f imm pbrwSrc st1 k
  | .jmp _ args => if clearMoved then clearArgs f pbrwSrc args st else st
  | .case _ alts d =>
    let st1 := refineAlts P adj clearMoved f imm pbrwSrc st alts
    refineOpt P adj clearMoved f imm pbrwSrc st1 d
  | .ret a => if clearMoved then clearArgs f pbrwSrc [a] st else st
  | .tcall g args =>
    let gbs := st.1.getD g []
    let isCyclic := g == f || reaches P.size adj g f
    args.zipIdx.foldl (fun acc (a, idx) =>
      if gbs.getD idx false then
        if isCyclic then
          match a with
          | .var v =>
            if !imm.contains v && !pbrwSrc.contains v then
              let (bs', ch) := clearBorrow acc.1 g idx
              (bs', acc.2 || ch)
            else acc
          | _ => acc
        else acc
      else if clearMoved then
        match a with
        | .var v => clearVar f pbrwSrc v acc
        | _ => acc
      else acc) st
  | .trap => st

private def refineAlts (P : Program) (adj : Src.NatMap (List FunId)) (clearMoved : Bool)
    (f : FunId) (imm : Src.NatSet) (pbrwSrc : Src.NatMap Nat) (st : BorrowSigs × Bool) :
    List Alt → BorrowSigs × Bool
  | [] => st
  | .mk _ b :: rest =>
    refineAlts P adj clearMoved f imm pbrwSrc (refineCode P adj clearMoved f imm pbrwSrc st b) rest

private def refineOpt (P : Program) (adj : Src.NatMap (List FunId)) (clearMoved : Bool)
    (f : FunId) (imm : Src.NatSet) (pbrwSrc : Src.NatMap Nat) (st : BorrowSigs × Bool) :
    Option Code → BorrowSigs × Bool
  | none => st
  | some c => refineCode P adj clearMoved f imm pbrwSrc st c
end

private def refinePass (P : Program) (adj : Src.NatMap (List FunId)) (clearMoved : Bool)
    (bs : BorrowSigs) : BorrowSigs × Bool :=
  (List.range P.size).foldl (fun st f =>
    match P.fun? f with
    | none => st
    | some fd =>
      let fbs := st.1.getD f []
      let pbrwSrc := fd.params.zipIdx.foldl (fun m ((p, _), i) =>
        if fbs.getD i false then m.insert p i else m) .leaf
      refineCode P adj clearMoved f .leaf pbrwSrc st fd.body) (bs, false)

private def refineLoop (P : Program) (adj : Src.NatMap (List FunId)) (clearMoved : Bool) :
    Nat → BorrowSigs → BorrowSigs
  | 0, bs => bs
  | fuel + 1, bs =>
    let (bs', ch) := refinePass P adj clearMoved bs
    if ch then refineLoop P adj clearMoved fuel bs' else bs'

/-- Compute borrowability signatures ignoring non-self acyclic tail calls.
When `clearMoved = false`, computes the upper bound (`canBorrows`) on parameters `Own.Plain.Live`
may borrow when callers keep them live; when `clearMoved = true`, computes the conservative lower
bound (`mustBorrows`) on parameters guaranteed borrowed even if callers move them. -/
def inferOptBorrows (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (clearMoved : Bool := true) : BorrowSigs :=
  let init : BorrowSigs := (List.range P.size).foldl (fun m f =>
    match P.fun? f with
    | none => m
    | some fd =>
      let isExp := expSet.contains f
      let mask := (List.range fd.params.length).map fun i =>
        let c := fd.contracts.getD i .many
        !isExp && !(c.isUnique && !c.isBorrowed)
      m.insert f mask) .leaf
  refineLoop P adj clearMoved 32 init

/-! ## Untailing rewrite -/

private def shouldUntail (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (optBorrows : BorrowSigs) (f : FunId) (imm pbrw : Src.NatSet)
    (g : FunId) (args : List Arg) : Bool :=
  if g == f || expSet.contains g then false
  else
    let gbs := optBorrows.getD g []
    let poisons := args.zipIdx.any fun (a, idx) =>
      gbs.getD idx false &&
      match a with
      | .var v => !imm.contains v && !pbrw.contains v
      | _ => false
    poisons && !reaches P.size adj g f

mutual
/-- Rewrite non-self acyclic borrow-poisoning `.tcall g args` into
`.bind next (.call g args) (.ret (.var next))`. -/
def rewriteCode (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (optBorrows : BorrowSigs) (f : FunId) (imm pbrw : Src.NatSet) (next : Nat) :
    Code → Code × Nat
  | .bind x r k =>
    let (imm', pbrw') := match r with
      | .arg (.var y) =>
        if imm.contains y then (imm.insert x, pbrw.erase x)
        else if pbrw.contains y then (imm.erase x, pbrw.insert x)
        else (imm.erase x, pbrw.erase x)
      | .arg _ => (imm.insert x, pbrw.erase x)
      | .ctor c _ =>
        if c.arity == 0 then (imm.insert x, pbrw.erase x)
        else (imm.erase x, pbrw.erase x)
      | .proj y key idx =>
        if P.known.natSucc == some key && idx == 0 then (imm.erase x, pbrw.erase x)
        else if imm.contains y then (imm.insert x, pbrw.erase x)
        else if pbrw.contains y then (imm.erase x, pbrw.insert x)
        else (imm.erase x, pbrw.erase x)
      | .prim (.arr op) _ =>
        match (arrSig op).result with
        | .imm => (imm.insert x, pbrw.erase x)
        | _ => (imm.erase x, pbrw.erase x)
      | .prim op args =>
        if (lamSig op args.length true).result == .imm then (imm.insert x, pbrw.erase x)
        else (imm.erase x, pbrw.erase x)
      | .call _ _ => (imm.erase x, pbrw.erase x)
    let (k', next') := rewriteCode P adj expSet optBorrows f imm' pbrw' next k
    (.bind x r k', next')
  | .jp j ps rec b k =>
    let (b', next1) :=
      rewriteCode P adj expSet optBorrows f (eraseListSet imm ps) (eraseListSet pbrw ps) next b
    let (k', next2) := rewriteCode P adj expSet optBorrows f imm pbrw next1 k
    (.jp j ps rec b' k', next2)
  | .case x alts d =>
    let (alts', next1) := rewriteAlts P adj expSet optBorrows f imm pbrw next alts
    let (d', next2) := rewriteOpt P adj expSet optBorrows f imm pbrw next1 d
    (.case x alts' d', next2)
  | .tcall g args =>
    if shouldUntail P adj expSet optBorrows f imm pbrw g args then
      (.bind next (.call g args) (.ret (.var next)), next + 1)
    else
      (.tcall g args, next)
  | c => (c, next)

def rewriteAlts (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (optBorrows : BorrowSigs) (f : FunId) (imm pbrw : Src.NatSet) (next : Nat) :
    List Alt → List Alt × Nat
  | [] => ([], next)
  | .mk key b :: rest =>
    let (b', next1) := rewriteCode P adj expSet optBorrows f imm pbrw next b
    let (rest', next2) := rewriteAlts P adj expSet optBorrows f imm pbrw next1 rest
    (.mk key b' :: rest', next2)

def rewriteOpt (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (optBorrows : BorrowSigs) (f : FunId) (imm pbrw : Src.NatSet) (next : Nat) :
    Option Code → Option Code × Nat
  | none => (none, next)
  | some c =>
    let (c', next1) := rewriteCode P adj expSet optBorrows f imm pbrw next c
    (some c', next1)
end

/-- Transform one FIR function `f`, preserving parameters, contracts, and updating `vars`. -/
def rewriteFun (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (canBorrows mustBorrows : BorrowSigs) (f : FunId) (fd : Fun) : Fun :=
  let fbs := mustBorrows.getD f []
  let pbrw0 := fd.params.zipIdx.foldl (fun s ((p, _), i) =>
    if fbs.getD i false then s.insert p else s) .leaf
  let (body', next') := rewriteCode P adj expSet canBorrows f .leaf pbrw0 (funVarBound fd) fd.body
  { fd with body := body', vars := max fd.vars next' }

def mapWithKeyAux {α β : Type} (f : Nat → α → β) :
    Nat → Nat → Src.NatMap α → Src.NatMap β
  | _, _, .leaf => .leaf
  | k, w, .node v z o =>
    .node (v.map (f k)) (mapWithKeyAux f k (2 * w) z) (mapWithKeyAux f (k + w) (2 * w) o)

/-- Run `UntailBorrow` across every function in a FIR program. -/
def run (P : Program) : Program :=
  let adj := buildAdj P
  let expSet := P.exports.foldl (fun s f => s.insert f) .leaf
  let canBorrows := inferOptBorrows P adj expSet false
  let mustBorrows := inferOptBorrows P adj expSet true
  { P with funs := mapWithKeyAux (rewriteFun P adj expSet canBorrows mustBorrows) 0 1 P.funs }

end IxCC.Own.Plain.UntailBorrow
