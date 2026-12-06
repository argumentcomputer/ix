import IxCC.Own.Plain.AlphaRename

/-! # Certified Pre-Loop Array Alias & Join-Parameter Promotion (`IxCC.Own.Plain.PreLoopAlias`)

A small, general, total `Fir.Program → Fir.Program` pass run right before `AlphaRename` in
`Own.Plain.FirOpt`, composed of two exact-clock (`Sim Eq id`) transformations:

1. **Join-captured mutated-array promotion (`promoteJoinCaps`):** For every non-recursive join
   `jp j ps false body k` that captures a variable `c` flowing into `arrSet` (directly or
   transitively through `.arg` chains, inner joins, or mutating callees) and not shadowed in `k`,
   promotes `c` from a captured variable into an explicit parameter `c'` of `j` and passes `c` at
   every `.jmp j` in `k`. Because `Own.Plain.Owned` and `Cfg.Rc.ArrayUniq` propagate static
   `@unique` on explicit join parameters (via `inferJUniq`) rather than captured variables, this
   preserves `@unique` across bounds-check and `if`-expression join points with zero runtime checks.
2. **Pre-loop / pre-mutating-call SSA alias insertion (`wrapAliases`):**
   - For every recursive join `jp j ps true body k` whose parameter `p_i` flows to `arrSet` in
     `body`, at every non-recursive `.jmp j args` in `k` passing `.var a` at position `i`, inserts
     a fresh SSA alias binding `a_u := .arg (.var a)` and passes `a_u` to `j`.
   - For every mutating function `g` (self-recursive, multi-`arrSet`, or transitively mutating), at
     every non-self call/tcall to `g` passing `.var a` at a mutated position `i` — and at self
     calls/tcalls when `a` comes from a `.proj` binding (which is never statically `@unique`) —
     inserts a fresh SSA alias binding `a_u := .arg (.var a)` and passes `a_u` to `g`.

Both passes preserve `exports`/`size`/`ctors`/`known` and exact-clock semantics (`Sim Eq id`,
proved in `IxCC.Own.Plain.Proof.PreLoopAlias`), giving `Own.Plain.Live` SSA-clean sites to emit
`.ensureUnique a_u a` only when `a` is not already statically `@unique`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.PreLoopAlias

open IxCC.Fir

/-! ## Maximum variable bound -/

def maxArgVar : Arg → Nat
  | .var x => x + 1
  | .lit _ | .erased => 0

def maxArgsVar (as : List Arg) : Nat :=
  as.foldl (fun m a => max m (maxArgVar a)) 0

def maxRhsVar : Rhs → Nat
  | .arg a => maxArgVar a
  | .ctor _ as | .call _ as | .prim _ as => maxArgsVar as
  | .proj x _ _ => x + 1

def maxListVar (xs : List Var) : Nat :=
  xs.foldl (fun m x => max m (x + 1)) 0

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

/-! ## Untrusted mutation & interprocedural call-graph analysis -/

/-- Structural trie union on `Src.NatSet`. -/
def natSetUnion : Src.NatSet → Src.NatSet → Src.NatSet
  | .leaf, b => b
  | a, .leaf => a
  | .node va za oa, .node vb zb ob =>
    .node (va <|> vb) (natSetUnion za zb) (natSetUnion oa ob)

/-- Collect keys from a `Src.NatSet` in deterministic trie order. -/
def natSetToListAux : Src.NatSet → Nat → Nat → List Var → List Var
  | .leaf, _, _, acc => acc
  | .node v z o, k, w, acc =>
    let acc := natSetToListAux o (k + w) (2 * w) acc
    let acc := natSetToListAux z k (2 * w) acc
    match v with
    | some () => k :: acc
    | none => acc

def natSetToList (s : Src.NatSet) : List Var :=
  natSetToListAux s 0 1 []

/-- Add `.var v` arguments at `true` positions of `mask` into `acc`. -/
def addMaskedArgVars : List Bool → List Arg → Src.NatSet → Src.NatSet
  | true :: ms, .var v :: as, acc => addMaskedArgVars ms as (Src.NatSet.insert acc v)
  | _ :: ms, _ :: as, acc => addMaskedArgVars ms as acc
  | _, _, acc => acc

mutual
/-- Collect variables in `seeds` (or transitively copied from `seeds`) that are passed
as the array target of `Lam.Prim.arr .set`. Returns `true` iff any tracked var is mutated. -/
def mutatesAny (tracked : Src.NatSet) : Code → Bool
  | .bind x r k =>
    match r with
    | .prim (.arr .set) (.var a :: _) =>
      if tracked.contains a then true else mutatesAny tracked k
    | .arg (.var a) =>
      let tracked' := if tracked.contains a then Src.NatSet.insert tracked x else tracked
      mutatesAny tracked' k
    | _ => mutatesAny tracked k
  | .jp _ _ _ b k => mutatesAny tracked b || mutatesAny tracked k
  | .case _ alts d => mutatesAnyAlts tracked alts || mutatesAnyOpt tracked d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def mutatesAnyAlts (tracked : Src.NatSet) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => mutatesAny tracked b || mutatesAnyAlts tracked rest

def mutatesAnyOpt (tracked : Src.NatSet) : Option Code → Bool
  | none => false
  | some c => mutatesAny tracked c
end

mutual
/-- Single-pass linear bottom-up collection of all free variables of `c` that flow (directly,
through `.arg` copies, through join arguments, or through calls/tcalls to functions in `muts`)
into the array operand of an `arrSet`. -/
def mutVarsCode (muts : Src.NatMap (List Bool)) (jMut : Src.NatMap (List Bool)) : Code → Src.NatSet
  | .bind x r k =>
    let mk := mutVarsCode muts jMut k
    let mk' := mk.erase x
    match r with
    | .prim (.arr .set) (.var a :: _) => Src.NatSet.insert mk' a
    | .arg (.var a) => if mk.contains x then Src.NatSet.insert mk' a else mk'
    | .call g args => addMaskedArgVars (muts.getD g []) args mk'
    | _ => mk'
  | .jp j ps _ b k =>
    let mb := mutVarsCode muts (jMut.erase j) b
    let mask := ps.map fun p => mb.contains p
    let jMutK := if mask.any id then jMut.insert j mask else jMut.erase j
    let mk := mutVarsCode muts jMutK k
    let mbFree := ps.foldl (fun s p => s.erase p) mb
    natSetUnion mbFree mk
  | .jmp j args => addMaskedArgVars (jMut.getD j []) args .leaf
  | .tcall g args => addMaskedArgVars (muts.getD g []) args .leaf
  | .case _ alts d => natSetUnion (mutVarsAlts muts jMut alts) (mutVarsOpt muts jMut d)
  | .ret _ | .trap => .leaf

def mutVarsAlts (muts : Src.NatMap (List Bool)) (jMut : Src.NatMap (List Bool)) : List Alt → Src.NatSet
  | [] => .leaf
  | .mk _ b :: rest => natSetUnion (mutVarsCode muts jMut b) (mutVarsAlts muts jMut rest)

def mutVarsOpt (muts : Src.NatMap (List Bool)) (jMut : Src.NatMap (List Bool)) : Option Code → Src.NatSet
  | none => .leaf
  | some c => mutVarsCode muts jMut c
end

mutual
/-- Whether `c` contains a call or tail-call to `g`. -/
def callsFun (g : FunId) : Code → Bool
  | .bind _ (.call f _) k => f == g || callsFun g k
  | .bind _ _ k => callsFun g k
  | .jp _ _ _ b k => callsFun g b || callsFun g k
  | .case _ alts d => callsFunAlts g alts || callsFunOpt g d
  | .tcall f _ => f == g
  | .jmp .. | .ret _ | .trap => false

def callsFunAlts (g : FunId) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => callsFun g b || callsFunAlts g rest

def callsFunOpt (g : FunId) : Option Code → Bool
  | none => false
  | some c => callsFun g c
end

mutual
/-- Count `arrSet` sites in `c`. -/
def countArrSets : Code → Nat
  | .bind _ (.prim (.arr .set) _) k => 1 + countArrSets k
  | .bind _ _ k => countArrSets k
  | .jp _ _ _ b k => countArrSets b + countArrSets k
  | .case _ alts d => countArrSetsAlts alts + countArrSetsOpt d
  | .jmp .. | .ret _ | .tcall .. | .trap => 0

def countArrSetsAlts : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => countArrSets b + countArrSetsAlts rest

def countArrSetsOpt : Option Code → Nat
  | none => 0
  | some c => countArrSets c
end

mutual
/-- Whether `c` calls or tail-calls any function in `muts` (other than `self`). -/
def callsOtherMut (self : FunId) (muts : Src.NatMap (List Bool)) : Code → Bool
  | .bind _ (.call g _) k => (g != self && muts.contains g) || callsOtherMut self muts k
  | .bind _ _ k => callsOtherMut self muts k
  | .jp _ _ _ b k => callsOtherMut self muts b || callsOtherMut self muts k
  | .case _ alts d => callsOtherMutAlts self muts alts || callsOtherMutOpt self muts d
  | .tcall g _ => g != self && muts.contains g
  | .jmp .. | .ret _ | .trap => false

def callsOtherMutAlts (self : FunId) (muts : Src.NatMap (List Bool)) : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => callsOtherMut self muts b || callsOtherMutAlts self muts rest

def callsOtherMutOpt (self : FunId) (muts : Src.NatMap (List Bool)) : Option Code → Bool
  | none => false
  | some c => callsOtherMut self muts c
end

/-- One interprocedural fixpoint sweep updating `muts` with transitively mutated parameter masks. -/
def allMutStep (P : Program) (muts : Src.NatMap (List Bool)) : Src.NatMap (List Bool) × Bool :=
  (List.range P.size).foldl (init := (muts, false)) fun (m, ch) g =>
    match P.fun? g with
    | none => (m, ch)
    | some fd =>
      let mv := mutVarsCode m .leaf fd.body
      let mask := fd.params.map fun (p, _) => mv.contains p
      if mask.any id then
        if m.get? g == some mask then (m, ch)
        else (m.insert g mask, true)
      else (m, ch)

def allMutFix (P : Program) : Nat → Src.NatMap (List Bool) → Src.NatMap (List Bool)
  | 0, muts => muts
  | fuel + 1, muts =>
    let (muts', ch) := allMutStep P muts
    if ch then allMutFix P fuel muts' else muts'

/-- Program-wide map from every `FunId` whose parameter(s) flow into `arrSet` (directly or
transitively) to its mutated parameter mask. -/
def programAllMutMasks (P : Program) : Src.NatMap (List Bool) :=
  allMutFix P 16 .leaf

/-- For a function `fd` (with ID `g`), its mask of parameters mutated by `arrSet` if `g` is
self-recursive; empty if `g` is not self-recursive or mutates no parameter. -/
def selfMutMask (g : FunId) (fd : Fun) : List Bool :=
  if callsFun g fd.body then
    let mask := fd.params.map fun (p, _) => mutatesAny (Src.NatSet.insert .leaf p) fd.body
    if mask.any id then mask else []
  else []

/-- Program-wide map from mutating `FunId`s worthy of call-site alias wrapping (self-recursive
mutators, multi-`arrSet` helpers, or functions transitively calling mutators) to their mutated
parameter masks. -/
def programMutMasks (P : Program) : Src.NatMap (List Bool) :=
  let allMut := programAllMutMasks P
  (List.range P.size).foldl (init := .leaf) fun m g =>
    match P.fun? g, allMut.get? g with
    | some fd, some mask =>
      if mask.any id &&
          (callsFun g fd.body || 2 ≤ countArrSets fd.body || callsOtherMut g allMut fd.body) then
        m.insert g mask
      else m
    | _, _ => m

/-! ## Pass 1: Certified join-captured mutated-array promotion -/

mutual
/-- Whether `x` is never bound (by `.bind` or `.jp` parameters) anywhere in `c`. -/
def notShadowed (x : Var) : Code → Bool
  | .bind y _ k => y != x && notShadowed x k
  | .jp _ ps _ b k => !ps.contains x && notShadowed x b && notShadowed x k
  | .case _ alts d => notShadowedAlts x alts && notShadowedOpt x d
  | .jmp .. | .ret _ | .tcall .. | .trap => true

def notShadowedAlts (x : Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => notShadowed x b && notShadowedAlts x rest

def notShadowedOpt (x : Var) : Option Code → Bool
  | none => true
  | some c => notShadowed x c
end

/-- Allocate strictly fresh parameter variables starting at `next` for each promoted capture. -/
def allocFresh (next : Nat) : List Var → List (Var × Var) × Nat
  | [] => ([], next)
  | c :: rest =>
    let (pairs, next') := allocFresh (next + 1) rest
    ((c, next) :: pairs, next')

def substVar (subst : Src.NatMap Var) (x : Var) : Var :=
  subst.getD x x

def substArg (subst : Src.NatMap Var) : Arg → Arg
  | .var x => .var (substVar subst x)
  | .lit l => .lit l
  | .erased => .erased

def substRhs (subst : Src.NatMap Var) : Rhs → Rhs
  | .arg a => .arg (substArg subst a)
  | .ctor c as => .ctor c (as.map (substArg subst))
  | .call g as => .call g (as.map (substArg subst))
  | .proj x ck i => .proj (substVar subst x) ck i
  | .prim op as => .prim op (as.map (substArg subst))

mutual
/-- Promote captured mutated variables of non-recursive `.jp`s into explicit join parameters,
renaming references inside join bodies via `subst` and appending original variables at `.jmp`
sites via `jExtra`. -/
def promoteCode (base : Nat) (muts : Src.NatMap (List Bool)) (jMut : Src.NatMap (List Bool))
    (defined : Src.NatSet) (subst : Src.NatMap Var) (jExtra : Src.NatMap (List Var))
    (next : Nat) : Code → Code × Nat
  | .bind x r k =>
    let r' := substRhs subst r
    let (k', next1) := promoteCode base muts jMut (Src.NatSet.insert defined x) (subst.erase x) jExtra next k
    (.bind x r' k', next1)
  | .jp j ps rec b k =>
    let definedB := ps.foldl (fun s p => Src.NatSet.insert s p) defined
    let substCleared := ps.foldl (fun m p => m.erase p) subst
    let mb := mutVarsCode muts (jMut.erase j) b
    let mask := ps.map fun p => mb.contains p
    let jMutK := if mask.any id then jMut.insert j mask else jMut.erase j
    if rec then
      let (b', next1) := promoteCode base muts (jMut.erase j) definedB substCleared (jExtra.insert j []) next b
      let (k', next2) := promoteCode base muts jMutK defined subst (jExtra.insert j []) next1 k
      (.jp j ps true b' k', next2)
    else
      let mbFree := ps.foldl (fun s p => s.erase p) mb
      let caps := ((natSetToList mbFree).filter fun c =>
        decide (c < base) && defined.contains c && !ps.contains c && notShadowed c k).take 8
      let (pairs, next1) := allocFresh next caps
      let ps' := ps ++ pairs.map (·.2)
      let substB := pairs.foldl (fun m (c, c') => m.insert c c') substCleared
      let (b', next2) := promoteCode base muts (jMut.erase j) definedB substB jExtra next1 b
      let (k', next3) := promoteCode base muts jMutK defined subst (jExtra.insert j caps) next2 k
      (.jp j ps' false b' k', next3)
  | .jmp j as =>
    let as' := as.map (substArg subst) ++ (jExtra.getD j []).map (fun c => .var (substVar subst c))
    (.jmp j as', next)
  | .case s alts d =>
    let s' := substVar subst s
    let (alts', next1) := promoteAlts base muts jMut defined subst jExtra next alts
    let (d', next2) := promoteOpt base muts jMut defined subst jExtra next1 d
    (.case s' alts' d', next2)
  | .ret a => (.ret (substArg subst a), next)
  | .tcall g as => (.tcall g (as.map (substArg subst)), next)
  | .trap => (.trap, next)

def promoteAlts (base : Nat) (muts : Src.NatMap (List Bool)) (jMut : Src.NatMap (List Bool))
    (defined : Src.NatSet) (subst : Src.NatMap Var) (jExtra : Src.NatMap (List Var))
    (next : Nat) : List Alt → List Alt × Nat
  | [] => ([], next)
  | .mk key b :: rest =>
    let (b', next1) := promoteCode base muts jMut defined subst jExtra next b
    let (rest', next2) := promoteAlts base muts jMut defined subst jExtra next1 rest
    (.mk key b' :: rest', next2)

def promoteOpt (base : Nat) (muts : Src.NatMap (List Bool)) (jMut : Src.NatMap (List Bool))
    (defined : Src.NatSet) (subst : Src.NatMap Var) (jExtra : Src.NatMap (List Var))
    (next : Nat) : Option Code → Option Code × Nat
  | none => (none, next)
  | some c =>
    let (c', next1) := promoteCode base muts jMut defined subst jExtra next c
    (some c', next1)
end

/-- Promote captured mutated arrays in one function body, updating `fd.vars`. -/
def promoteFun (muts : Src.NatMap (List Bool)) (_ : FunId) (fd : Fun) : Fun :=
  let base := funVarBound fd
  let defined0 := fd.params.foldl (fun s (p, _) => Src.NatSet.insert s p) .leaf
  let (body', next') := promoteCode base muts .leaf defined0 .leaf .leaf base fd.body
  { fd with body := body', vars := next' }

/-- Pass 1: run join-captured mutated-array promotion across all functions in `P`. -/
def promoteJoinCaps (P : Program) : Program :=
  let muts := programAllMutMasks P
  { P with funs := AlphaRename.mapWithKeyAux (promoteFun muts) 0 1 P.funs }

/-! ## Pass 2: Fresh alias wrapping transform -/

/-- For each `true` position in `mask` holding `.var a`, allocate a fresh variable from `next`
and record `(fresh, a)` in the binding prefix. -/
def wrapArgs (next : Nat) : List Bool → List Arg → List (Var × Var) × List Arg × Nat
  | true :: ms, .var a :: rest =>
    let (bs, as', next') := wrapArgs (next + 1) ms rest
    ((next, a) :: bs, .var next :: as', next')
  | _ :: ms, a :: rest =>
    let (bs, as', next') := wrapArgs next ms rest
    (bs, a :: as', next')
  | [], rest => ([], rest, next)
  | _, [] => ([], [], next)

/-- Restrict `mask` for a self-call/tcall to argument positions holding a `.proj`-derived variable
(never statically `@unique`, so wrapping outside tight loops enables `@unique` on the parameter). -/
def maskForSelf (projVars : Src.NatSet) : List Bool → List Arg → List Bool
  | true :: ms, .var a :: rest => projVars.contains a :: maskForSelf projVars ms rest
  | _ :: ms, _ :: rest => false :: maskForSelf projVars ms rest
  | _, _ => []

/-- Prepend pure variable-copy bindings `.bind v (.arg (.var a))`. -/
def wrapBinds : List (Var × Var) → Code → Code
  | [], k => k
  | (v, a) :: rest, k => .bind v (.arg (.var a)) (wrapBinds rest k)

mutual
/-- Rewrite `c` inserting fresh pre-loop `.arg (.var a)` aliases before non-recursive jumps into
mutating recursive `jp`s, before non-self calls/tcalls to mutating functions, and before self
calls/tcalls passing a `.proj`-derived variable at a mutated position. -/
def rewriteCode (self : FunId) (fMasks : Src.NatMap (List Bool)) (jMasks : Src.NatMap (List Bool))
    (projVars : Src.NatSet) (next : Nat) : Code → Code × Nat
  | .bind x (.call g as) k =>
    let (k', next1) := rewriteCode self fMasks jMasks (projVars.erase x) next k
    let rawMask := fMasks.getD g []
    let mask := if g == self then maskForSelf projVars rawMask as else rawMask
    if !mask.any id then
      (.bind x (.call g as) k', next1)
    else
      let (bs, as', next2) := wrapArgs next1 mask as
      (wrapBinds bs (.bind x (.call g as') k'), next2)
  | .bind x (.proj y ck i) k =>
    let (k', next1) := rewriteCode self fMasks jMasks (Src.NatSet.insert projVars x) next k
    (.bind x (.proj y ck i) k', next1)
  | .bind x (.arg (.var y)) k =>
    let pv' := if projVars.contains y then Src.NatSet.insert projVars x else projVars.erase x
    let (k', next1) := rewriteCode self fMasks jMasks pv' next k
    (.bind x (.arg (.var y)) k', next1)
  | .bind x r k =>
    let (k', next1) := rewriteCode self fMasks jMasks (projVars.erase x) next k
    (.bind x r k', next1)
  | .jp j ps rec b k =>
    -- Inside `b`, `j` is recursive, so remove `j` from `jMasks` (never wrap recursive back-jumps!).
    let pvB := ps.foldl (fun s p => s.erase p) projVars
    let (b', next1) := rewriteCode self fMasks (jMasks.erase j) pvB next b
    let jMasksK :=
      if rec then
        let mb := mutVarsCode fMasks .leaf b
        let mask := ps.map fun p => mb.contains p
        if mask.any id then jMasks.insert j mask else jMasks.erase j
      else jMasks.erase j
    let (k', next2) := rewriteCode self fMasks jMasksK projVars next1 k
    (.jp j ps rec b' k', next2)
  | .jmp j as =>
    let mask := jMasks.getD j []
    if !mask.any id then (.jmp j as, next)
    else
      let (bs, as', next1) := wrapArgs next mask as
      (wrapBinds bs (.jmp j as'), next1)
  | .tcall g as =>
    let rawMask := fMasks.getD g []
    let mask := if g == self then maskForSelf projVars rawMask as else rawMask
    if !mask.any id then (.tcall g as, next)
    else
      let (bs, as', next1) := wrapArgs next mask as
      (wrapBinds bs (.tcall g as'), next1)
  | .case s alts d =>
    let (alts', next1) := rewriteAlts self fMasks jMasks projVars next alts
    let (d', next2) := rewriteOpt self fMasks jMasks projVars next1 d
    (.case s alts' d', next2)
  | .ret a => (.ret a, next)
  | .trap => (.trap, next)

def rewriteAlts (self : FunId) (fMasks : Src.NatMap (List Bool)) (jMasks : Src.NatMap (List Bool))
    (projVars : Src.NatSet) (next : Nat) : List Alt → List Alt × Nat
  | [] => ([], next)
  | .mk key b :: rest =>
    let (b', next1) := rewriteCode self fMasks jMasks projVars next b
    let (rest', next2) := rewriteAlts self fMasks jMasks projVars next1 rest
    (.mk key b' :: rest', next2)

def rewriteOpt (self : FunId) (fMasks : Src.NatMap (List Bool)) (jMasks : Src.NatMap (List Bool))
    (projVars : Src.NatSet) (next : Nat) : Option Code → Option Code × Nat
  | none => (none, next)
  | some c =>
    let (c', next1) := rewriteCode self fMasks jMasks projVars next c
    (some c', next1)
end

/-- Transform one function, updating `fd.vars` to cover any allocated fresh alias variables. -/
def rewriteFun (fMasks : Src.NatMap (List Bool)) (f : FunId) (fd : Fun) : Fun :=
  let start := funVarBound fd
  let (body', next') := rewriteCode f fMasks .leaf .leaf start fd.body
  { fd with body := body', vars := next' }

/-- Pass 2: run pre-loop / pre-mutating-call alias wrapping across all functions in `P`. -/
def wrapAliases (P : Program) : Program :=
  let fMasks := programMutMasks P
  { P with funs := AlphaRename.mapWithKeyAux (rewriteFun fMasks) 0 1 P.funs }

/-- Run `PreLoopAlias` (join-captured promotion followed by alias wrapping) across `P`. -/
def run (P : Program) : Program :=
  wrapAliases (promoteJoinCaps P)

end IxCC.Own.Plain.PreLoopAlias
