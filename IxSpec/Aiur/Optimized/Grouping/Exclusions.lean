import Aiur.Optimized.Grouping.Selection

/-!
# Certified Booleanity, Mutual Exclusion, and Zero-When-Off Checks (`C2`)

Executable, proved-sound checkers over a physical `Chip`'s actual constraint
list `cs : List (Polynomial F)`. Used by `Grouping.certify` to certify
intra-chip mutually-exclusive raw-packet compaction without trusting the
compiler's choice metadata or heuristics.

`ExclCtx.ofConstraints` normalizes and fingerprints `cs` once per member and
extracts certified prefix-sum exclusion cliques and choice-tree `(child, parent)`
edges once per member, so checking every compacted slot and argument word is
fast even on large chips.

Zero `sorry`, standard axioms only (`[propext, Quot.sound]` for definitions).
-/

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

/-- Structural polynomial fingerprint ignoring coefficients (same design as
`equationKey` in `Certificate.lean`). Collisions still undergo exact normal-form
equality and have no effect on soundness. -/
def polyKey : Polynomial F → UInt64
  | .const _ => 1
  | .var v => v.toUInt64 * 1099511628211 + 3
  | .add a b => ((polyKey a * 1099511628211) ^^^ polyKey b) + 5
  | .sub a b => ((polyKey a * 1099511628211) ^^^ polyKey b) + 7
  | .mul a b => ((polyKey a * 1099511628211) ^^^ polyKey b) + 11

/-! ### Constructive Structurally-Recursive Linear Normalizer

Matches `Aiur.Optimized.LinearNormalization.normalize` bit-for-bit on maximal
affine subexpressions without pulling `WellFounded`/Mathlib tactics into the
definitional closure of `Grouping.Plan`. -/

private def mergeTermWith (lid : Nat) (lv : F)
    (recTail : List (Nat × F) → List (Nat × F)) : List (Nat × F) → List (Nat × F)
  | [] => (lid, lv) :: recTail []
  | (rid, rv) :: rs =>
      if lid = rid then
        if lv + rv = 0 then recTail rs
        else (lid, lv + rv) :: recTail rs
      else if lid < rid then
        (lid, lv) :: recTail ((rid, rv) :: rs)
      else
        (rid, rv) :: mergeTermWith lid lv recTail rs

private def mergeTerms : List (Nat × F) → List (Nat × F) → List (Nat × F)
  | [], right => right
  | (lid, lv) :: ls, right => mergeTermWith lid lv (mergeTerms ls) right

private def termsDenote (terms : List (Nat × F)) (a : Nat → F) : F :=
  (terms.map fun (id, c) => c * a id).sum

private def scaleTerms (c : F) (terms : List (Nat × F)) : List (Nat × F) :=
  if c = 0 then [] else terms.map fun (id, v) => (id, c * v)

private def termsExpr : List (Nat × F) → Polynomial F
  | [] => .const 0
  | (id, c) :: rest => .add (.mul (.const c) (.var id)) (termsExpr rest)

private structure LinAffine (F : Type) where
  constant : F
  terms : List (Nat × F)

private def LinAffine.denote (f : LinAffine F) (a : Nat → F) : F :=
  termsDenote f.terms a + f.constant

private def LinAffine.add (l r : LinAffine F) : LinAffine F :=
  ⟨l.constant + r.constant, mergeTerms l.terms r.terms⟩

private def LinAffine.scale (c : F) (f : LinAffine F) : LinAffine F :=
  ⟨c * f.constant, scaleTerms c f.terms⟩

private def LinAffine.expr (f : LinAffine F) : Polynomial F :=
  Polynomial.simplify (.add (termsExpr f.terms) (.const f.constant))

private inductive LinRes (F : Type) where
  | affine (f : LinAffine F)
  | nonlinear (e : Polynomial F)

private def LinRes.expr : LinRes F → Polynomial F
  | .affine f => f.expr
  | .nonlinear e => e

private def LinRes.denote (r : LinRes F) (a : Nat → F) : F :=
  r.expr.denote a

private def LinRes.add : LinRes F → LinRes F → LinRes F
  | .affine l, .affine r => .affine (l.add r)
  | l, r => .nonlinear (.add l.expr r.expr)

private def LinRes.sub : LinRes F → LinRes F → LinRes F
  | .affine l, .affine r => .affine (l.add (r.scale (-1)))
  | l, r => .nonlinear (.sub l.expr r.expr)

private def LinRes.mul : LinRes F → LinRes F → LinRes F
  | .affine l, .affine r =>
      if l.terms.isEmpty then .affine (r.scale l.constant)
      else if r.terms.isEmpty then .affine (l.scale r.constant)
      else .nonlinear (.mul l.expr r.expr)
  | l, r => .nonlinear (.mul l.expr r.expr)

private def linNormalize : Polynomial F → LinRes F
  | .const c => .affine ⟨c, []⟩
  | .var id => .affine ⟨0, [(id, 1)]⟩
  | .add l r => (linNormalize l).add (linNormalize r)
  | .sub l r => (linNormalize l).sub (linNormalize r)
  | .mul l r => (linNormalize l).mul (linNormalize r)

/-- Constructive linear normal form matching `Polynomial.normalizeLinear`
bit-for-bit without introducing `Classical.choice`. -/
def linearNorm (p : Polynomial F) : Polynomial F :=
  (linNormalize p).expr

/-- Fixed-size power-of-two bucketed array map (`[propext, Quot.sound]`-only,
zero `Classical.choice`, O(1) lookup and update). -/
private abbrev bucketCount : Nat := 1024

private def bucketIdx (k : UInt64) : Nat :=
  k.toNat % bucketCount

private abbrev KeyMap (α : Type) := Array (List α)

private def emptyKeyMap {α : Type} : KeyMap α :=
  Array.replicate bucketCount []

private def keyMapGet {α : Type} (m : KeyMap α) (k : UInt64) : List α :=
  m[bucketIdx k]?.getD []

private def keyMapInsert {α : Type} (m : KeyMap α) (k : UInt64) (v : α) : KeyMap α :=
  let i := bucketIdx k
  m.setIfInBounds i (v :: m[i]?.getD [])

private def buildKeyMap {α : Type} (entries : List (UInt64 × α)) : KeyMap α :=
  entries.foldl (init := emptyKeyMap) fun acc (k, v) =>
    keyMapInsert acc k v

/-- Pre-normalized constraint, direct boolean, choice-parent, and certified
prefix-sum clique context for one member chip, backed by `KeyMap` hash
buckets for O(1) lookup on large chips without introducing `Classical.choice`. -/
structure ExclCtx (F : Type) where
  zeroNF : Polynomial F
  oneNF : Polynomial F
  normCs : KeyMap (Polynomial F)
  bools : KeyMap (Polynomial F)
  parents : KeyMap (Polynomial F × Polynomial F)
  cliques : List (List (UInt64 × Polynomial F))

/-- Soundness invariant of an `ExclCtx` relative to a constraint list `cs`. -/
def ExclCtx.Valid (ctx : ExclCtx F) (cs : List (Polynomial F)) : Prop :=
  ctx.zeroNF = Polynomial.normalForm (.const (0 : F)) ∧
  ctx.oneNF = Polynomial.normalForm (.const (1 : F)) ∧
  (∀ k q, q ∈ keyMapGet ctx.normCs k → ∀ a, Satisfies cs a → q.denote a = 0) ∧
  (∀ k q, q ∈ keyMapGet ctx.bools k → ∀ a, Satisfies cs a → q.denote a = 0 ∨ q.denote a = 1) ∧
  (∀ k pair, pair ∈ keyMapGet ctx.parents k → ∀ a, Satisfies cs a → pair.1.denote a ≠ 0 → pair.2.denote a ≠ 0) ∧
  (∀ clique ∈ ctx.cliques, ∀ a, Satisfies cs a →
    ∀ i j : Fin clique.length, i ≠ j →
      (clique[i]).2.denote a * (clique[j]).2.denote a = 0)

/-- Executable check that `p` vanishes on every assignment satisfying `cs`. -/
def ExclCtx.isZeroOf (ctx : ExclCtx F) (p : Polynomial F) : Bool :=
  let n := Polynomial.normalForm p
  if n == ctx.zeroNF then true
  else
    let k := polyKey n
    if (keyMapGet ctx.normCs k).any fun qn => qn == n then true
    else
      let nl := linearNorm p
      if nl == ctx.zeroNF then true
      else
        let kl := polyKey nl
        (keyMapGet ctx.normCs kl).any fun qn => qn == nl

/-- Direct check that `e` is boolean (`0` or `1`) from `ctx`. -/
def ExclCtx.isDirectBool (ctx : ExclCtx F) (e : Polynomial F) : Bool :=
  let n := Polynomial.normalForm e
  let k := polyKey n
  n == ctx.zeroNF ||
  n == ctx.oneNF ||
  (keyMapGet ctx.bools k).any (fun bn => bn == n) ||
  ctx.isZeroOf (.mul e (.sub e (.const 1))) ||
  ctx.isZeroOf (.mul (.sub e (.const 1)) e) ||
  ctx.isZeroOf (.mul e (.add e (.const (-1)))) ||
  ctx.isZeroOf (.mul (.add e (.const (-1))) e) ||
  ctx.isZeroOf (.mul e (.sub (.const 1) e)) ||
  ctx.isZeroOf (.mul (.sub (.const 1) e) e)

/-- Check whether `e₁` and `e₂` appear as distinct linearly-normalized members
of a certified mutually-exclusive clique in `ctx.cliques`. -/
def ExclCtx.isCliqueExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  if ctx.cliques.isEmpty then false
  else
    let n₁ := linearNorm e₁
    let n₂ := linearNorm e₂
    if n₁ == n₂ then false
    else
      let k₁ := polyKey n₁
      let k₂ := polyKey n₂
      ctx.cliques.any fun clique =>
        clique.any (fun (k, n) => k == k₁ && n == n₁) &&
        clique.any (fun (k, n) => k == k₂ && n == n₂)

/-- Direct check that `e₁ * e₂ = 0` follows immediately from `ctx` (either a
direct constraint or a certified prefix-sum clique). -/
def ExclCtx.isDirectExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  ctx.isZeroOf (.mul e₁ e₂) || ctx.isZeroOf (.mul e₂ e₁) || ctx.isCliqueExcl e₁ e₂

/-- Flatten a sum tree into its non-zero summands. -/
def flattenAdd : Polynomial F → List (Polynomial F)
  | .const c => if c = 0 then [] else [.const c]
  | .add a b => flattenAdd a ++ flattenAdd b
  | p => [p]

/-- Decompose an additive/subtractive polynomial into positive and negative
summands `(pos, neg)` with `(pos.map denote).sum - (neg.map denote).sum = p.denote a`
over every field `F` (including characteristic 2). -/
def splitSignedAdd : Polynomial F → List (Polynomial F) × List (Polynomial F)
  | .const c => if c = 0 then ([], []) else ([.const c], [])
  | .add a b =>
      let (pa, na) := splitSignedAdd a
      let (pb, nb) := splitSignedAdd b
      (pa ++ pb, na ++ nb)
  | .sub a b =>
      let (pa, na) := splitSignedAdd a
      let (pb, nb) := splitSignedAdd b
      (pa ++ nb, na ++ pb)
  | .mul a b =>
      match a, b with
      | .const c, x => if c = -1 then ([], [x]) else ([.mul (.const c) x], [])
      | x, .const c => if c = -1 then ([], [x]) else ([.mul x (.const c)], [])
      | x, y => ([.mul x y], [])
  | .var v => ([.var v], [])

/-- Either every polynomial in `ts` vanishes at `a`, or a unique index evaluates to `1`
while every other index evaluates to `0`. -/
private def AtMostOneActive (a : Nat → F) (ts : List (Polynomial F)) : Prop :=
  (∀ t ∈ ts, t.denote a = 0) ∨
  (∃ i : Fin ts.length, (ts[i]).denote a = 1 ∧
    ∀ j : Fin ts.length, j ≠ i → (ts[j]).denote a = 0)

/-- Single scan step for right-peel prefix-sum / pairwise exclusion: find an
element `e` in `suf` certified exclusive with either `sum rest` (prefix-sum
encoding `e * ∑ rest = 0`) or every element of `rest`, and run `cont` on `rest`. -/
def peelExclScan (excl : Polynomial F → Polynomial F → Bool)
    (cont : List (Polynomial F) → Bool) :
    List (Polynomial F) → List (Polynomial F) → Bool
  | _, [] => false
  | preRev, e :: suf =>
      let rest := preRev.reverse ++ suf
      if excl e (sum rest) || rest.all (excl e) then
        cont rest
      else
        peelExclScan excl cont (e :: preRev) suf

/-- Repeatedly peel an element certified exclusive with the sum of all remaining
elements (linear `O(K)` prefix-sum exclusion, sound over every `[Field F]`
including `F₂`) or pairwise with every remaining element. -/
def peelExclWith (excl : Polynomial F → Polynomial F → Bool) :
    Nat → List (Polynomial F) → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _ => false
  | fuel + 1, ts => peelExclScan excl (peelExclWith excl fuel) [] ts

/-- Check pairwise direct exclusion across every distinct pair in `ts`. -/
def allPairwiseDirectExcl (ctx : ExclCtx F) : List (Polynomial F) → Bool
  | [] => true
  | x :: xs => xs.all (ctx.isDirectExcl x) && allPairwiseDirectExcl ctx xs

private def isConstPoly : Polynomial F → Bool
  | .const _ => true
  | _ => false

private def isNonConstSum (ps : List (Polynomial F)) : Bool :=
  match ps with
  | [] => false
  | [p] => !isConstPoly p
  | _ => true

/-- Check that `ts` (length ≥ 2) is mutually exclusive by either direct pairwise
products or certified boolean prefix-sum right-peeling. -/
private def isExclGroup (ctx : ExclCtx F) (ts : List (Polynomial F)) : Bool :=
  ts.length ≥ 2 &&
    (allPairwiseDirectExcl ctx ts ||
      (ts.all ctx.isDirectBool && peelExclWith ctx.isDirectExcl ts.length ts.reverse))

/-- Untrusted proposal generator for candidate prefix-sum cliques of size ≥ 3
from linear coverage equations and `.mul` choice constraints. Every accepted
clique is certified by `addCertifiedClique`. -/
private def rawCliqueCandidates (cs : List (Polynomial F)) : List (List (Polynomial F)) :=
  cs.flatMap fun q =>
    let (pos, neg) := splitSignedAdd q
    let fromLin :=
      (if pos.length ≥ 3 then [pos] else []) ++
      (if neg.length ≥ 3 then [neg] else [])
    let fromMul :=
      match q with
      | .mul u v =>
          let fu := flattenAdd u
          let fv := flattenAdd v
          let c1 := if fu.length ≥ 2 then [fu ++ [v]] else []
          let c2 := if fv.length ≥ 2 then [fv ++ [u]] else []
          let (_, nu) := splitSignedAdd u
          let (_, nv) := splitSignedAdd v
          let c3 := if nu.length ≥ 2 then [u :: nu] else []
          let c4 := if nv.length ≥ 2 then [v :: nv] else []
          c1 ++ c2 ++ c3 ++ c4
      | _ => []
    fromLin ++ fromMul

private def addCertifiedClique (base : ExclCtx F)
    (acc : List (List (UInt64 × Polynomial F))) (ts : List (Polynomial F)) :
    List (List (UInt64 × Polynomial F)) :=
  if ts.length ≥ 3 && ts.all base.isDirectBool then
    let norm := ts.map fun t =>
      let n := linearNorm t
      (polyKey n, n)
    let subsumed := acc.any fun c =>
      norm.all fun (k, n) => c.any fun (ck, cn) => ck == k && cn == n
    if subsumed then acc
    else if peelExclWith base.isDirectExcl ts.length ts.reverse then
      norm :: acc
    else acc
  else acc

private def insertByLenDesc (x : List (Polynomial F)) :
    List (List (Polynomial F)) → List (List (Polynomial F))
  | [] => [x]
  | y :: ys => if x.length ≥ y.length then x :: y :: ys else y :: insertByLenDesc x ys

private def sortByLenDesc : List (List (Polynomial F)) → List (List (Polynomial F))
  | [] => []
  | x :: xs => insertByLenDesc x (sortByLenDesc xs)

/-- Extract maximal certified prefix-sum mutually-exclusive cliques of size ≥ 3
from `cs`. -/
def extractCliques (base : ExclCtx F) (cs : List (Polynomial F)) :
    List (List (UInt64 × Polynomial F)) :=
  (sortByLenDesc (rawCliqueCandidates cs)).foldl (addCertifiedClique base) []

private def extractFactorParents (ctx : ExclCtx F) (e : Polynomial F) :
    List (Polynomial F × Polynomial F) :=
  let (pe, ne) := splitSignedAdd e
  if ne.length ≥ 2 && isNonConstSum pe then
    let ts := e :: ne
    if isExclGroup ctx ts then
      let parent := sum pe
      ts.map fun c => (c, parent)
    else []
  else []

/-- Extract certified `(child, parent)` activation edges from coverage equations
(`.sub`, linearized `splitSignedAdd`, and eliminated-selector factors in `.mul`)
in `cs` where the sibling terms form a certified pairwise or prefix-sum exclusive
group. -/
def extractParents (ctx : ExclCtx F) (cs : List (Polynomial F)) :
    List (Polynomial F × Polynomial F) :=
  cs.flatMap fun q =>
    let fromSub :=
      match q with
      | .sub lhs rhs =>
          let tsL := flattenAdd lhs
          let fromL := if isExclGroup ctx tsL then tsL.map fun c => (c, rhs) else []
          let tsR := flattenAdd rhs
          let fromR := if isExclGroup ctx tsR then tsR.map fun c => (c, lhs) else []
          fromL ++ fromR
      | _ => []
    let (pos, neg) := splitSignedAdd q
    let fromLinPos :=
      if !neg.isEmpty && isExclGroup ctx pos then
        let parent := sum neg
        pos.map fun c => (c, parent)
      else []
    let fromLinNeg :=
      if !pos.isEmpty && isExclGroup ctx neg then
        let parent := sum pos
        neg.map fun c => (c, parent)
      else []
    let fromElim :=
      match q with
      | .mul u v => extractFactorParents ctx u ++ extractFactorParents ctx v
      | _ => []
    fromSub ++ fromLinPos ++ fromLinNeg ++ fromElim

/-- Check whether `a` and `b` satisfy `b = a - 1` (covering all affine forms
emitted by `simplifyConstraints`, including `(x + 1) * x = 0` and
`x * (x + (-1)) = 0`). -/
private def isPlusOne (a b : Polynomial F) : Bool :=
  let na := Polynomial.normalForm a
  let nb := Polynomial.normalForm b
  na == Polynomial.normalForm (.add nb (.const 1)) ||
  na == Polynomial.normalForm (.add (.const 1) nb) ||
  nb == Polynomial.normalForm (.add na (.const (-1))) ||
  nb == Polynomial.normalForm (.add (.const (-1)) na) ||
  nb == Polynomial.normalForm (.sub na (.const 1))

/-- Extract certified boolean expressions directly from `u * v = 0` constraints
in `cs` where `u = v + 1` or `v = u + 1`. -/
def extractDirectBools (cs : List (Polynomial F)) : List (UInt64 × Polynomial F) :=
  cs.flatMap fun q =>
    match q with
    | .mul u v =>
        let fromU :=
          if isPlusOne u v then
            let nu := Polynomial.normalForm u
            [(polyKey nu, nu)]
          else []
        let fromV :=
          if isPlusOne v u then
            let nv := Polynomial.normalForm v
            [(polyKey nv, nv)]
          else []
        fromU ++ fromV
    | _ => []

private def normEntriesFor (q : Polynomial F) : List (UInt64 × Polynomial F) :=
  let n1 := Polynomial.normalForm q
  let n2 := Polynomial.normalForm (.sub (.const 0) q)
  let nl := linearNorm q
  let base :=
    if nl == n1 then [(polyKey n1, n1), (polyKey n2, n2)]
    else [(polyKey n1, n1), (polyKey n2, n2), (polyKey nl, nl)]
  match nl with
  | .mul u v =>
      let nu := linearNorm (.mul (.const (-1)) u)
      let nv := linearNorm (.mul (.const (-1)) v)
      let m1 := linearNorm (.mul nu v)
      let m2 := linearNorm (.mul u nv)
      base ++ [(polyKey m1, m1), (polyKey m2, m2)]
  | _ =>
      let nNeg := linearNorm (.mul (.const (-1)) nl)
      base ++ [(polyKey nNeg, nNeg)]

/-- Pre-normalize and index extracted `(child, parent)` activation edges by both
`Polynomial.normalForm child` and `linearNorm child` once per chip. -/
private def indexParentEdges (edges : List (Polynomial F × Polynomial F)) :
    List (UInt64 × (Polynomial F × Polynomial F)) :=
  edges.flatMap fun (c, p) =>
    let cn := Polynomial.normalForm c
    let cl := linearNorm c
    if cl == cn then [(polyKey cn, (cn, p))]
    else [(polyKey cn, (cn, p)), (polyKey cl, (cl, p))]

/-- Build the pre-normalized exclusion context once for a chip's constraints `cs`. -/
def ExclCtx.ofConstraints (cs : List (Polynomial F)) : ExclCtx F :=
  let zeroNF := Polynomial.normalForm (.const (0 : F))
  let oneNF := Polynomial.normalForm (.const (1 : F))
  let normCs := buildKeyMap (cs.flatMap normEntriesFor)
  let bools := buildKeyMap (extractDirectBools cs)
  let base : ExclCtx F := ⟨zeroNF, oneNF, normCs, bools, emptyKeyMap, []⟩
  let cliques := extractCliques base cs
  let baseWithCliques : ExclCtx F := { base with cliques := cliques }
  let parentMap := buildKeyMap (indexParentEdges (extractParents baseWithCliques cs))
  { baseWithCliques with parents := parentMap }

private def polySeenContains (seen : KeyMap (Polynomial F))
    (p : Polynomial F) : Bool :=
  (keyMapGet seen (polyKey p)).any (fun q => q == p)

private def polySeenInsert (seen : KeyMap (Polynomial F))
    (p : Polynomial F) : KeyMap (Polynomial F) :=
  keyMapInsert seen (polyKey p) p

private def ExclCtx.parentStep (ctx : ExclCtx F) (e : Polynomial F) : List (Polynomial F) :=
  let en := Polynomial.normalForm e
  let enl := linearNorm e
  let p1 := (keyMapGet ctx.parents (polyKey en)).filterMap fun (c, p) =>
    if c == en then some p else none
  if enl == en then p1
  else
    p1 ++ (keyMapGet ctx.parents (polyKey enl)).filterMap fun (c, p) =>
      if c == enl then some p else none

private def ExclCtx.ancestorsBfs (ctx : ExclCtx F) :
    Nat → KeyMap (Polynomial F) → List (Polynomial F) →
    List (Polynomial F) → List (Polynomial F)
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | fuel + 1, seen, frontier, acc =>
      let (seen', nextRev) := frontier.foldl (init := (seen, [])) fun (s, nxt) cur =>
        (ctx.parentStep cur).foldl (init := (s, nxt)) fun (s', nxt') p =>
          let pn := Polynomial.normalForm p
          if polySeenContains s' pn then (s', nxt')
          else (polySeenInsert s' pn, p :: nxt')
      let next := nextRev.reverse
      ctx.ancestorsBfs fuel seen' next (next ++ acc)

/-- Walk up certified parent edges from `e` up to `fuel` BFS layers, deduplicating
visited nodes by `Polynomial.normalForm` so diamond DAGs and duplicate edges stay
linear instead of exponential. -/
def ExclCtx.ancestors (ctx : ExclCtx F) (fuel : Nat) (e : Polynomial F) : List (Polynomial F) :=
  let en := Polynomial.normalForm e
  ctx.ancestorsBfs fuel (polySeenInsert emptyKeyMap en) [e] [e]

/-- Recursive structural decomposition step of `isExclWith`. -/
def ExclCtx.isExclStep (ctx : ExclCtx F) (rec : Polynomial F → Polynomial F → Bool) :
    Polynomial F → Polynomial F → Bool
  | .add x y, e₂ => rec x e₂ && rec y e₂
  | e₁, .add x y => rec e₁ x && rec e₁ y
  | .mul x y, e₂ => rec x e₂ || rec y e₂
  | e₁, .mul x y => rec e₁ x || rec e₁ y
  | .sub (.const c) x, y =>
      c == 1 && Polynomial.normalForm x == Polynomial.normalForm y && ctx.isDirectBool y
  | y, .sub (.const c) x =>
      c == 1 && Polynomial.normalForm x == Polynomial.normalForm y && ctx.isDirectBool y
  | _, _ => false

/-- Recognize a syntactic complement `1 - x` in any form produced by the
compiler (`1 - x`, `(-1) * x + 1`, `1 + (-1) * x`, `x * (-1) + 1`, `1 + x * (-1)`). -/
def complementOf : Polynomial F → Option (Polynomial F)
  | .sub (.const c) x => if c = 1 then some x else none
  | .add (.mul (.const c) x) (.const d) => if c = -1 && d = 1 then some x else none
  | .add (.mul x (.const c)) (.const d) => if c = -1 && d = 1 then some x else none
  | .add (.const d) (.mul (.const c) x) => if c = -1 && d = 1 then some x else none
  | .add (.const d) (.mul x (.const c)) => if c = -1 && d = 1 then some x else none
  | _ => none

private def isComplementExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  match complementOf e₁ with
  | some x => Polynomial.normalForm x == Polynomial.normalForm e₂ && ctx.isDirectBool e₂
  | none => false

/-- Check mutual exclusion (`e₁ * e₂ = 0`) using direct constraints, certified
choice-tree ancestry, complement, sum decomposition, and product inheritance. -/
def ExclCtx.isExclWith (ctx : ExclCtx F) : Nat → Polynomial F → Polynomial F → Bool
  | 0, e₁, e₂ => ctx.isDirectExcl e₁ e₂
  | fuel + 1, e₁, e₂ =>
      if ctx.isDirectExcl e₁ e₂ then true
      else if isComplementExcl ctx e₁ e₂ || isComplementExcl ctx e₂ e₁ then true
      else
        let a₁ := ctx.ancestors 8 e₁
        let a₂ := ctx.ancestors 8 e₂
        if a₁.any (fun x => a₂.any (ctx.isDirectExcl x)) then true
        else ctx.isExclStep (ctx.isExclWith fuel) e₁ e₂

def ExclCtx.isExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  ctx.isExclWith 8 e₁ e₂

/-- Check that `e` is boolean (`0` or `1`) on every assignment satisfying `cs`. -/
def ExclCtx.isBoolWith (ctx : ExclCtx F) : Nat → Polynomial F → Bool
  | 0, e => ctx.isDirectBool e
  | fuel + 1, e =>
      if ctx.isDirectBool e then true
      else match complementOf e with
      | some x => ctx.isBoolWith fuel x
      | none => match e with
        | .add x y =>
            ctx.isBoolWith fuel x && ctx.isBoolWith fuel y && ctx.isExclWith 8 x y
        | .mul x y =>
            ctx.isBoolWith fuel x && ctx.isBoolWith fuel y
        | _ => false

def ExclCtx.isBool (ctx : ExclCtx F) (e : Polynomial F) : Bool :=
  ctx.isBoolWith 8 e

private def isZeroWhenCompOn (ctx : ExclCtx F) (e p : Polynomial F) : Bool :=
  match complementOf e with
  | some c => ctx.isExcl c p
  | none => false

/-- Check that `p` vanishes whenever `e` vanishes (`e = 0 → p = 0`) on every
assignment satisfying `cs`. Lets already-gated deg-2 lookup arguments avoid an
extra multiplication by `e` during `C2` compaction. -/
def ExclCtx.isZeroWhenOffWith (ctx : ExclCtx F) : Nat → Polynomial F → Polynomial F → Bool
  | 0, _, p => Polynomial.normalForm p == ctx.zeroNF
  | fuel + 1, e, p =>
      if Polynomial.normalForm p == ctx.zeroNF then true
      else if Polynomial.normalForm p == Polynomial.normalForm e then true
      else if isZeroWhenCompOn ctx e p then true
      else if ctx.isZeroOf (.mul (.sub (.const 1) e) p) ||
              ctx.isZeroOf (.mul p (.sub (.const 1) e)) then true
      else if (ctx.ancestors 8 p).any (fun anc => Polynomial.normalForm anc == Polynomial.normalForm e) then true
      else match p with
      | .mul x y =>
          ctx.isZeroWhenOffWith fuel e x || ctx.isZeroWhenOffWith fuel e y
      | .add x y =>
          ctx.isZeroWhenOffWith fuel e x && ctx.isZeroWhenOffWith fuel e y
      | .sub x y =>
          ctx.isZeroWhenOffWith fuel e x && ctx.isZeroWhenOffWith fuel e y
      | _ =>
          match e with
          | .add e₁ e₂ =>
              if ctx.isBoolWith 6 e₁ && ctx.isBoolWith 6 e₂ && ctx.isExclWith 8 e₁ e₂ then
                ctx.isZeroWhenOffWith fuel e₁ p || ctx.isZeroWhenOffWith fuel e₂ p
              else false
          | _ => false

def ExclCtx.isZeroWhenOff (ctx : ExclCtx F) (e p : Polynomial F) : Bool :=
  ctx.isZeroWhenOffWith 8 e p

/-- Canonical gated argument word for intra-chip raw-packet compaction (`C2`):
leaves `p` unmultiplied when `isZeroWhenOff` already proves `e = 0 → p = 0`,
and otherwise gates by `e * p`. -/
def ExclCtx.gatedWord (ctx : ExclCtx F) (e p : Polynomial F) : Polynomial F :=
  if ctx.isZeroWhenOff e p then p else Polynomial.simplify (.mul e p)

/-- Check pairwise mutual exclusion across every distinct pair using `ctx.isExcl`. -/
def ExclCtx.allPairwiseExclDirect (ctx : ExclCtx F) : List (Polynomial F) → Bool
  | [] => true
  | x :: xs => xs.all (ctx.isExcl x) && ctx.allPairwiseExclDirect xs

/-- Check mutual exclusion across `es`: either every distinct pair satisfies
`ctx.isExcl`, or `es` reduces by certified boolean prefix-sum / pairwise
right-peeling (`peelExclWith ctx.isExcl`). Sound over every field `F`
(including characteristic 2) whenever every element of `es` is boolean. -/
def ExclCtx.allPairwiseExcl (ctx : ExclCtx F) (es : List (Polynomial F)) : Bool :=
  ctx.allPairwiseExclDirect es || peelExclWith ctx.isExcl es.length es.reverse

end Aiur.Optimized.Grouping
