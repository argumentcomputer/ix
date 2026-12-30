import Aiur.Tiling.Poly
import Aiur.Optimized.Activation
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Boolean enables, checked (definitions & executable checker)

LogUp's field balance is read as integer counts only if every send and memory
enable is `0` or `1` on every row (`Bridge.Boolean`). `checkEnables c` and
`checkChipEnables c` decide certificates for that from the chip's own
constraints. Soundness theorems live in `Aiur.Tiling.EnablesProofs`.
-/

namespace Aiur.Tiling.Bridge

open Aiur.Circuit
open Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]

/-- Every send and memory enable of the activated chip is boolean on the row:
the assumption under which LogUp's field balance is read as integer counts
(`Optimized/EndToEnd.lean`). -/
def Boolean (c : Chip F) (w : Var → F) : Prop :=
  (∀ s ∈ (Activation.compile c).sends, s.enable.denote w = 0 ∨ s.enable.denote w = 1) ∧
    ∀ m ∈ (Activation.compile c).memory, m.enable.denote w = 0 ∨ m.enable.denote w = 1

/-- `e·(e − 1)`. -/
def boolExpr (e : ArithExpr F) : ArithExpr F := .mul e (.sub e (.const 1))

/-- Some constraint of `cs` is identical to `±e·(e − 1)`, or `e` is identically `0` or `1`. -/
def boolDirect (cs : List (ArithExpr F)) (e : ArithExpr F) : Bool :=
  Poly.Identical (Poly.ofExpr e) ([] : Poly F) || Poly.Identical (Poly.ofExpr e) (Poly.const 1) ||
    cs.any fun c => Poly.Identical (Poly.ofExpr c) (Poly.ofExpr (boolExpr e)) ||
      Poly.Identical (Poly.ofExpr c) (Poly.ofExpr (.sub e (.mul e e)))

def boolCert (cs : List (ArithExpr F)) : ArithExpr F → Bool
  | .mul x y => boolDirect cs (.mul x y) || (boolCert cs x && boolCert cs y)
  | .sub x y => boolDirect cs (.sub x y) ||
      (Poly.Identical (Poly.ofExpr x) (Poly.const 1) && boolCert cs y)
  | e => boolDirect cs e

/-- `e` with the variable `v` replaced by the constant `k`. -/
def substVar (v : Var) (k : F) : ArithExpr F → ArithExpr F
  | .const c => .const c
  | .var u => if u = v then .const k else .var u
  | .add x y => .add (substVar v k x) (substVar v k y)
  | .sub x y => .sub (substVar v k x) (substVar v k y)
  | .mul x y => .mul (substVar v k x) (substVar v k y)

/-- The variables of a nested sum `v₀ + (v₁ + …)` of variables. -/
def addVars : ArithExpr F → Option (List Var)
  | .var v => some [v]
  | .add x y => do return (← addVars x) ++ (← addVars y)
  | _ => none

def varsOf : ArithExpr F → List Var
  | .var v => [v]
  | .const _ => []
  | .add x y | .sub x y | .mul x y => varsOf x ++ varsOf y

def sumExpr (vs : List Var) : ArithExpr F := vs.foldr (fun v acc => .add (.var v) acc) (.const 0)

/-- `e` is a sum of distinct variables, all among the variables `J` of some
constraint, where every variable of `J` and the sum of `J` are certified
boolean and `|J| < bound`: at most one variable of `J` is `1`, so a partial sum
is `0` or `1`. This is the one-hot shape of match-arm selectors. -/
def boolSum (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  match addVars e with
  | none => false
  | some I => decide I.Nodup && cs.any fun c =>
      let J := (varsOf c).dedup
      I.all (· ∈ J) && J.all (fun j => boolDirect cs (.var j)) && boolDirect cs (sumExpr J) &&
        decide (J.length < bound)

/-- The sum `v₀ + (v₁ + …)` of a nonempty variable list, as `addVars` reads it. -/
def addOf : List Var → ArithExpr F
  | [] => .const 0
  | [v] => .var v
  | v :: vs => .add (.var v) (addOf vs)

/-- `e` is identical (as a polynomial) to a one-hot partial sum `Σ I` or to its
complement `1 − Σ I`, where `I` are the variables of `e` and `Σ I` passes
`boolSum`. This is the shape of a default match arm's selector. -/
def boolLinear (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  let I := (varsOf e).dedup
  !I.isEmpty && boolSum cs bound (addOf I) &&
    (Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (addOf I)) ||
      Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (.sub (.const 1) (addOf I))))

/-- The certified-boolean variables near `e`: the variables of `e` and of
every constraint sharing a variable with `e`, kept if `boolDirect` certifies
them. -/
def boolVars (cs : List (ArithExpr F)) (e : ArithExpr F) : List Var :=
  let E := (varsOf e).dedup
  let near := cs.filter fun c => (varsOf c).any (· ∈ E)
  (E ++ near.flatMap varsOf).dedup.filter fun v => boolDirect cs (.var v)

/-- The 0/1 assignment that is `1` exactly on `S`. -/
def indicator (S : List Var) (v : Var) : F := if v ∈ S then 1 else 0

/-- Case analysis over at most `2^12` assignments: every variable of `e` is
among the certified-boolean variables `V` near it, and on every 0/1
assignment of `V` satisfying the constraints over `V` alone, `e` is `0` or
`1`. -/
def boolEnum (cs : List (ArithExpr F)) (e : ArithExpr F) : Bool :=
  let V := boolVars cs e
  let C := cs.filter fun c => (varsOf c).all (· ∈ V)
  decide (V.length ≤ 12) && (varsOf e).all (· ∈ V) &&
    V.sublists.all fun S =>
      !(C.all fun c => decide (c.denote (indicator S) = 0)) ||
        decide (e.denote (indicator S) = 0) || decide (e.denote (indicator S) = 1)

def boolAny (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  boolCert cs e || boolSum cs bound e || boolLinear cs bound e || boolEnum cs e

/-- `boolAny`, or a split on the row selector `sel`: some constraint is
identical to `(1 − sel)·e`, so `e = 0` unless `sel = 1`, and `e` with `sel := 1`
is certified. This is the shape of an activated enable whose source enable has
a nonzero constant term (`Activation.polynomial`, `Activation.silent`). -/
def boolCertAt (cs : List (ArithExpr F)) (bound : Nat) (sel : Var) (e : ArithExpr F) : Bool :=
  boolAny cs bound e ||
    ((cs.any fun c => Poly.Identical (Poly.ofExpr c) (Poly.ofExpr (.mul (.sub (.const 1) (.var sel)) e))) &&
      boolAny cs bound (substVar sel 1 e))

/-- Every send and memory enable of the activated chip is certified boolean by
the activated chip's constraints. `bound` is a `SmallCast` bound of the field. -/
def checkEnables (bound : Nat) (c : Chip F) : Bool :=
  let a := Activation.compile c
  a.sends.all (fun s => boolCertAt a.constraints bound c.numVars s.enable) &&
    a.memory.all (fun m => boolCertAt a.constraints bound c.numVars m.enable)

/-- Syntactic degree upper bound of an arithmetic expression. -/
def exprDegree : ArithExpr F → Nat
  | .const _ => 0
  | .var _ => 1
  | .add x y | .sub x y => max (exprDegree x) (exprDegree y)
  | .mul x y => exprDegree x + exprDegree y

/-- Extract coefficients `(c0, c1, c2)` of a polynomial that is at most quadratic
in the single variable `v`. -/
def extractQuad (v : Var) : Poly F → Option (F × F × F)
  | [] => some (0, 0, 0)
  | (m, k) :: rest => do
      let (c0, c1, c2) ← extractQuad v rest
      if m == [] then some (c0 + k, c1, c2)
      else if m == [v] then some (c0, c1 + k, c2)
      else if m == [v, v] then some (c0, c1, c2 + k)
      else none

/-- Whether `c0 + c1·x + c2·x² = 0` forces `x ∈ {0, 1}` (or is unsatisfiable). -/
def forcesBoolQuad (c0 c1 c2 : F) : Bool :=
  if c2 != 0 then c0 == 0 && c2 + c1 == 0
  else if c1 != 0 then c0 == 0 || c1 + c0 == 0
  else c0 != 0

private inductive SingleVarState
  | zero
  | one (v : Var)
  | many

private def singleVarAux : SingleVarState → ArithExpr F → SingleVarState
  | .many, _ => .many
  | st, .const _ => st
  | .zero, .var v => .one v
  | .one u, .var v => if u == v then .one u else .many
  | st, .add x y | st, .sub x y | st, .mul x y =>
      match singleVarAux st x with
      | .many => .many
      | st' => singleVarAux st' y

private def singleVar? (c : ArithExpr F) : Option Var :=
  match singleVarAux .zero c with
  | .one v => some v
  | _ => none

/-- If a univariate constraint of degree at most 3 forces its sole variable into
`{0, 1}`, return that variable. Short-circuits on the second distinct variable
in `O(1)` without allocating `varsOf c`. -/
def univarBoolVar (c : ArithExpr F) : Option Var :=
  match singleVar? c with
  | some v =>
      if exprDegree c ≤ 3 then
        match extractQuad v (Poly.norm (Poly.ofExpr c)) with
        | some (c0, c1, c2) => if forcesBoolQuad c0 c1 c2 then some v else none
        | none => none
      else none
  | none => none

/-- Denotation of an affine form `(terms, const)`. -/
def affineDenote (w : Var → F) (a : List (Var × F) × F) : F :=
  (a.1.map fun t => t.2 * w t.1).sum + a.2

/-- Negate all term coefficients of an affine term list. -/
def negTerms (ts : List (Var × F)) : List (Var × F) :=
  ts.map fun t => (t.1, -t.2)

/-- Scale all coefficients and the constant term of an affine form by `s`. -/
def scaleAffine (s : F) (a : List (Var × F) × F) : List (Var × F) × F :=
  (a.1.map fun t => (t.1, s * t.2), s * a.2)

private def splitTerms : List (Var × F) → List (Var × F) × List (Var × F)
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let (a, b) := splitTerms rest
      (x :: a, y :: b)

omit [Field F] [DecidableEq F] in
private theorem splitTerms_lengths : ∀ zs : List (Var × F),
    (splitTerms zs).1.length ≤ zs.length ∧ (splitTerms zs).2.length ≤ zs.length
  | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | [_] => ⟨Nat.le_refl _, Nat.zero_le _⟩
  | _ :: _ :: rest => by
      have ih := splitTerms_lengths rest
      simp only [splitTerms, List.length_cons]
      omega

private def mergeTerms : List (Var × F) → List (Var × F) → List (Var × F)
  | [], ys => ys
  | xs, [] => xs
  | (v1, k1) :: xs, (v2, k2) :: ys =>
      if v1 ≤ v2 then (v1, k1) :: mergeTerms xs ((v2, k2) :: ys)
      else (v2, k2) :: mergeTerms ((v1, k1) :: xs) ys

private def mergeSortTerms : List (Var × F) → List (Var × F)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      let sp := splitTerms rest
      mergeTerms (mergeSortTerms (x :: sp.1)) (mergeSortTerms (y :: sp.2))
termination_by zs => zs.length
decreasing_by
  all_goals
    have h := splitTerms_lengths rest
    simp only [List.length_cons]
    omega

private def coalesceTerms : List (Var × F) → List (Var × F)
  | [] => []
  | [(v, k)] => if k = 0 then [] else [(v, k)]
  | (v1, k1) :: (v2, k2) :: rest =>
      if v1 = v2 then coalesceTerms ((v1, k1 + k2) :: rest)
      else if k1 = 0 then coalesceTerms ((v2, k2) :: rest)
      else (v1, k1) :: coalesceTerms ((v2, k2) :: rest)
termination_by xs => xs.length

private def isStrictAscTerms : List (Var × F) → Bool
  | [] => true
  | [(_, k)] => k != 0
  | (v1, k1) :: (v2, k2) :: rest =>
      k1 != 0 && decide (v1 < v2) && isStrictAscTerms ((v2, k2) :: rest)

/-- Sort and coalesce an affine term list in `O(n log n)`, with an `O(n)`
fast path for already-sorted or reversed-sorted sums (e.g., prefix totals). -/
def normalizeTerms (ts : List (Var × F)) : List (Var × F) :=
  if isStrictAscTerms ts then ts
  else
    let rev := ts.reverse
    if isStrictAscTerms rev then rev
    else coalesceTerms (mergeSortTerms ts)

private def constVal? : ArithExpr F → Option F
  | .const c => some c
  | _ => none

/-- Flatten an affine expression into an unsorted `(terms, const)` accumulator
in `O(|e|)` time (single `cons` per variable, zero quadratic insertion). -/
def collectAffineTerms (scale : F) :
    ArithExpr F → List (Var × F) → F → Option (List (Var × F) × F)
  | .const c, ts, k => some (ts, k + scale * c)
  | .var v, ts, k => some (if scale = 0 then ts else (v, scale) :: ts, k)
  | .add x y, ts, k => do
      let (ts1, k1) ← collectAffineTerms scale x ts k
      collectAffineTerms scale y ts1 k1
  | .sub x y, ts, k => do
      let (ts1, k1) ← collectAffineTerms scale x ts k
      collectAffineTerms (-scale) y ts1 k1
  | .mul x y, ts, k =>
      match constVal? x, constVal? y with
      | some c, _ => collectAffineTerms (scale * c) y ts k
      | none, some c => collectAffineTerms (scale * c) x ts k
      | none, none => do
          let (tx, cx) ← collectAffineTerms 1 x [] 0
          if (normalizeTerms tx).isEmpty then
            collectAffineTerms (scale * cx) y ts k
          else
            let (ty, cy) ← collectAffineTerms 1 y [] 0
            if (normalizeTerms ty).isEmpty then
              collectAffineTerms (scale * cy) x ts k
            else none

/-- Extract the canonical sorted affine form of `e` in `O(|e| log |e|)` if `e` is affine. -/
def affineOf (e : ArithExpr F) : Option (List (Var × F) × F) :=
  match collectAffineTerms 1 e [] 0 with
  | some (ts, k) => some (normalizeTerms ts, k)
  | none => none

/-- Check whether a list of variables is strictly ascending (hence duplicate-free). -/
def isStrictAsc : List Var → Bool
  | [] | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictAsc (y :: rest)

/-- For a nonempty uniform affine form `k·Σ_A x + c` with distinct variables `A`,
return `(A, -c / k)` where `Σ_A x = -c / k` iff the form vanishes. -/
def uniformOf (a : List (Var × F) × F) : Option (List Var × F) :=
  match a.1 with
  | [] => none
  | (_, k) :: rest =>
      let vs := a.1.map Prod.fst
      if k != 0 && rest.all (fun t => t.2 == k) && isStrictAsc vs then
        some (vs, -a.2 * k⁻¹)
      else none

/-- Strip leading negations and nonzero constant factors without changing the zero set. -/
def peelScale : ArithExpr F → ArithExpr F
  | .sub (.const c) x => if c == 0 then peelScale x else .sub (.const c) x
  | .mul (.const k) x => if k != 0 then peelScale x else .mul (.const k) x
  | .mul x (.const k) => if k != 0 then peelScale x else .mul x (.const k)
  | e => e

/-- Extract `(p, C, r)` from an affine form `a` when `a` has nonzero constant `k`
(with `k ≠ -k`) such that `a = k · (p - Σ C - r)` or `k · (Σ C - p + r)`, with `C`
nonempty and strictly ascending. Then `affineDenote w a = 0 → w p - (C.map w).sum = r`. -/
def semiUniformOf (a : List (Var × F) × F) : Option (Var × List Var × F) :=
  match a.1 with
  | [] => none
  | (_, k0) :: _ =>
      if k0 == 0 || k0 == -k0 then none
      else if a.1.all (fun t => t.2 == k0 || t.2 == -k0) && isStrictAsc (a.1.map Prod.fst) then
        let same := (a.1.filter fun t => t.2 == k0).map Prod.fst
        let opp := (a.1.filter fun t => t.2 == -k0).map Prod.fst
        match same, opp with
        | [p], c0 :: cs => some (p, c0 :: cs, -a.2 * k0⁻¹)
        | c0 :: cs, [p] => some (p, c0 :: cs, a.2 * k0⁻¹)
        | _, _ => none
      else none

/-- Zero-allocation check that no integer `m ∈ [start, start + len)` casts to `r` in `F`.
Unconditionally sound in every field, with no external `SmallCast` bound. -/
def noRootFromAux (r : F) : Nat → F → Bool
  | 0, _ => true
  | n + 1, cur => cur != r && noRootFromAux r n (cur + 1)

def noRootFrom (start len : Nat) (r : F) : Bool :=
  noRootFromAux r len (start : F)

/-- Linear-time intersection of two sorted `Var` lists. -/
def intersectSorted : List Var → List Var → List Var
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
      if x == y then x :: intersectSorted xs ys
      else if x < y then intersectSorted xs (y :: ys)
      else intersectSorted (x :: xs) ys

/-- Linear-time subset test for two sorted `Var` lists. -/
def isSubsetSorted : List Var → List Var → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x == y then isSubsetSorted xs ys
      else if y < x then isSubsetSorted (x :: xs) ys
      else false

/-- Soundness invariants on the precomputed per-chip fact tables. -/
def BoolSound (w : Var → F) (S : Std.HashSet Var) : Prop :=
  ∀ v, S.contains v = true → w v = 0 ∨ w v = 1

def ForcedSound (w : Var → F) (S : Std.HashSet Var) : Prop :=
  ∀ v, S.contains v = true → w v = 0

def ExclSound (w : Var → F) (S : Std.HashSet (Var × Var)) : Prop :=
  ∀ x y, S.contains (x, y) = true → ¬ (w x = 1 ∧ w y = 1)

def ImplSound (w : Var → F) (S : Std.HashSet (Var × Var)) : Prop :=
  ∀ x y, S.contains (x, y) = true → w x = 1 → w y = 1

def CliqueSound (w : Var → F) (M : Std.HashMap Var (List Nat)) : Prop :=
  ∀ x y cid, x ≠ y → cid ∈ M.getD x [] → cid ∈ M.getD y [] → ¬ (w x = 1 ∧ w y = 1)

def CliqueFresh (nextId : Nat) (M : Std.HashMap Var (List Nat)) : Prop :=
  ∀ v cid, cid ∈ M.getD v [] → cid < nextId

def DirectBoolSound (w : Var → F) (M : Std.HashMap UInt64 (List (List (Var × F) × F))) : Prop :=
  ∀ k a, a ∈ M.getD k [] → affineDenote w a = 0 ∨ affineDenote w a = 1

def MultiImplSound (w : Var → F) (M : Std.HashMap Var (List (List Var))) : Prop :=
  ∀ v P, P ∈ M.getD v [] → w v = 1 → (P.map w).sum = 1

/-- Per-chip precomputed booleanity fact tables (`O(N)` space, `O(N log N)` build). -/
structure Facts (F : Type) where
  forced : Std.HashSet Var
  exclPairs : Std.HashSet (Var × Var)
  implSet : Std.HashSet (Var × Var)
  parentsOf : Std.HashMap Var (List Var)
  cliqueOf : Std.HashMap Var (List Nat)
  cliqueMembers : Std.HashMap Nat (List Var)
  nextClique : Nat
  directBool : Std.HashMap UInt64 (List (List (Var × F) × F))
  directList : List (List (Var × F) × F)
  multiImpl : Std.HashMap Var (List (List Var))

def Facts.empty : Facts F :=
  { forced := {}, exclPairs := {}, implSet := {}, parentsOf := {},
    cliqueOf := {}, cliqueMembers := {}, nextClique := 0,
    directBool := {}, directList := [], multiImpl := {} }

structure FactsSound (w : Var → F) (f : Facts F) : Prop where
  forced : ForcedSound w f.forced
  excl : ExclSound w f.exclPairs
  impl : ImplSound w f.implSet
  clique : CliqueSound w f.cliqueOf
  cliqueMem : ∀ cid v, v ∈ f.cliqueMembers.getD cid [] → cid ∈ f.cliqueOf.getD v []
  fresh : CliqueFresh f.nextClique f.cliqueOf
  direct : DirectBoolSound w f.directBool
  directList : ∀ a ∈ f.directList, affineDenote w a = 0 ∨ affineDenote w a = 1
  multiImpl : MultiImplSound w f.multiImpl

def insertAllVars (S : Std.HashSet Var) (vs : List Var) : Std.HashSet Var :=
  vs.foldl (fun acc v => acc.insert v) S

def insertAllPairs (S : Std.HashSet (Var × Var)) (xs ys : List Var) : Std.HashSet (Var × Var) :=
  xs.foldl (fun acc x =>
    ys.foldl (fun acc2 y =>
      if x != y then (acc2.insert (x, y)).insert (y, x) else acc2) acc) S

private def insertImplSet (S : Std.HashSet (Var × Var)) (cs : List Var) (p : Var) :
    Std.HashSet (Var × Var) :=
  cs.foldl (fun acc c => if c != p then acc.insert (c, p) else acc) S

private def insertParents (M : Std.HashMap Var (List Var)) (cs : List Var) (p : Var) :
    Std.HashMap Var (List Var) :=
  cs.foldl (fun acc c =>
    if c != p then
      let cur := acc.getD c []
      if cur.any (· == p) then acc else acc.insert c (p :: cur)
    else acc) M

private def insertCliqueVars (cid : Nat) :
    List Var → Std.HashMap Var (List Nat) → Std.HashMap Var (List Nat)
  | [], m => m
  | v :: rest, m => insertCliqueVars cid rest (m.insert v (cid :: m.getD v []))

private def insertMultiImpl (M : Std.HashMap Var (List (List Var))) (cs : List Var) (P : List Var) :
    Std.HashMap Var (List (List Var)) :=
  cs.foldl (fun acc c =>
    let cur := acc.getD c []
    if cur.any (· == P) then acc else acc.insert c (P :: cur)) M

private def affineHash (a : List (Var × F) × F) : UInt64 :=
  let init : UInt64 :=
    if a.2 == 0 then 11 else if a.2 == 1 then 13 else if a.2 == -1 then 17 else 19
  a.1.foldl (fun h t =>
    let tag : UInt64 := if t.2 == 1 then 1 else if t.2 == -1 then 2 else 3
    mixHash h (mixHash (hash t.1) tag)) init

def Facts.addForcedVars (f : Facts F) (vs : List Var) : Facts F :=
  { f with forced := insertAllVars f.forced vs }

def Facts.addExclPairs (f : Facts F) (xs ys : List Var) : Facts F :=
  { f with exclPairs := insertAllPairs f.exclPairs xs ys }

def Facts.addImpls (f : Facts F) (cs : List Var) (p : Var) : Facts F :=
  { f with
    implSet := insertImplSet f.implSet cs p
    parentsOf := insertParents f.parentsOf cs p }

def Facts.addClique (f : Facts F) (vs : List Var) : Facts F :=
  if vs.length < 2 then f
  else
    let cid := f.nextClique
    { f with
      cliqueOf := insertCliqueVars cid vs f.cliqueOf
      cliqueMembers := f.cliqueMembers.insert cid vs
      nextClique := cid + 1 }

def Facts.addMultiImpls (f : Facts F) (cs : List Var) (P : List Var) : Facts F :=
  if P.length < 2 then f
  else { f with multiImpl := insertMultiImpl f.multiImpl cs P }

def Facts.addDirectBool (f : Facts F) (a : List (Var × F) × F) : Facts F :=
  let h := affineHash a
  let cur := f.directBool.getD h []
  if cur.any (fun x => decide (x = a)) then f
  else
    { f with
      directBool := f.directBool.insert h (a :: cur)
      directList := a :: f.directList }

def Facts.ofDirectBool (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F)) : Facts F :=
  { (Facts.empty : Facts F) with directBool := db, directList := dbl }

/-- Pass 1: collect all variables forced into `{0, 1}` by univariate degree-≤-3 constraints. -/
def collectBoolVars (cs : List (ArithExpr F)) : Std.HashSet Var :=
  cs.foldl (fun acc c =>
    match univarBoolVar c with
    | some v => acc.insert v
    | none => acc) {}

/-- Normalize a nonempty affine form so its leading variable has coefficient `1`. -/
private def monicAffine (a : List (Var × F) × F) : Option (F × (List (Var × F) × F)) :=
  match a.1 with
  | [] => none
  | (_, k) :: _ => if k == 0 then none else some (k, scaleAffine k⁻¹ a)

private def insertDirectBoolMap (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (a : List (Var × F) × F) : Std.HashMap UInt64 (List (List (Var × F) × F)) :=
  let h := affineHash a
  db.insert h (a :: db.getD h [])

private def insertDirectBoolPair
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F))
    (a : List (Var × F) × F) :
    Std.HashMap UInt64 (List (List (Var × F) × F)) × List (List (Var × F) × F) × Bool :=
  let h := affineHash a
  let cur := db.getD h []
  if cur.any (fun x => decide (x = a)) then (db, dbl, false)
  else (db.insert h (a :: cur), a :: dbl, true)

/-- Check whether `a` or `1 - a` is stored in a `directBool` map. -/
private def checkDirectBoolMap (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (a : List (Var × F) × F) : Bool :=
  let b1 := db.getD (affineHash a) []
  if b1.any (fun x => decide (x = a)) then true
  else
    let comp := (negTerms a.1, 1 - a.2)
    let b2 := db.getD (affineHash comp) []
    b2.any (fun x => decide (x = comp))

private def recordDirectBoolOpt (affA affB : List (Var × F) × F) :
    Option (List (Var × F) × F) :=
  match monicAffine affA, monicAffine affB with
  | some (_, mA), some (_, mB) =>
      if decide (mA.1 = mB.1) then
        if mA.2 - mB.2 == 1 then some mA
        else if mB.2 - mA.2 == 1 then some mB
        else none
      else none
  | _, _ => none

private def recordDirectBoolMap (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (affA affB : List (Var × F) × F) : Std.HashMap UInt64 (List (List (Var × F) × F)) :=
  match recordDirectBoolOpt affA affB with
  | some a => insertDirectBoolMap db a
  | none => db

private def addAff (a b : List (Var × F) × F) : List (Var × F) × F :=
  (normalizeTerms (a.1 ++ b.1), a.2 + b.2)

private def negAff (a : List (Var × F) × F) : List (Var × F) × F :=
  (negTerms a.1, -a.2)

private def canonAff (a : List (Var × F) × F) : List (Var × F) × F :=
  match monicAffine a with
  | some (_, m) => m
  | none => a

private def extractVarRoot (aff : List (Var × F) × F) : Option (Var × F) :=
  match aff.1 with
  | [(v, k)] => if k == 0 then none else some (v, -aff.2 * k⁻¹)
  | _ => none

private def splitVarCoeff (v : Var) : List (Var × F) → Option (F × List (Var × F))
  | [] => none
  | (u, k) :: rest =>
      if u == v then
        if k == 0 then none else some (k, rest)
      else
        match splitVarCoeff v rest with
        | some (kv, rest') => some (kv, (u, k) :: rest')
        | none => none

/-- Solve `aff = 0` for `v` when `v` has a nonzero coefficient in `aff`:
returns `e` such that `affineDenote w aff = 0 → w v = affineDenote w e`. -/
private def extractCascadeAff (v : Var) (aff : List (Var × F) × F) :
    Option (List (Var × F) × F) :=
  match splitVarCoeff v aff.1 with
  | none => none
  | some (kv, rest) =>
      some (rest.map fun t => (t.1, -t.2 * kv⁻¹), -aff.2 * kv⁻¹)

private def affSubVar (e : List (Var × F) × F) (v : Var) : List (Var × F) × F :=
  (normalizeTerms ((v, (-1 : F)) :: e.1), e.2)

private def affVarSub (v : Var) (e : List (Var × F) × F) : List (Var × F) × F :=
  (normalizeTerms ((v, (1 : F)) :: negTerms e.1), -e.2)

private def isKnownBoolAff (boolSet : Std.HashSet Var)
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (e : List (Var × F) × F) : Bool :=
  match e.1 with
  | [] => e.2 == 0 || e.2 == 1
  | [(u, k)] =>
      if boolSet.contains u && ((k == 1 && e.2 == 0) || (k == -1 && e.2 == 1)) then true
      else checkDirectBoolMap db e
  | _ => checkDirectBoolMap db e

private def varsListHash (ts : List (Var × F)) : UInt64 :=
  ts.foldl (fun h t => mixHash h (hash t.1)) 17

private structure PreState (F : Type) where
  boolSet : Std.HashSet Var
  directBool : Std.HashMap UInt64 (List (List (Var × F) × F))
  directList : List (List (Var × F) × F)
  zeroGuards : Std.HashMap (Var × UInt64) (List (List (Var × F) × F))
  oneGuards : Std.HashMap (Var × UInt64) (List (List (Var × F) × F))
  cascades : List (Var × Bool × (List (Var × F) × F))
  linAffs : List (List (Var × F) × F)
  mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))

private def recordHalfGuard (st : PreState F) (affV affOther : List (Var × F) × F) : PreState F :=
  match extractVarRoot affV with
  | some (v, r) =>
      if r == 0 then
        let st :=
          match monicAffine affOther with
          | some (_, m) =>
              let key := (v, varsListHash m.1)
              let bs :=
                if (st.oneGuards.getD key []).any (fun m2 => decide (m.1 = m2.1) && m.2 != m2.2) then
                  st.boolSet.insert v
                else st.boolSet
              { st with boolSet := bs, zeroGuards := st.zeroGuards.insert key (m :: st.zeroGuards.getD key []) }
          | none => st
        if !st.boolSet.contains v then
          match extractCascadeAff v affOther with
          | some e => { st with cascades := (v, false, e) :: st.cascades }
          | none => st
        else st
      else if r == 1 then
        let st :=
          match monicAffine affOther with
          | some (_, m) =>
              let key := (v, varsListHash m.1)
              let bs :=
                if (st.zeroGuards.getD key []).any (fun m1 => decide (m.1 = m1.1) && m.2 != m1.2) then
                  st.boolSet.insert v
                else st.boolSet
              { st with boolSet := bs, oneGuards := st.oneGuards.insert key (m :: st.oneGuards.getD key []) }
          | none => st
        if !st.boolSet.contains v then
          match extractCascadeAff v affOther with
          | some e => { st with cascades := (v, true, e) :: st.cascades }
          | none => st
        else st
      else st
  | none => st

private def recordPreNonMul (st : PreState F) (e : ArithExpr F) : PreState F :=
  match affineOf e with
  | some aff => { st with linAffs := aff :: st.linAffs }
  | none => st

private def recordPreDirect (st : PreState F) (affA affB : List (Var × F) × F) : PreState F :=
  match recordDirectBoolOpt affA affB with
  | some a =>
      let res := insertDirectBoolPair st.directBool st.directList a
      { st with directBool := res.1, directList := res.2.1, mulAffs := (affA, affB) :: st.mulAffs }
  | none =>
      { st with mulAffs := (affA, affB) :: st.mulAffs }

private def recordPreConstraint (st : PreState F) (c : ArithExpr F) : PreState F :=
  let st :=
    match univarBoolVar c with
    | some v => { st with boolSet := st.boolSet.insert v }
    | none => st
  let c' := peelScale c
  match c' with
  | .mul lhs rhs =>
      match affineOf lhs, affineOf rhs with
      | some affA, some affB =>
          if affA.1.isEmpty then
            if affA.2 != 0 then { st with linAffs := affB :: st.linAffs } else st
          else if affB.1.isEmpty then
            if affB.2 != 0 then { st with linAffs := affA :: st.linAffs } else st
          else
            let st1 := recordPreDirect st affA affB
            let st2 := recordHalfGuard st1 affA affB
            recordHalfGuard st2 affB affA
      | _, _ => st
  | _ => recordPreNonMul st c'

private def cascadePass (boolSet : Std.HashSet Var)
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F)) :
    List (Var × Bool × (List (Var × F) × F)) →
    List (Var × Bool × (List (Var × F) × F)) →
    Bool →
    Std.HashSet Var × Std.HashMap UInt64 (List (List (Var × F) × F)) ×
      List (List (Var × F) × F) × List (Var × Bool × (List (Var × F) × F)) × Bool
  | [], rem, changed => (boolSet, db, dbl, rem, changed)
  | (v, isOne, e) :: rest, rem, changed =>
      if isKnownBoolAff boolSet db e then
        let bs' := boolSet.insert v
        let derived := if isOne then affVarSub v e else affSubVar e v
        let dbRes := insertDirectBoolPair db dbl derived
        cascadePass bs' dbRes.1 dbRes.2.1 rest rem true
      else
        cascadePass boolSet db dbl rest ((v, isOne, e) :: rem) changed

private def runCascades :
    Nat → Std.HashSet Var → Std.HashMap UInt64 (List (List (Var × F) × F)) →
    List (List (Var × F) × F) →
    List (Var × Bool × (List (Var × F) × F)) →
    Std.HashSet Var × Std.HashMap UInt64 (List (List (Var × F) × F)) ×
      List (List (Var × F) × F) × List (Var × Bool × (List (Var × F) × F))
  | 0, boolSet, db, dbl, cands => (boolSet, db, dbl, cands)
  | _ + 1, boolSet, db, dbl, [] => (boolSet, db, dbl, [])
  | fuel + 1, boolSet, db, dbl, cands =>
      let res := cascadePass boolSet db dbl cands [] false
      if res.2.2.2.2 then runCascades fuel res.1 res.2.1 res.2.2.1 res.2.2.2.1
      else (res.1, res.2.1, res.2.2.1, res.2.2.2.1)

private structure PreResult (F : Type) where
  boolSet : Std.HashSet Var
  directBool : Std.HashMap UInt64 (List (List (Var × F) × F))
  directList : List (List (Var × F) × F)
  cascades : List (Var × Bool × (List (Var × F) × F))
  linAffs : List (List (Var × F) × F)
  mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))

/-- Single-parse Pass 1: parses every constraint once into linear/product affine
forms while collecting univariate booleans, complementary-guard booleans,
`directBool` forms, and running fixed-point boolean cascades. -/
private def collectBoolAndPre (cs : List (ArithExpr F)) : PreResult F :=
  let init : PreState F :=
    { boolSet := {}, directBool := {}, directList := [], zeroGuards := {}, oneGuards := {},
      cascades := [], linAffs := [], mulAffs := [] }
  let st := cs.foldl recordPreConstraint init
  let cas := runCascades (min st.cascades.length 128) st.boolSet st.directBool st.directList st.cascades
  { boolSet := cas.1, directBool := cas.2.1, directList := cas.2.2.1,
    cascades := cas.2.2.2, linAffs := st.linAffs, mulAffs := st.mulAffs }

private def PairwiseOrtho (w : Var → F) : List (List (Var × F) × F) → Prop
  | [] => True
  | x :: rest => (∀ y ∈ rest, affineDenote w x = 0 ∨ affineDenote w y = 0) ∧ PairwiseOrtho w rest

private def EdgeMapSound (w : Var → F)
    (M : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))) : Prop :=
  ∀ k e, e ∈ M.getD k [] → affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0

private def orientedEdgesOf (affA affB : List (Var × F) × F) :
    List ((List (Var × F) × F) × (List (Var × F) × F)) :=
  let u := canonAff affA
  let nu := negAff u
  let v := canonAff affB
  let nv := negAff v
  ([(u, v), (u, nv), (nu, v), (nu, nv),
    (v, u), (v, nu), (nv, u), (nv, nu)]).filter fun e => !e.2.1.isEmpty

private def allOrientedEdges (mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))) :
    List ((List (Var × F) × F) × (List (Var × F) × F)) :=
  mulAffs.foldl (fun acc p => orientedEdgesOf p.1 p.2 ++ acc) []

private def insertPrefixEdge
    (M : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (e : (List (Var × F) × F) × (List (Var × F) × F)) :
    Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))) :=
  let h := affineHash e.1
  M.insert h (e :: M.getD h [])

private def buildPrefixEdgeMap (edges : List ((List (Var × F) × F) × (List (Var × F) × F))) :
    Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))) :=
  edges.foldl insertPrefixEdge {}

private def hasOutEdge
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (P : List (Var × F) × F) : Bool :=
  (edgeMap.getD (affineHash P) []).any fun e => decide (e.1 = P)

private def chooseBestAux {α : Type} (score : α → Nat) : α → Nat → List α → α
  | best, _, [] => best
  | best, bestS, x :: rest =>
      let sx := score x
      if sx > bestS then chooseBestAux score x sx rest
      else chooseBestAux score best bestS rest

private def chooseBestFrom {α : Type} (score : α → Nat) : List α → Option α
  | [] => none
  | x :: rest => some (chooseBestAux score x (score x) rest)

private def chooseNextStep
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (isBoolAff : (List (Var × F) × F) → Bool)
    (P : List (Var × F) × F) (localVis : Std.HashSet UInt64) :
    Option ((List (Var × F) × F) × (List (Var × F) × F)) :=
  let cands := (edgeMap.getD (affineHash P) []).filterMap fun e =>
    if decide (e.1 = P) then
      let P' := addAff P e.2
      if localVis.contains (affineHash P') then none else some (e.2, P')
    else none
  let score (c : (List (Var × F) × F) × (List (Var × F) × F)) : Nat :=
    let (b, P') := c
    if hasOutEdge edgeMap P' then 1000000 - min P'.1.length 999999
    else if isBoolAff P' || isBoolAff (negAff P') then 500000
    else if P'.1.length < P.1.length then 100000 - min P'.1.length 99999
    else match uniformOf b with
      | some (_, r) => if r == 0 then 10 else 1
      | none => 1
  chooseBestFrom score cands

private def walkChain
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (isBoolAff : (List (Var × F) × F) → Bool) :
    Nat → (List (Var × F) × F) → List (List (Var × F) × F) →
    Std.HashSet UInt64 → List UInt64 →
    List (List (Var × F) × F) × (List (Var × F) × F) × List UInt64
  | 0, P, xs, _, hs => (xs, P, hs)
  | fuel + 1, P, xs, localVis, hs =>
      match chooseNextStep edgeMap isBoolAff P localVis with
      | none => (xs, P, hs)
      | some (b, P') =>
          let h' := affineHash P'
          walkChain edgeMap isBoolAff fuel P' (b :: xs) (localVis.insert h')
            (h' :: affineHash (negAff P') :: hs)

private def collectChainStarts
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (isBoolAff : (List (Var × F) × F) → Bool) :
    List ((List (Var × F) × F) × (List (Var × F) × F)) → Nat →
    Std.HashSet UInt64 →
    List (List (List (Var × F) × F) × (List (Var × F) × F)) →
    List (List (List (Var × F) × F) × (List (Var × F) × F))
  | [], _, _, acc => acc
  | _, 0, _, acc => acc
  | (P0, b0) :: rest, budget + 1, gVis, acc =>
      let P1 := addAff P0 b0
      let h1 := affineHash P1
      if gVis.contains h1 then
        collectChainStarts edgeMap isBoolAff rest (budget + 1) gVis acc
      else if hasOutEdge edgeMap P1 || isBoolAff P1 || isBoolAff (negAff P1) then
        let lVis := (({} : Std.HashSet UInt64).insert (affineHash P0)).insert h1
        let res := walkChain edgeMap isBoolAff 256 P1 [b0, P0] lVis [h1, affineHash (negAff P1)]
        let gVis' := res.2.2.foldl (fun s h => s.insert h) gVis
        collectChainStarts edgeMap isBoolAff rest budget gVis' ((res.1, res.2.1) :: acc)
      else
        collectChainStarts edgeMap isBoolAff rest (budget + 1) gVis acc

private def collectPrefixChains
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (isBoolAff : (List (Var × F) × F) → Bool)
    (edges : List ((List (Var × F) × F) × (List (Var × F) × F))) :
    List (List (List (Var × F) × F) × (List (Var × F) × F)) :=
  let reached : Std.HashSet UInt64 := edges.foldl (fun s e =>
    let P' := addAff e.1 e.2
    if hasOutEdge edgeMap P' then s.insert (affineHash P') else s) {}
  let roots := edges.filter fun e => !reached.contains (affineHash e.1)
  collectChainStarts edgeMap isBoolAff (roots ++ edges) 8192 {} []

private def insertBoolFromAff (boolSet : Std.HashSet Var)
    (x : List (Var × F) × F) : Std.HashSet Var × Bool :=
  match x.1 with
  | [(v, k)] =>
      if (k == 1 && x.2 == 0) || (k == -1 && x.2 == 1) then
        if boolSet.contains v then (boolSet, false)
        else (boolSet.insert v, true)
      else (boolSet, false)
  | _ => (boolSet, false)

private def applyBoolAffList (boolSet : Std.HashSet Var)
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F)) (changed : Bool) :
    List (List (Var × F) × F) →
    Std.HashSet Var × Std.HashMap UInt64 (List (List (Var × F) × F)) ×
      List (List (Var × F) × F) × Bool
  | [] => (boolSet, db, dbl, changed)
  | x :: rest =>
      let dbRes := insertDirectBoolPair db dbl x
      let bsRes := insertBoolFromAff boolSet x
      applyBoolAffList bsRes.1 dbRes.1 dbRes.2.1 (changed || dbRes.2.2 || bsRes.2) rest

private def applyPrefixBoolChains
    (chains : List (List (List (Var × F) × F) × (List (Var × F) × F)))
    (boolSet : Std.HashSet Var)
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F)) (changed : Bool) :
    Std.HashSet Var × Std.HashMap UInt64 (List (List (Var × F) × F)) ×
      List (List (Var × F) × F) × Bool :=
  match chains with
  | [] => (boolSet, db, dbl, changed)
  | (xs, Pend) :: rest =>
      if isKnownBoolAff boolSet db Pend then
        let r := applyBoolAffList boolSet db dbl changed xs
        applyPrefixBoolChains rest r.1 r.2.1 r.2.2.1 r.2.2.2
      else if isKnownBoolAff boolSet db (negAff Pend) then
        let r := applyBoolAffList boolSet db dbl changed (xs.map negAff)
        applyPrefixBoolChains rest r.1 r.2.1 r.2.2.1 r.2.2.2
      else
        applyPrefixBoolChains rest boolSet db dbl changed

private def refineBoolWithPrefixChains
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (edges : List ((List (Var × F) × F) × (List (Var × F) × F))) :
    Nat → PreResult F → PreResult F
  | 0, pre => pre
  | fuel + 1, pre =>
      let chains := collectPrefixChains edgeMap (isKnownBoolAff pre.boolSet pre.directBool) edges
      let r := applyPrefixBoolChains chains pre.boolSet pre.directBool pre.directList false
      if r.2.2.2 then
        let cas := runCascades (min pre.cascades.length 128) r.1 r.2.1 r.2.2.1 pre.cascades
        refineBoolWithPrefixChains edgeMap edges fuel
          { pre with boolSet := cas.1, directBool := cas.2.1,
                     directList := cas.2.2.1, cascades := cas.2.2.2 }
      else
        { pre with boolSet := r.1, directBool := r.2.1, directList := r.2.2.1 }

/-- Record direct boolean affine forms from `affA · affB = 0` into `Facts`. -/
private def recordDirectBool (f : Facts F) (affA affB : List (Var × F) × F) : Facts F :=
  match recordDirectBoolOpt affA affB with
  | some a => f.addDirectBool a
  | none => f

/-- Extract forced-zero, clique, and implication facts from a single linear equation `aff = 0`. -/
private def recordLinearFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (aff : List (Var × F) × F) : Facts F :=
  match uniformOf aff with
  | some (vs, r) =>
      if vs.all boolSet.contains then
        let f := if noRootFrom 1 vs.length r then f.addForcedVars vs else f
        if noRootFrom 2 (vs.length - 1) r then f.addClique vs else f
      else f
  | none =>
      match semiUniformOf aff with
      | some (p, C, r) =>
          if r == 0 && boolSet.contains p && C.all boolSet.contains then
            let f := if noRootFrom 1 C.length (0 : F) then f.addImpls C p else f
            let f := match C with | [q] => f.addImpls [p] q | _ => f
            if C.length ≥ 2 && noRootFrom 2 (C.length - 1) (0 : F) && noRootFrom 2 (C.length - 1) (1 : F) then
              f.addClique C
            else f
          else f
      | none =>
          let ca := canonAff aff
          if ca.2 == 0 && !ca.1.isEmpty && ca.1.all (fun t => t.2 == 1 || t.2 == -1) then
            (f.addDirectBool ca).addDirectBool (negAff ca)
          else f

/-- Extract facts from a product of two uniform affine factors `affA · affB = 0`. -/
private def recordUniformProdFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (affA affB : List (Var × F) × F) : Facts F :=
  match uniformOf affA, uniformOf affB with
  | some (A, ra), some (B, rb) =>
      if A.all boolSet.contains && B.all boolSet.contains then
        let f :=
          if A == B && noRootFrom 1 A.length ra && noRootFrom 1 A.length rb then
            f.addForcedVars A
          else f
        let f :=
          if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then
            f.addForcedVars (intersectSorted A B)
          else f
        let f :=
          if A == B && noRootFrom 2 (A.length - 1) ra && noRootFrom 2 (A.length - 1) rb then
            f.addClique A
          else f
        let f :=
          match B with
          | [b] => if noRootFrom 1 A.length ra && rb == 1 then f.addImpls A b else f
          | _ => f
        let f :=
          match A with
          | [a] => if noRootFrom 1 B.length rb && ra == 1 then f.addImpls B a else f
          | _ => f
        if A.length * B.length ≤ 4096 || A.length == 1 || B.length == 1 then
          let f :=
            if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then
              f.addExclPairs A B
            else f
          let f :=
            if noRootFrom 1 A.length ra && noRootFrom 2 (B.length - 1) rb && isSubsetSorted A B then
              f.addExclPairs A B
            else f
          if noRootFrom 1 B.length rb && noRootFrom 2 (A.length - 1) ra && isSubsetSorted B A then
            f.addExclPairs B A
          else f
        else f
      else f
  | _, _ => f

/-- Extract implication and clique facts from `(w p - Σ C) · (Σ B) = 0`. -/
private def recordSemiUniPair (boolSet : Std.HashSet Var) (f : Facts F)
    (p : Var) (C : List Var) (rc : F) (B : List Var) (rb : F) : Facts F :=
  if rc == 0 && rb == 0 && boolSet.contains p &&
      C.all boolSet.contains && B.all boolSet.contains then
    let f :=
      if noRootFrom 1 C.length (0 : F) && noRootFrom 1 B.length (0 : F) then
        f.addImpls (intersectSorted C B) p
      else f
    if C == B && C.length ≥ 2 &&
        noRootFrom 2 (C.length - 1) (0 : F) && noRootFrom 2 (C.length - 1) (1 : F) then
      f.addClique C
    else f
  else f

/-- Extract parent-implication and sibling-clique facts from propagated choice
constraints `(p - Σ C)·(p - Σ C - 1) = 0` and `(p - Σ C)·(Σ B) = 0`. -/
private def recordSemiUniformProdFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (affA affB : List (Var × F) × F) : Facts F :=
  match semiUniformOf affA, semiUniformOf affB with
  | some (pa, A, ra), some (pb, B, rb) =>
      if pa == pb && A == B && boolSet.contains pa && A.all boolSet.contains then
        if (ra == 0 && rb == 1) || (ra == 1 && rb == 0) then
          let f :=
            if noRootFrom 1 A.length (0 : F) && noRootFrom 1 A.length (-1 : F) then
              f.addImpls A pa
            else f
          if A.length ≥ 2 && noRootFrom 2 (A.length - 1) (0 : F) &&
              noRootFrom 2 (A.length - 1) (1 : F) && noRootFrom 2 (A.length - 1) (-1 : F) then
            f.addClique A
          else f
        else if (ra == 0 && rb == -1) || (ra == -1 && rb == 0) then
          match A with
          | [q] => if noRootFrom 1 1 (-1 : F) then f.addImpls [pa] q else f
          | _ => f
        else f
      else f
  | some (pa, A, ra), none =>
      match uniformOf affB with
      | some (B, rb) => recordSemiUniPair boolSet f pa A ra B rb
      | none => f
  | none, some (pb, B, rb) =>
      match uniformOf affA with
      | some (A, ra) => recordSemiUniPair boolSet f pb B rb A ra
      | none => f
  | none, none => f

private def recordNonMul (boolSet : Std.HashSet Var) (f : Facts F) (e : ArithExpr F) : Facts F :=
  match affineOf e with
  | some aff => recordLinearFacts boolSet f aff
  | none => f

/-- Update `Facts` from one constraint `c`, peeling scale first and parsing
each affine subexpression at most once. -/
def recordConstraintFacts (boolSet : Std.HashSet Var) (f : Facts F) (c : ArithExpr F) : Facts F :=
  let c' := peelScale c
  match c' with
  | .mul lhs rhs =>
      match affineOf lhs, affineOf rhs with
      | some affA, some affB =>
          if affA.1.isEmpty then
            if affA.2 != 0 then recordLinearFacts boolSet f affB else f
          else if affB.1.isEmpty then
            if affB.2 != 0 then recordLinearFacts boolSet f affA else f
          else
            let f1 := recordDirectBool f affA affB
            let f2 := recordUniformProdFacts boolSet f1 affA affB
            recordSemiUniformProdFacts boolSet f2 affA affB
      | _, _ => f
  | _ => recordNonMul boolSet f c'

/-- Pass 2a: populate forced zeros, exclusions, cliques, and implications from
the pre-parsed linear and product affine forms (without re-running `affineOf`). -/
private def collectFactsFromPre (boolSet : Std.HashSet Var)
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F))
    (linAffs : List (List (Var × F) × F))
    (mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))) : Facts F :=
  let f1 := linAffs.foldl (recordLinearFacts boolSet) (Facts.ofDirectBool db dbl)
  mulAffs.foldl (fun f (affA, affB) =>
    let f' := recordUniformProdFacts boolSet f affA affB
    recordSemiUniformProdFacts boolSet f' affA affB) f1

/-- Pass 2: collect forced zeros, exclusions, cliques, implications, and direct boolean forms. -/
def collectFacts (boolSet : Std.HashSet Var) (cs : List (ArithExpr F)) : Facts F :=
  cs.foldl (recordConstraintFacts boolSet) Facts.empty

/-- `O(n)` duplicate-free check via `Std.HashSet Var`. -/
def fastNodupAux (seen : Std.HashSet Var) : List Var → Bool
  | [] => true
  | v :: rest =>
      if seen.contains v then false
      else fastNodupAux (seen.insert v) rest

def fastNodup (vs : List Var) : Bool := fastNodupAux {} vs

/-- Check an explicit implication chain `x → ... → target` in `implSet`. -/
def checkChain (implSet : Std.HashSet (Var × Var)) : Var → List Var → Option Var → Bool
  | _, _, none => true
  | x, [], some target => x == target
  | x, next :: rest, some target =>
      implSet.contains (x, next) && checkChain implSet next rest (some target)

/-- Check mutual exclusion of `(x, y)` via either `exclPairs` or a shared clique id. -/
def pairExcl (exclPairs : Std.HashSet (Var × Var))
    (cliqueOf : Std.HashMap Var (List Nat)) (x y : Var) : Bool :=
  exclPairs.contains (x, y) ||
    (x != y && (cliqueOf.getD x []).any fun cid => (cliqueOf.getD y []).any (· == cid))

/-- Check that every ordered pair in `vs` is mutually exclusive via `pairExcl`. -/
def allPairsExclFlex (exclPairs : Std.HashSet (Var × Var))
    (cliqueOf : Std.HashMap Var (List Nat)) : List Var → Bool
  | [] => true
  | x :: rest =>
      rest.all (fun y => pairExcl exclPairs cliqueOf x y) &&
        allPairsExclFlex exclPairs cliqueOf rest

inductive RootCond
  | none
  | var (r : Var)
  | sum (rs : List Var)

def RootCond.holds (w : Var → F) : RootCond → Prop
  | .none => True
  | .var r => w r = 1
  | .sum rs => ∃ r ∈ rs, w r ≠ 0

mutual
  /-- Arbitrary-depth witness that `w v = 1 → root.holds w`, chaining both single-parent
  `implSet` paths and multi-parent `multiImpl` fan-ins (`v →* u → Σ P = 1`). -/
  inductive RootProof
    | none
    | chain (path : List Var)
    | multi (path : List Var) (via : List Var) (subs : RootProofList)

  inductive RootProofList
    | nil
    | cons (hd : RootProof) (tl : RootProofList)
end

def RootProofList.ofList : List RootProof → RootProofList
  | [] => .nil
  | p :: rest => .cons p (RootProofList.ofList rest)

mutual
  def checkRootProof (boolSet : Std.HashSet Var) (f : Facts F) (root : RootCond)
      (v : Var) : RootProof → Bool
    | .none =>
        match root with
        | .none => true
        | _ => false
    | .chain path =>
        match root with
        | .none => true
        | .var r => checkChain f.implSet v path (some r)
        | .sum rs =>
            let u := path.getLastD v
            rs.any (· == u) && checkChain f.implSet v path (some u)
    | .multi path via subs =>
        let u := path.getLastD v
        checkChain f.implSet v path (some u) &&
          (f.multiImpl.getD u []).any (fun P => decide (P = via)) &&
          via.all boolSet.contains &&
          checkRootProofList boolSet f root via subs

  def checkRootProofList (boolSet : Std.HashSet Var) (f : Facts F) (root : RootCond) :
      List Var → RootProofList → Bool
    | [], .nil => true
    | v :: vs, .cons p ps =>
        checkRootProof boolSet f root v p && checkRootProofList boolSet f root vs ps
    | _, _ => false
end

private def checkMultiImplChainList (implSet : Std.HashSet (Var × Var)) (r : Var) :
    List Var → List (List Var) → Bool
  | [], [] => true
  | p :: ps, path :: paths =>
      checkChain implSet p path (some r) && checkMultiImplChainList implSet r ps paths
  | _, _ => false

private def checkMultiImplCollapse (boolSet : Std.HashSet Var) (f : Facts F)
    (c : Var) (P : List Var) (r : Var) (paths : List (List Var)) : Bool :=
  (f.multiImpl.getD c []).any (fun Q => decide (Q = P)) &&
    P.all boolSet.contains &&
    checkMultiImplChainList f.implSet r P paths

private def applyMultiImplCollapses (boolSet : Std.HashSet Var)
    (props : List (Var × List Var × Var × List (List Var))) (f : Facts F) : Facts F :=
  props.foldl (fun acc item =>
    if checkMultiImplCollapse boolSet acc item.1 item.2.1 item.2.2.1 item.2.2.2 then
      acc.addImpls [item.1] item.2.2.1
    else acc) f

private def parentsAncMap (parentsOf : Std.HashMap Var (List Var)) (start : Var) :
    Std.HashMap Var (List Var) := Id.run do
  let mut dist : Std.HashMap Var (List Var) := ({} : Std.HashMap Var (List Var)).insert start []
  let mut queue : Array (Var × List Var) := #[(start, [])]
  let mut head : Nat := 0
  for _ in List.range 128 do
    if h : head < queue.size then
      let (cur, revPath) := queue[head]
      head := head + 1
      for p in parentsOf.getD cur [] do
        if !dist.contains p then
          let rp := p :: revPath
          dist := dist.insert p rp.reverse
          queue := queue.push (p, rp)
    else
      break
  return dist

private def proposeMultiImplCollapses (boolSet : Std.HashSet Var) (f : Facts F) :
    List (Var × List Var × Var × List (List Var)) := Id.run do
  if f.multiImpl.isEmpty then return []
  let entries := f.multiImpl.toList
  let mut ancMap : Std.HashMap Var (Std.HashMap Var (List Var)) := {}
  for (_, Ps) in entries do
    for P in Ps do
      if P.all boolSet.contains then
        for p in P do
          if !ancMap.contains p then
            ancMap := ancMap.insert p (parentsAncMap f.parentsOf p)
  let mut out : List (Var × List Var × Var × List (List Var)) := []
  let mut emitted : Std.HashSet (Var × Var) := {}
  for (c, Ps) in entries do
    for P in Ps do
      match P with
      | [] => pure ()
      | p0 :: restP =>
          if P.all boolSet.contains then
            let a0 := ancMap.getD p0 {}
            let mut bestDist : Option Nat := none
            let mut cands : List (Var × Nat × List (List Var)) := []
            for (r, path0) in a0.toList do
              if r != c then
                let mut ok := true
                let mut sumD := path0.length
                let mut pathsRev : List (List Var) := [path0]
                for p in restP do
                  match (ancMap.getD p {}).get? r with
                  | some pth =>
                      sumD := sumD + pth.length
                      pathsRev := pth :: pathsRev
                  | none => ok := false; break
                if ok then
                  cands := (r, sumD, pathsRev.reverse) :: cands
                  bestDist := match bestDist with
                    | none => some sumD
                    | some bd => some (min bd sumD)
            if let some bd := bestDist then
              for (r, d, paths) in cands do
                if d == bd && !f.implSet.contains (c, r) && !emitted.contains (c, r) then
                  emitted := emitted.insert (c, r)
                  out := (c, P, r, paths) :: out
  return out.reverse

/-- Collapse arbitrary-depth diamond `multiImpl` chains (`v → [a,b] → ... → r`) to direct
1-hop `implSet`/`parentsOf` edges targeting the lowest common ancestor `r`, certified via
`checkMultiImplCollapse`. -/
def closeMultiImplToParents (boolSet : Std.HashSet Var) : Nat → Facts F → Facts F
  | 0, f => f
  | n + 1, f =>
      let props := proposeMultiImplCollapses boolSet f
      if props.isEmpty then f
      else
        let f' := applyMultiImplCollapses boolSet props f
        if f'.implSet.size == f.implSet.size then f'
        else closeMultiImplToParents boolSet n f'

private def guardValid (boolSet : Std.HashSet Var) (f : Facts F) (u : Var) (P : List Var) : Bool :=
  decide (P = [u]) ||
    (match P with | [p] => f.implSet.contains (u, p) | _ => false) ||
    ((f.multiImpl.getD u []).any (fun R => decide (R = P)) && P.all boolSet.contains)

private def checkExclLift (boolSet : Std.HashSet Var) (f : Facts F)
    (u v : Var) (P Q : List Var) : Bool :=
  u != v &&
    guardValid boolSet f u P &&
    guardValid boolSet f v Q &&
    P.all fun p => Q.all fun q => pairExcl f.exclPairs f.cliqueOf p q

private def applyExclLifts (boolSet : Std.HashSet Var)
    (props : List (Var × Var × List Var × List Var)) (f : Facts F) : Facts F :=
  props.foldl (fun acc item =>
    if checkExclLift boolSet acc item.1 item.2.1 item.2.2.1 item.2.2.2 then
      acc.addExclPairs [item.1] [item.2.1]
    else acc) f

private def collectAncestorVars (f : Facts F) (roots : List Var) (cap : Nat := 256) : Array Var := Id.run do
  let mut vis : Std.HashSet Var := {}
  let mut q : Array Var := #[]
  for r in roots do
    if !vis.contains r && q.size < cap then
      vis := vis.insert r
      q := q.push r
  let mut hd : Nat := 0
  for _ in List.range cap do
    if h : hd < q.size then
      let cur := q[hd]
      hd := hd + 1
      for p in f.parentsOf.getD cur [] do
        if !vis.contains p && q.size < cap then
          vis := vis.insert p
          q := q.push p
      for P in f.multiImpl.getD cur [] do
        for p in P do
          if !vis.contains p && q.size < cap then
            vis := vis.insert p
            q := q.push p
    else
      break
  return q

private def proposeExclLifts (boolSet : Std.HashSet Var) (f : Facts F)
    (focusVars : List Var) : List (Var × Var × List Var × List Var) := Id.run do
  let rel := collectAncestorVars f focusVars 256
  if rel.size < 2 then return []
  let mut guards : Array (List (List Var)) := Array.emptyWithCapacity rel.size
  for i in List.range rel.size do
    let x := rel[i]!
    let mut gs : List (List Var) := [[x]]
    for p in f.parentsOf.getD x [] do
      if f.implSet.contains (x, p) then
        gs := [p] :: gs
    for P in f.multiImpl.getD x [] do
      if !P.isEmpty && P.all boolSet.contains then
        gs := P :: gs
    guards := guards.push gs.reverse
  let mut out : List (Var × Var × List Var × List Var) := []
  for i in List.range rel.size do
    let u := rel[i]!
    let gU := guards[i]!
    for j in List.range rel.size do
      if i < j then
        let v := rel[j]!
        if !pairExcl f.exclPairs f.cliqueOf u v then
          let gV := guards[j]!
          let mut found : Option (List Var × List Var) := none
          for P in gU do
            if found.isSome then break
            for Q in gV do
              if P.all (fun p => Q.all fun q => pairExcl f.exclPairs f.cliqueOf p q) then
                found := some (P, Q)
                break
          if let some (P, Q) := found then
            out := (u, v, P, Q) :: out
  return out.reverse

/-- Propagate mutual exclusion down arbitrary-depth `multiImpl` and `implSet` chains
over the ancestor closure of `focusVars`, certified via `checkExclLift`. -/
def closeMultiImplExcl (boolSet : Std.HashSet Var) (focusVars : List Var) :
    Nat → Facts F → Facts F
  | 0, f => f
  | n + 1, f =>
      let props := proposeExclLifts boolSet f focusVars
      if props.isEmpty then f
      else
        let f' := applyExclLifts boolSet props f
        if f'.exclPairs.size == f.exclPairs.size then f'
        else closeMultiImplExcl boolSet focusVars n f'

private def checkForcedZero (boolSet : Std.HashSet Var) (f : Facts F)
    (u : Var) (P : List Var) : Bool :=
  boolSet.contains u &&
    ((match P with | [p] => f.implSet.contains (u, p) | _ => false) ||
      (f.multiImpl.getD u []).any (fun Q => decide (Q = P))) &&
    P.all f.forced.contains

private def applyForcedZeros (boolSet : Std.HashSet Var)
    (props : List (Var × List Var)) (f : Facts F) : Facts F :=
  props.foldl (fun acc item =>
    if checkForcedZero boolSet acc item.1 item.2 then acc.addForcedVars [item.1] else acc) f

private def proposeForcedZeros (boolSet : Std.HashSet Var) (f : Facts F) :
    List (Var × List Var) := Id.run do
  if f.forced.isEmpty then return []
  let mut out : List (Var × List Var) := []
  let mut seen : Std.HashSet Var := {}
  for (u, ps) in f.parentsOf.toList do
    if !f.forced.contains u && !seen.contains u && boolSet.contains u then
      match ps.find? (fun p => f.forced.contains p && f.implSet.contains (u, p)) with
      | some p =>
          seen := seen.insert u
          out := (u, [p]) :: out
      | none => pure ()
  for (u, Ps) in f.multiImpl.toList do
    if !f.forced.contains u && !seen.contains u && boolSet.contains u then
      match Ps.find? (fun P => !P.isEmpty && P.all f.forced.contains) with
      | some P =>
          seen := seen.insert u
          out := (u, P) :: out
      | none => pure ()
  return out.reverse

/-- Propagate forced-zero variables down `implSet` and `multiImpl` chains (`P ⊆ forced → u = 0`),
certified via `checkForcedZero`. Zero cost when `f.forced` is empty. -/
def closeForcedZeros (boolSet : Std.HashSet Var) : Nat → Facts F → Facts F
  | 0, f => f
  | n + 1, f =>
      let props := proposeForcedZeros boolSet f
      if props.isEmpty then f
      else
        let f' := applyForcedZeros boolSet props f
        if f'.forced.size == f.forced.size then f'
        else closeForcedZeros boolSet n f'

def addSignedVars (sign : F) : List Var → List (Var × F) → List (Var × F)
  | [], acc => acc
  | r :: rs, acc => addSignedVars sign rs ((r, sign) :: acc)

mutual
  /-- Linear-time hierarchical certificate for signed boolean sums over nested
  choice trees (including propagated complements `p - d₀ - d₁ + e₀` and
  multi-parent differences `Σ rs - sub`). -/
  inductive SignedCert
    | zero
    | var (v : Var) (rp : RootProof)
    | diff (v : Var) (rp : RootProof) (sub : SignedCert)
    | sumDiff (rs : List Var) (cid? : Option Nat) (rps : RootProofList) (sub : SignedCert)
    | clique (cid : Nat) (branches : SignedBranches)
    | pairs (branches : SignedBranches)
    | groupClique (cid : Nat) (groups : SignedGroups)

  inductive SignedBranches
    | nil
    | cons (b : Var) (rp : RootProof) (sub : SignedCert) (rest : SignedBranches)

  inductive SignedGroups
    | nil
    | cons (bs : List Var) (rps : RootProofList) (sub : SignedCert) (rest : SignedGroups)
end

def SignedBranches.vars : SignedBranches → List Var
  | .nil => []
  | .cons b _ _ rest => b :: rest.vars

def SignedBranches.ofList : List (Var × RootProof × SignedCert) → SignedBranches
  | [] => .nil
  | (b, rp, sub) :: rest => .cons b rp sub (SignedBranches.ofList rest)

def SignedGroups.allVars : SignedGroups → List Var
  | .nil => []
  | .cons bs _ _ rest => bs ++ rest.allVars

def SignedGroups.ofList : List (List Var × RootProofList × SignedCert) → SignedGroups
  | [] => .nil
  | (bs, rps, sub) :: rest => .cons bs rps sub (SignedGroups.ofList rest)

mutual
  def SignedCert.denote (w : Var → F) : SignedCert → F
    | .zero => 0
    | .var v _ => w v
    | .diff v _ sub => w v - SignedCert.denote w sub
    | .sumDiff rs _ _ sub => (rs.map w).sum - SignedCert.denote w sub
    | .clique _ branches => SignedBranches.denote w branches
    | .pairs branches => SignedBranches.denote w branches
    | .groupClique _ groups => SignedGroups.denote w groups

  def SignedBranches.denote (w : Var → F) : SignedBranches → F
    | .nil => 0
    | .cons _ _ sub rest => SignedCert.denote w sub + SignedBranches.denote w rest

  def SignedGroups.denote (w : Var → F) : SignedGroups → F
    | .nil => 0
    | .cons _ _ sub rest => SignedCert.denote w sub + SignedGroups.denote w rest
end

mutual
  def certCollect (sign : F) : SignedCert → List (Var × F) → List (Var × F)
    | .zero, acc => acc
    | .var v _, acc => (v, sign) :: acc
    | .diff v _ sub, acc => certCollect (-sign) sub ((v, sign) :: acc)
    | .sumDiff rs _ _ sub, acc => certCollect (-sign) sub (addSignedVars sign rs acc)
    | .clique _ branches, acc => certCollectBranches sign branches acc
    | .pairs branches, acc => certCollectBranches sign branches acc
    | .groupClique _ groups, acc => certCollectGroups sign groups acc

  def certCollectBranches (sign : F) : SignedBranches → List (Var × F) → List (Var × F)
    | .nil, acc => acc
    | .cons _ _ sub rest, acc => certCollectBranches sign rest (certCollect sign sub acc)

  def certCollectGroups (sign : F) : SignedGroups → List (Var × F) → List (Var × F)
    | .nil, acc => acc
    | .cons _ _ sub rest, acc => certCollectGroups sign rest (certCollect sign sub acc)
end

mutual
  def checkSignedCert (boolSet : Std.HashSet Var) (f : Facts F)
      (root : RootCond) : SignedCert → Bool
    | .zero => true
    | .var v rp => boolSet.contains v && checkRootProof boolSet f root v rp
    | .diff v rp sub =>
        boolSet.contains v && checkRootProof boolSet f root v rp &&
          checkSignedCert boolSet f (.var v) sub
    | .sumDiff rs cid? rps sub =>
        fastNodup rs && rs.all boolSet.contains &&
          (match cid? with
           | some cid => rs.all fun r => (f.cliqueOf.getD r []).any (· == cid)
           | none => allPairsExclFlex f.exclPairs f.cliqueOf rs) &&
          checkRootProofList boolSet f root rs rps &&
          checkSignedCert boolSet f (.sum rs) sub
    | .clique cid branches =>
        fastNodup branches.vars &&
          checkCliqueBranches boolSet f root cid branches
    | .pairs branches =>
        allPairsExclFlex f.exclPairs f.cliqueOf branches.vars &&
          checkPairBranches boolSet f root branches
    | .groupClique cid groups =>
        fastNodup groups.allVars &&
          checkGroupBranches boolSet f root cid groups

  def checkCliqueBranches (boolSet : Std.HashSet Var) (f : Facts F)
      (root : RootCond) (cid : Nat) : SignedBranches → Bool
    | .nil => true
    | .cons b rp sub rest =>
        (f.cliqueOf.getD b []).any (· == cid) &&
          checkRootProof boolSet f root b rp &&
          checkSignedCert boolSet f (.var b) sub &&
          checkCliqueBranches boolSet f root cid rest

  def checkPairBranches (boolSet : Std.HashSet Var) (f : Facts F)
      (root : RootCond) : SignedBranches → Bool
    | .nil => true
    | .cons b rp sub rest =>
        checkRootProof boolSet f root b rp &&
          checkSignedCert boolSet f (.var b) sub &&
          checkPairBranches boolSet f root rest

  def checkGroupBranches (boolSet : Std.HashSet Var) (f : Facts F)
      (root : RootCond) (cid : Nat) : SignedGroups → Bool
    | .nil => true
    | .cons bs rps sub rest =>
        bs.all boolSet.contains &&
          bs.all (fun b => (f.cliqueOf.getD b []).any (· == cid)) &&
          checkRootProofList boolSet f root bs rps &&
          checkSignedCert boolSet f (.sum bs) sub &&
          checkGroupBranches boolSet f root cid rest
end

/-- Untrusted BFS finding a short implication path `start → ... → target` in `parentsOf`. -/
private def findPathBfs (parentsOf : Std.HashMap Var (List Var))
    (start target : Var) (maxVisits : Nat := 1024) : Option (List Var) := Id.run do
  if start == target then return some []
  let mut visited : Std.HashSet Var := ({} : Std.HashSet Var).insert start
  let mut queue : Array (Var × List Var) := #[(start, [])]
  let mut head : Nat := 0
  for _ in List.range maxVisits do
    if h : head < queue.size then
      let (cur, revPath) := queue[head]
      head := head + 1
      for p in parentsOf.getD cur [] do
        if p == target then
          return some (p :: revPath).reverse
        if !visited.contains p then
          visited := visited.insert p
          queue := queue.push (p, p :: revPath)
    else
      break
  return none

/-- Untrusted multi-hop search finding a `RootProof` certifying `v →* root` across
both single-parent `parentsOf` edges and multi-parent `multiImpl` fan-ins. -/
private def findRootProof (boolSet : Std.HashSet Var) (f : Facts F) :
    Nat → Var → RootCond → Option RootProof
  | _, _, .none => some .none
  | 0, _, _ => none
  | depth + 1, v, root => Id.run do
      let mut visited : Std.HashSet Var := ({} : Std.HashSet Var).insert v
      let mut queue : Array (Var × List Var) := #[(v, [])]
      let mut head : Nat := 0
      match root with
      | .none => return some .none
      | .var r =>
          if v == r then return some (.chain [])
          for _ in List.range 512 do
            if h : head < queue.size then
              let (cur, revPath) := queue[head]
              head := head + 1
              for p in f.parentsOf.getD cur [] do
                if p == r then return some (.chain (p :: revPath).reverse)
                if !visited.contains p then
                  visited := visited.insert p
                  queue := queue.push (p, p :: revPath)
            else
              break
      | .sum rs =>
          let rSet := Std.HashSet.ofList rs
          if rSet.contains v then return some (.chain [])
          for _ in List.range 512 do
            if h : head < queue.size then
              let (cur, revPath) := queue[head]
              head := head + 1
              for p in f.parentsOf.getD cur [] do
                if rSet.contains p then return some (.chain (p :: revPath).reverse)
                if !visited.contains p then
                  visited := visited.insert p
                  queue := queue.push (p, p :: revPath)
            else
              break
          -- Prefer 1-hop `multiImpl` before recursing deeper.
          for (cur, revPath) in queue do
            match (f.multiImpl.getD cur []).find?
                (fun P => !P.isEmpty && P.all (fun p => boolSet.contains p && rSet.contains p)) with
            | some P =>
                return some (.multi revPath.reverse P (RootProofList.ofList (P.map fun _ => .chain [])))
            | none => pure ()
      if depth == 0 then return none
      for (cur, revPath) in queue do
        for P in f.multiImpl.getD cur [] do
          if !P.isEmpty && P.all boolSet.contains then
            let mut ok := true
            let mut spsRev : List RootProof := []
            for p in P do
              match findRootProof boolSet f depth p root with
              | some sp => spsRev := sp :: spsRev
              | none => ok := false; break
            if ok then
              return some (.multi revPath.reverse P (RootProofList.ofList spsRev.reverse))
      return none

mutual
  /-- Untrusted helper extracting the leaf targets touched by a `RootProof`. -/
  private def rootProofTargets : Var → RootProof → List Var
    | _, .none => []
    | v, .chain path => [path.getLastD v]
    | _, .multi _ via subs => rootProofListTargets via subs

  private def rootProofListTargets : List Var → RootProofList → List Var
    | [], _ => []
    | _, .nil => []
    | p :: ps, .cons sp sps => rootProofTargets p sp ++ rootProofListTargets ps sps
end

/-- Untrusted BFS testing whether `v` has any strict ancestor in `targets`
(following both `parentsOf` and `multiImpl`). -/
private def hasStrictAncestorIn (f : Facts F)
    (v : Var) (targets : Std.HashSet Var) : Bool := Id.run do
  let mut visited : Std.HashSet Var := ({} : Std.HashSet Var).insert v
  let mut queue : Array Var := #[v]
  let mut head : Nat := 0
  for _ in List.range 512 do
    if h : head < queue.size then
      let cur := queue[head]
      head := head + 1
      for p in f.parentsOf.getD cur [] do
        if targets.contains p then return true
        if !visited.contains p then
          visited := visited.insert p
          queue := queue.push p
      for P in f.multiImpl.getD cur [] do
        for p in P do
          if targets.contains p then return true
          if !visited.contains p then
            visited := visited.insert p
            queue := queue.push p
    else
      break
  return false

/-- Untrusted helper lifting a variable `v` to a guard subset `G ⊆ clique(cid)`
(directly in `cid`, via `parentsOf`, or via bounded multi-hop `multiImpl` expansion). -/
private def liftVarToClique (boolSet : Std.HashSet Var) (f : Facts F)
    (cid : Nat) (v : Var) : Option (List Var) := Id.run do
  let inCid (x : Var) : Bool :=
    boolSet.contains x && (f.cliqueOf.getD x []).any (· == cid)
  if inCid v then return some [v]
  let parentInCid (x : Var) : Option Var := Id.run do
    let mut vis : Std.HashSet Var := ({} : Std.HashSet Var).insert x
    let mut q : Array Var := #[x]
    let mut hd : Nat := 0
    for _ in List.range 128 do
      if h : hd < q.size then
        let cur := q[hd]
        hd := hd + 1
        for p in f.parentsOf.getD cur [] do
          if inCid p then return some p
          if !vis.contains p then
            vis := vis.insert p
            q := q.push p
      else
        break
    return none
  if let some p := parentInCid v then return some [p]
  let mut frontier : List Var := [v]
  let mut acc : List Var := []
  let mut expanded : Std.HashSet Var := {}
  for _ in List.range 16 do
    if frontier.isEmpty then break
    let mut next : List Var := []
    let mut ok := true
    for x in frontier do
      if inCid x then
        if !acc.any (· == x) then acc := x :: acc
      else if let some p := parentInCid x then
        if !acc.any (· == p) then acc := p :: acc
      else if expanded.contains x then
        ok := false; break
      else
        expanded := expanded.insert x
        let mut vis : Std.HashSet Var := ({} : Std.HashSet Var).insert x
        let mut q : Array Var := #[x]
        let mut hd : Nat := 0
        for _ in List.range 64 do
          if h : hd < q.size then
            let cur := q[hd]
            hd := hd + 1
            for p in f.parentsOf.getD cur [] do
              if !vis.contains p then
                vis := vis.insert p
                q := q.push p
          else
            break
        let mut chosen : Option (List Var) := none
        for cur in q do
          match (f.multiImpl.getD cur []).find? (fun P => !P.isEmpty && P.all inCid) with
          | some P => chosen := some P; break
          | none => pure ()
        if chosen.isNone then
          for cur in q do
            match (f.multiImpl.getD cur []).find? (fun P => !P.isEmpty && P.all boolSet.contains) with
            | some P => chosen := some P; break
            | none => pure ()
        match chosen with
        | some P =>
            for p in P do
              if !next.any (· == p) then next := p :: next
        | none => ok := false; break
    if !ok then return none
    frontier := next.reverse
  if frontier.isEmpty && !acc.isEmpty then return some acc.reverse
  return none

/-- Untrusted top-down ancestor chain `[top, ..., v]` walking `parentsOf`. -/
private def rootChain (parentsOf : Std.HashMap Var (List Var)) (v : Var) : List Var := Id.run do
  let mut chain : List Var := [v]
  let mut visited : Std.HashSet Var := ({} : Std.HashSet Var).insert v
  let mut cur := v
  for _ in List.range 1024 do
    match (parentsOf.getD cur []).find? (fun p => !visited.contains p) with
    | some p =>
        visited := visited.insert p
        chain := p :: chain
        cur := p
    | none => break
  return chain

/-- Untrusted hierarchical `SignedCert` builder (`O(|entries| · depth)`).
Verified by `checkSignedCert` + `normalizeTerms (certCollect 1 cert []) = target`. -/
private def buildSignedCertRec (boolSet : Std.HashSet Var) (f : Facts F) :
    Nat → RootCond → List (Var × Bool) → Option SignedCert
  | 0, _, _ => none
  | _, _, [] => some .zero
  | _, root, [(v, true)] =>
      (findRootProof boolSet f 4 v root).map (.var v)
  | _, _, [(_, false)] => none
  | fuel + 1, root, entries => Id.run do
      -- Fast path for all-positive clique/pairs (or lifted `groupClique`) under any `root`.
      if entries.all (·.2) then
        let vs := entries.map Prod.fst
        let commonCid? : Option Nat :=
          match vs with
          | [] => none
          | v0 :: rest =>
              (f.cliqueOf.getD v0 []).find? fun cid =>
                rest.all fun v => (f.cliqueOf.getD v []).any (· == cid)
        if commonCid?.isSome || allPairsExclFlex f.exclPairs f.cliqueOf vs then
          let mut ok := true
          let mut built : List (Var × RootProof × SignedCert) := []
          for v in vs do
            match findRootProof boolSet f 4 v root with
            | some rp => built := (v, rp, .var v (.chain [])) :: built
            | none => ok := false; break
          if ok then
            let branches := SignedBranches.ofList built.reverse
            match commonCid? with
            | some cid => return some (.clique cid branches)
            | none => return some (.pairs branches)
        -- All-positive lifted `groupClique` fallback (e.g. `v63..v67 → [v52, v53]` + `v78..`).
        let reachCidsSet (v : Var) : Std.HashSet Nat := Id.run do
          let mut s : Std.HashSet Nat := {}
          for c in f.cliqueOf.getD v [] do
            s := s.insert c
          for p in f.parentsOf.getD v [] do
            for c in f.cliqueOf.getD p [] do
              s := s.insert c
          for P in f.multiImpl.getD v [] do
            match P with
            | [] => pure ()
            | p0 :: restP =>
                for c in f.cliqueOf.getD p0 [] do
                  if restP.all fun p => (f.cliqueOf.getD p []).any (· == c) then
                    s := s.insert c
          return s
        let reachCidsList (v : Var) : List Nat := Id.run do
          let mut seen : Std.HashSet Nat := {}
          let mut out : List Nat := []
          let push (c : Nat) (s : Std.HashSet Nat) (acc : List Nat) : Std.HashSet Nat × List Nat :=
            if s.contains c then (s, acc) else (s.insert c, c :: acc)
          for c in (f.cliqueOf.getD v []).reverse do
            let r := push c seen out; seen := r.1; out := r.2
          for p in f.parentsOf.getD v [] do
            for c in (f.cliqueOf.getD p []).reverse do
              let r := push c seen out; seen := r.1; out := r.2
          for P in f.multiImpl.getD v [] do
            match P with
            | [] => pure ()
            | p0 :: restP =>
                for c in (f.cliqueOf.getD p0 []).reverse do
                  if restP.all fun p => (f.cliqueOf.getD p []).any (· == c) then
                    let r := push c seen out; seen := r.1; out := r.2
          return out.reverse
        let candCids : List Nat := Id.run do
          match vs with
          | [] => return []
          | v0 :: restVs =>
              let mut cur := reachCidsList v0
              for v in restVs do
                if cur.isEmpty then break
                let sv := reachCidsSet v
                cur := cur.filter sv.contains
              if !cur.isEmpty then
                return cur.take 48
              -- Fallback for 2-hop lifts: oldest/lowest-cid cliques across `vs`.
              let mut seen : Std.HashSet Nat := {}
              let mut out : List Nat := []
              for v in vs do
                for c in (f.cliqueOf.getD v []).reverse.take 24 do
                  if !seen.contains c && out.length < 48 then
                    seen := seen.insert c
                    out := c :: out
              return out.reverse
        for cid in candCids do
          let mut comps : Array (List Var × List Var) := #[]
          let mut liftedAll := true
          for v in vs do
            match liftVarToClique boolSet f cid v with
            | some g =>
                let gHash := Std.HashSet.ofList g
                let mut mergedIdx : List Nat := []
                for idx in List.range comps.size do
                  if comps[idx]!.1.any gHash.contains then
                    mergedIdx := idx :: mergedIdx
                let mut newBs := g
                let mut newVs : List Var := [v]
                let mut nextComps : Array (List Var × List Var) := #[]
                for idx in List.range comps.size do
                  if mergedIdx.any (· == idx) then
                    for b in comps[idx]!.1 do
                      if !newBs.any (· == b) then newBs := b :: newBs
                    newVs := comps[idx]!.2 ++ newVs
                  else
                    nextComps := nextComps.push comps[idx]!
                nextComps := nextComps.push (newBs, newVs)
                comps := nextComps
            | none => liftedAll := false; break
          if liftedAll && comps.size ≥ 2 then
            let mut builtGroups : List (List Var × RootProofList × SignedCert) := []
            let mut okGroups := true
            for (cBs, cVs) in comps do
              let mut rpsRev : List RootProof := []
              let mut okRps := true
              for b in cBs do
                match findRootProof boolSet f 4 b root with
                | some rp => rpsRev := rp :: rpsRev
                | none => okRps := false; break
              if !okRps then okGroups := false; break
              let sub? : Option SignedCert :=
                match cBs, cVs with
                | [b], [v] =>
                    if b == v then some (.var b (.chain []))
                    else (findRootProof boolSet f 4 v (.sum [b])).map (.var v)
                | _, _ =>
                    buildSignedCertRec boolSet f fuel (.sum cBs) (cVs.map (·, true))
              match sub? with
              | some sub =>
                  builtGroups := (cBs, RootProofList.ofList rpsRev.reverse, sub) :: builtGroups
              | none => okGroups := false; break
            if okGroups then
              return some (.groupClique cid (SignedGroups.ofList builtGroups.reverse))
      -- Standard single-parent choice-tree decomposition.
      let stdCert? : Option SignedCert := Id.run do
        let mut chains : Array (Var × Bool × List Var) := Array.emptyWithCapacity entries.length
        for (u, sign) in entries do
          let ch? : Option (List Var) := match root with
            | .none => some (rootChain f.parentsOf u)
            | .var r =>
                match findPathBfs f.parentsOf u r with
                | some path =>
                    if path.isEmpty then none
                    else some ((u :: path.dropLast).reverse)
                | none => none
            | .sum _ => some (rootChain f.parentsOf u)
          match ch? with
          | some ch => chains := chains.push (u, sign, ch)
          | none => return none
        let mut work := chains
        for _ in List.range 1024 do
          if work.isEmpty then break
          match work[0]!.2.2.head? with
          | none => break
          | some h0 =>
              if work.all (fun e => e.2.2.head? == some h0) then
                if work.any (fun e => e.1 == h0 && e.2.1) then
                  let some pRp := findRootProof boolSet f 4 h0 root | return none
                  let restFlipped : List (Var × Bool) :=
                    entries.filterMap fun (u, s) =>
                      if u == h0 then none else some (u, !s)
                  match buildSignedCertRec boolSet f fuel (.var h0) restFlipped with
                  | some sub => return some (.diff h0 pRp sub)
                  | none => return none
                else if work.any (fun e => e.1 == h0) then
                  return none
                else
                  work := work.map fun (u, s, ch) => (u, s, ch.tail)
              else
                break
        let mut groupMap : Std.HashMap Var (List (Var × Bool)) := {}
        let mut branchOrder : List Var := []
        for (u, s, ch) in work do
          match ch.head? with
          | none => return none
          | some b =>
              if !groupMap.contains b then
                branchOrder := b :: branchOrder
              groupMap := groupMap.insert b ((u, s) :: groupMap.getD b [])
        let branchVars := branchOrder.reverse
        if branchVars.length < 2 then return none
        let commonCid? : Option Nat :=
          match branchVars with
          | [] => none
          | b0 :: rest =>
              (f.cliqueOf.getD b0 []).find? fun cid =>
                rest.all fun b => (f.cliqueOf.getD b []).any (· == cid)
        if commonCid?.isNone && !allPairsExclFlex f.exclPairs f.cliqueOf branchVars then
          return none
        let mut built : List (Var × RootProof × SignedCert) := []
        for b in branchVars do
          let some bRp := findRootProof boolSet f 4 b root | return none
          let grp := groupMap.getD b []
          let sub? : Option SignedCert :=
            match grp with
            | [(u, true)] =>
                if u == b then some (.var b (.chain []))
                else (findPathBfs f.parentsOf u b).map (fun p => .var u (.chain p))
            | _ =>
                if grp.any (fun e => e.1 == b && e.2) then
                  let restFlipped := grp.filterMap fun (u, s) =>
                    if u == b then none else some (u, !s)
                  (buildSignedCertRec boolSet f fuel (.var b) restFlipped).map (.diff b (.chain []))
                else
                  buildSignedCertRec boolSet f fuel (.var b) grp
          match sub? with
          | some sub => built := (b, bRp, sub) :: built
          | none => return none
        let branches := SignedBranches.ofList built.reverse
        match commonCid? with
        | some cid => return some (.clique cid branches)
        | none => return some (.pairs branches)
      if let some cert := stdCert? then
        return some cert
      -- Multi-parent difference fallback (`Σ rs - sub`, plus disjoint `groupClique` if needed).
      let posEntries := entries.filter (·.2)
      let negEntries := entries.filter (!·.2)
      if negEntries.isEmpty || posEntries.length < 2 then return none
      let negSet := Std.HashSet.ofList (negEntries.map Prod.fst)
      let (descPos, topPos) := posEntries.partition fun (u, _) =>
        hasStrictAncestorIn f u negSet
      let rs := topPos.map Prod.fst
      if rs.length < 2 || !fastNodup rs || !rs.all boolSet.contains then return none
      let commonCid? : Option Nat :=
        match rs with
        | [] => none
        | r0 :: rest =>
            (f.cliqueOf.getD r0 []).find? fun cid =>
              rest.all fun r => (f.cliqueOf.getD r []).any (· == cid)
      if commonCid?.isNone && !allPairsExclFlex f.exclPairs f.cliqueOf rs then return none
      let mut rRpsRev : List RootProof := []
      for r in rs do
        match findRootProof boolSet f 4 r root with
        | some rp => rRpsRev := rp :: rRpsRev
        | none => return none
      let rRps := RootProofList.ofList rRpsRev.reverse
      let subEntries : List (Var × Bool) :=
        negEntries.map (fun (u, _) => (u, true)) ++ descPos.map (fun (u, _) => (u, false))
      if let some sub := buildSignedCertRec boolSet f fuel (.sum rs) subEntries then
        return some (.sumDiff rs commonCid? rRps sub)
      -- Disjoint clique-group fallback when multiple negatives belong to disjoint subsets of `rs`.
      let some cid := commonCid? | return none
      let mut comps : Array (List Var × List (Var × Bool)) := #[]
      let mut assignedPos : Std.HashSet Var := {}
      let mut groupedAll := true
      for (nu, _) in negEntries do
        match findRootProof boolSet f 4 nu (.sum rs) with
        | some rp =>
            let targetSet : List Var :=
              (rootProofTargets nu rp).foldl (fun acc x => if acc.any (· == x) then acc else x :: acc) []
            if targetSet.isEmpty then groupedAll := false; break
            let tHash := Std.HashSet.ofList targetSet
            let mut mergedIdx : List Nat := []
            for idx in List.range comps.size do
              if comps[idx]!.1.any tHash.contains then
                mergedIdx := idx :: mergedIdx
            let mut newPos := targetSet
            let mut newSubs : List (Var × Bool) := [(nu, true)]
            let mut nextComps : Array (List Var × List (Var × Bool)) := #[]
            for idx in List.range comps.size do
              if mergedIdx.any (· == idx) then
                for v in comps[idx]!.1 do
                  if !newPos.any (· == v) then newPos := v :: newPos
                newSubs := comps[idx]!.2 ++ newSubs
              else
                nextComps := nextComps.push comps[idx]!
            nextComps := nextComps.push (newPos, newSubs)
            comps := nextComps
            for v in targetSet do assignedPos := assignedPos.insert v
        | none => groupedAll := false; break
      if !groupedAll || comps.isEmpty then return none
      -- Attach any `descPos` to the unique component containing its negative ancestor.
      for (du, _) in descPos do
        let mut placed := false
        for idx in List.range comps.size do
          let compNegs := Std.HashSet.ofList (comps[idx]!.2.filterMap fun (v, s) => if s then some v else none)
          if hasStrictAncestorIn f du compNegs then
            comps := comps.set! idx (comps[idx]!.1, (du, false) :: comps[idx]!.2)
            placed := true
            break
        if !placed then return none
      -- Remaining uncovered vars in `rs` form singleton pass-through groups.
      let remRs := rs.filter fun r => !assignedPos.contains r
      if comps.size + remRs.length < 2 then return none
      let mut builtGroups : List (List Var × RootProofList × SignedCert) := []
      for (cRs, cSubs) in comps do
        let mut gRpsRev : List RootProof := []
        for r in cRs do
          match findRootProof boolSet f 4 r root with
          | some rp => gRpsRev := rp :: gRpsRev
          | none => return none
        let gRps := RootProofList.ofList gRpsRev.reverse
        let gCert? : Option SignedCert :=
          match cRs with
          | [r] =>
              (buildSignedCertRec boolSet f fuel (.var r) cSubs).map (.diff r (.chain []))
          | _ =>
              let idRps := RootProofList.ofList (cRs.map fun _ => .chain [])
              (buildSignedCertRec boolSet f fuel (.sum cRs) cSubs).map (.sumDiff cRs (some cid) idRps)
        match gCert? with
        | some gc => builtGroups := (cRs, gRps, gc) :: builtGroups
        | none => return none
      for r in remRs do
        match findRootProof boolSet f 4 r root with
        | some rp => builtGroups := ([r], .cons rp .nil, .var r (.chain [])) :: builtGroups
        | none => return none
      return some (.groupClique cid (SignedGroups.ofList builtGroups.reverse))

private def buildSignedCert (boolSet : Std.HashSet Var) (f : Facts F)
    (entries : List (Var × Bool)) : Option SignedCert :=
  buildSignedCertRec boolSet f (entries.length + 1) .none entries

/-- Check whether `a` or `1 - a` was directly recorded in `f.directBool`. -/
def checkDirectBool (f : Facts F) (a : List (Var × F) × F) : Bool :=
  checkDirectBoolMap f.directBool a

/-- Extract `(pos, neg, r)` from a `±k`-coefficient affine form `a` with both
`pos` and `neg` nonempty (`affineDenote w a = 0 → Σ pos - Σ neg = r`). -/
private def pmAffineOf (a : List (Var × F) × F) : Option (List Var × List Var × F) :=
  match a.1 with
  | [] => none
  | (_, k0) :: _ =>
      if k0 == 0 || k0 == -k0 then none
      else if a.1.all (fun t => t.2 == k0 || t.2 == -k0) && isStrictAsc (a.1.map Prod.fst) then
        let pos := (a.1.filter fun t => t.2 == k0).map Prod.fst
        let neg := (a.1.filter fun t => t.2 == -k0).map Prod.fst
        if !pos.isEmpty && !neg.isEmpty then some (pos, neg, -a.2 * k0⁻¹)
        else none
      else none

/-- Fast check whether `Σ P` is already certified boolean (singleton, `directBool`,
common clique `cid`, or small pairwise-exclusive sum). -/
private def isKnownBoolSum (boolSet : Std.HashSet Var) (f : Facts F) (P : List Var) : Bool :=
  match P with
  | [] => true
  | [p] => boolSet.contains p
  | p0 :: rest =>
      if checkDirectBool f (P.map fun v => (v, (1 : F)), (0 : F)) then true
      else if P.all boolSet.contains then
        if (f.cliqueOf.getD p0 []).any (fun cid => rest.all fun p => (f.cliqueOf.getD p []).any (· == cid)) then
          true
        else P.length ≤ 64 && allPairsExclFlex f.exclPairs f.cliqueOf P
      else false

private def addParentImpls (f : Facts F) (A P : List Var) (cond : Bool) : Facts F :=
  if !cond then f
  else match P with
    | [] => f
    | [p] => f.addImpls A p
    | _ => f.addMultiImpls A P

/-- Form A mixed-sign exclusion: `(Σ A) · (1 - Σ P + Σ N) = 0` with `Σ P ∈ {0, 1}`
forces `A ⊥ N` and `A → Σ P = 1`. -/
private def recordMixedFormA (boolSet : Std.HashSet Var) (f : Facts F)
    (A P N : List Var) : Facts F :=
  if isKnownBoolSum boolSet f P &&
      noRootFrom 1 N.length (0 : F) && noRootFrom 1 N.length (-1 : F) then
    let f :=
      if A.length * N.length ≤ 4096 || A.length ≤ 4 || N.length ≤ 4 then
        f.addExclPairs A N
      else f
    addParentImpls f A P (noRootFrom 0 (N.length + 1) (-1 : F))
  else f

/-- Form B mixed-sign exclusion: `(Σ A) · (Σ P - Σ N) = 0` with `A ⊆ N` and `Σ P ∈ {0, 1}`
forces `A` to be a clique, `A ⊥ N`, and `A → Σ P = 1`. -/
private def recordMixedFormB (boolSet : Std.HashSet Var) (f : Facts F)
    (A P N : List Var) : Facts F :=
  if isSubsetSorted A N && isKnownBoolSum boolSet f P &&
      noRootFrom 2 (N.length - 1) (0 : F) && noRootFrom 2 (N.length - 1) (1 : F) then
    let f := f.addClique A
    let f :=
      if A.length * N.length ≤ 4096 || A.length ≤ 4 || N.length ≤ 4 then
        f.addExclPairs A N
      else f
    addParentImpls f A P (noRootFrom 1 N.length (0 : F))
  else f

private def recordMixedPair (boolSet : Std.HashSet Var) (f : Facts F)
    (affU affPM : List (Var × F) × F) : Facts F :=
  match uniformOf affU, pmAffineOf affPM with
  | some (A, ra), some (pos, neg, r) =>
      if ra == 0 && A.all boolSet.contains && pos.all boolSet.contains &&
          neg.all boolSet.contains && noRootFrom 1 A.length (0 : F) then
        if r == -1 then recordMixedFormA boolSet f A neg pos
        else if r == 1 then recordMixedFormA boolSet f A pos neg
        else if r == 0 then
          let f1 := recordMixedFormB boolSet f A pos neg
          recordMixedFormB boolSet f1 A neg pos
        else f
      else f
  | _, _ => f

/-- Pass 2b: extract mixed-sign sibling-block exclusions over pre-parsed products
using the cliques and `directBool` forms collected in Pass 1 and Pass 2a. -/
private def collectMixedFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))) : Facts F :=
  mulAffs.foldl (fun acc (affA, affB) =>
    let acc1 := recordMixedPair boolSet acc affA affB
    recordMixedPair boolSet acc1 affB affA) f

private def isKnownBoolAffWithFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (a : List (Var × F) × F) : Bool :=
  if isKnownBoolAff boolSet f.directBool a then true
  else if a.2 == 0 && !a.1.isEmpty && a.1.all (fun t => t.2 == 1) then
    let P := a.1.map Prod.fst
    fastNodup P && isKnownBoolSum boolSet f P
  else if a.2 == 1 && !a.1.isEmpty && a.1.all (fun t => t.2 == -1) then
    let P := a.1.map Prod.fst
    fastNodup P && isKnownBoolSum boolSet f P
  else false

private def parentSumOf (boolSet : Std.HashSet Var) (f : Facts F)
    (a : List (Var × F) × F) : Option (List Var) :=
  if a.2 == 0 && !a.1.isEmpty &&
      (a.1.all (fun t => t.2 == 1) || a.1.all (fun t => t.2 == -1)) then
    let P := a.1.map Prod.fst
    if fastNodup P && isKnownBoolSum boolSet f P then some P else none
  else none

private def addDirectBoolList (f : Facts F) : List (List (Var × F) × F) → Facts F
  | [] => f
  | x :: rest => addDirectBoolList (f.addDirectBool x) rest

private def hasCommonClique (f : Facts F) : List Var → Bool
  | [] | [_] => true
  | v0 :: rest =>
      (f.cliqueOf.getD v0 []).any fun cid =>
        rest.all fun v => (f.cliqueOf.getD v []).any (· == cid)

private def extractChainCliqueVars (boolSet : Std.HashSet Var) (f : Facts F) :
    List (List (Var × F) × F) → List Var
  | [] => []
  | x :: rest =>
      let restVars := extractChainCliqueVars boolSet f rest
      match uniformOf x with
      | some (A, r) =>
          if r == 0 && A.all boolSet.contains && noRootFrom 1 A.length (0 : F) &&
              (A.length ≤ 1 ||
                (isKnownBoolSum boolSet f A &&
                  noRootFrom 2 (A.length - 1) (0 : F) && noRootFrom 2 (A.length - 1) (1 : F))) then
            A ++ restVars
          else restVars
      | none => restVars

private def extractChainUniformVars (boolSet : Std.HashSet Var) :
    List (List (Var × F) × F) → List Var
  | [] => []
  | x :: rest =>
      let restVars := extractChainUniformVars boolSet rest
      match uniformOf x with
      | some (A, r) =>
          if r == 0 && A.all boolSet.contains && noRootFrom 1 A.length (0 : F) then
            A ++ restVars
          else restVars
      | none => restVars

private def applyOneChainFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (xs : List (List (Var × F) × F)) (Pend : List (Var × F) × F) : Facts F :=
  let f1 :=
    if isKnownBoolAffWithFacts boolSet f Pend then
      addDirectBoolList f xs
    else if isKnownBoolAffWithFacts boolSet f (negAff Pend) then
      addDirectBoolList f (xs.map negAff)
    else f
  let cVars := extractChainCliqueVars boolSet f1 xs
  let f2 := if hasCommonClique f1 cVars then f1 else f1.addClique cVars
  match parentSumOf boolSet f2 Pend with
  | some P => addParentImpls f2 (extractChainUniformVars boolSet xs) P true
  | none => f2

private def collectPrefixChainFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (edges : List ((List (Var × F) × F) × (List (Var × F) × F))) : Facts F :=
  let chains := collectPrefixChains edgeMap (isKnownBoolAffWithFacts boolSet f) edges
  chains.foldl (fun acc ch => applyOneChainFacts boolSet acc ch.1 ch.2) f

private def diffBoolOf (a : List (Var × F) × F) : Option (List Var × List Var) :=
  if (a.2 == 0 || a.2 == 1) && ((1 : F) != (-1 : F)) &&
      a.1.all (fun t => t.2 == 1 || t.2 == -1) then
    let pos := (a.1.filter fun t => t.2 == 1).map Prod.fst
    let neg := (a.1.filter fun t => t.2 == -1).map Prod.fst
    if fastNodup pos && fastNodup neg then
      if a.2 == 0 then some (pos, neg) else some (neg, pos)
    else none
  else none

private def applyCliqueSubstForCid (f : Facts F) (P N : List Var) (cid : Nat) : Facts F :=
  let C := f.cliqueMembers.getD cid []
  let pSet := Std.HashSet.ofList P
  let restC := C.filter fun v => !pSet.contains v
  let merged := N ++ restC
  if restC.isEmpty || hasCommonClique f merged then f
  else f.addClique merged

private def applyCliqueSubstList (f : Facts F) (P N : List Var) : List Nat → Facts F
  | [] => f
  | cid :: rest => applyCliqueSubstList (applyCliqueSubstForCid f P N cid) P N rest

private def applyOneDirectSubst (boolSet : Std.HashSet Var) (f : Facts F)
    (a : List (Var × F) × F) : Facts F :=
  match diffBoolOf a with
  | none => f
  | some (P, N) =>
      if N.isEmpty then
        if P.length ≥ 2 && P.all boolSet.contains &&
            noRootFrom 2 (P.length - 1) (0 : F) && noRootFrom 2 (P.length - 1) (1 : F) &&
            !hasCommonClique f P then
          f.addClique P
        else f
      else if P.isEmpty then f
      else if P.all boolSet.contains && N.all boolSet.contains &&
          noRootFrom 1 N.length (0 : F) && noRootFrom 1 N.length (-1 : F) then
        let f1 :=
          if isKnownBoolSum boolSet f P then
            let fa := addParentImpls f N P true
            if N.length ≥ 2 && noRootFrom 2 (N.length - 1) (0 : F) &&
                noRootFrom 2 (N.length - 1) (-1 : F) && noRootFrom 2 (N.length - 1) (1 : F) &&
                !hasCommonClique fa N then
              fa.addClique N
            else fa
          else f
        if f1.nextClique < 1024 && noRootFrom 2 (N.length - 1) (0 : F) &&
            noRootFrom 2 (N.length - 1) (-1 : F) && noRootFrom 2 (N.length - 1) (1 : F) then
          match P with
          | [] => f1
          | p0 :: restP =>
              let cids := ((f1.cliqueOf.getD p0 []).filter fun cid =>
                restP.all fun p => (f1.cliqueOf.getD p []).any (· == cid)).reverse.take 32
              applyCliqueSubstList f1 P N cids
        else f1
      else f

private def collectDirectSubstFacts (boolSet : Std.HashSet Var) : Nat → Facts F → Facts F
  | 0, f => f
  | fuel + 1, f =>
      let f' := f.directList.foldl (applyOneDirectSubst boolSet) f
      if f'.nextClique > f.nextClique then
        collectDirectSubstFacts boolSet fuel f'
      else f'

private def checkBuiltSignedCert (boolSet : Std.HashSet Var) (f : Facts F)
    (target : List (Var × F)) : Bool :=
  match buildSignedCert boolSet f (target.map fun t => (t.1, t.2 == 1)) with
  | some cert =>
      checkSignedCert boolSet f .none cert &&
        decide (normalizeTerms (certCollect (1 : F) cert []) = target)
  | none => false

/-- Fast affine check on a pre-parsed affine form `(terms, c)`: checks `directBool`,
forced-zero elimination, linear-time hierarchical `SignedCert`, and bounded
pairwise-exclusion fallback. -/
private def boolAffineCheckRaw (boolSet : Std.HashSet Var) (f : Facts F)
    (aff : List (Var × F) × F) : Bool :=
  let (terms, c) := aff
  if checkDirectBool f (terms, c) then true
  else
    let live := terms.filter fun t => !f.forced.contains t.1
    if live.isEmpty then c == 0 || c == 1
    else if checkDirectBool f (live, c) then true
    else if (c == 0 || c == 1) &&
        live.all (fun t => (t.2 == 1 || t.2 == -1) && boolSet.contains t.1) then
      let target := if c == 0 then live else negTerms live
      if checkBuiltSignedCert boolSet f target then true
      else
        target.all (fun t => t.2 == 1) &&
          allPairsExclFlex f.exclPairs f.cliqueOf (target.map Prod.fst)
    else false

/-- Fast affine check: checks `directBool`, forced-zero elimination, linear-time
hierarchical `SignedCert` (arbitrary-depth nested/propagated choice trees),
and bounded pairwise-exclusion fallback. -/
def boolAffineCheck (boolSet : Std.HashSet Var) (f : Facts F) (e : ArithExpr F) : Bool :=
  match affineOf e with
  | none => false
  | some aff => boolAffineCheckRaw boolSet f aff

/-- Early-pruned, fuel-bounded branch-and-bound DFS over boolean variables.
Each step `(v, ready)` decides `v ∈ {0, 1}` and checks constraints `ready`
whose variables are now all decided. Returns `(true, remainingFuel)` only when
every satisfying 0/1 extension yields `e ∈ {0, 1}`. -/
def dfsSteps (e : ArithExpr F) (forced : Std.HashSet Var)
    (exclPairs : Std.HashSet (Var × Var)) (cliqueOf : Std.HashMap Var (List Nat))
    (assigned : List Var) (fuel : Nat) : List (Var × List (ArithExpr F)) → Bool × Nat
  | [] =>
      (decide (e.denote (indicator assigned) = 0) || decide (e.denote (indicator assigned) = 1), fuel)
  | (v, ready) :: rest =>
      match fuel with
      | 0 => (false, 0)
      | fuel' + 1 =>
          let (ok0, f1) :=
            if ready.all fun c => decide (c.denote (indicator assigned) = 0) then
              dfsSteps e forced exclPairs cliqueOf assigned fuel' rest
            else (true, fuel')
          if !ok0 then (false, f1)
          else if forced.contains v || assigned.any (fun u => pairExcl exclPairs cliqueOf u v) then
            (true, f1)
          else
            let assigned1 := v :: assigned
            if ready.all fun c => decide (c.denote (indicator assigned1) = 0) then
              dfsSteps e forced exclPairs cliqueOf assigned1 f1 rest
            else (true, f1)

/-- Bucket `localCs` along `cols`, placing each constraint at the first step
where all its variables are in `v :: fixed`. -/
def bucketStepsAux (fixed : List Var) :
    List Var → List (ArithExpr F) → List (Var × List (ArithExpr F))
  | [], _ => []
  | v :: vs, remCs =>
      let fixed' := v :: fixed
      let (ready, later) := remCs.partition fun c => (varsOf c).all (· ∈ fixed')
      (v, ready) :: bucketStepsAux fixed' vs later

/-- Verified DFS wrapper: validates the candidate column order `cols` and
constraint indices `cIdxs` against `csArr` and `boolSet`, then runs `dfsSteps`. -/
def runVerifiedDfs (csArr : Array (ArithExpr F)) (boolSet : Std.HashSet Var) (f : Facts F)
    (e : ArithExpr F) (cols : List Var) (cIdxs : List Nat) (fuel : Nat) : Bool :=
  let colSet := Std.HashSet.ofList cols
  if fastNodup cols && cols.all boolSet.contains && (varsOf e).all colSet.contains then
    let localCs := cIdxs.filterMap fun idx => csArr[idx]?
    let steps := bucketStepsAux [] cols localCs
    (dfsSteps e f.forced f.exclPairs f.cliqueOf [] fuel steps).1
  else false

private def varsOfAcc : ArithExpr F → List Var → List Var
  | .const _, acc => acc
  | .var v, acc => v :: acc
  | .add x y, acc | .sub x y, acc | .mul x y, acc => varsOfAcc x (varsOfAcc y acc)

private def fastVarsDedup (e : ArithExpr F) : List Var :=
  ((varsOfAcc e []).foldl (fun (seen, acc) v =>
    if seen.contains v then (seen, acc)
    else (seen.insert v, v :: acc)) (({} : Std.HashSet Var), [])).2

/-- Untrusted heuristic: close `seed` under small boolean constraints touching it
up to `cap` variables, then greedily order columns to complete constraints early. -/
def planDfsOrder (boolZeros : Array (Nat × List Var)) (varToZeros : Std.HashMap Var (List Nat))
    (seed : List Var) (cap : Nat) (expand : Bool) : List Var × List Nat := Id.run do
  let mut s : List Var := seed
  let mut inS : Std.HashSet Var := s.foldl (fun acc v => acc.insert v) {}
  if expand && s.length < cap then
    for _ in List.range cap do
      let mut candIdxs : Std.HashSet Nat := {}
      let mut cands : Array (List Var) := #[]
      for v in s do
        for zi in varToZeros.getD v [] do
          if !candIdxs.contains zi then
            candIdxs := candIdxs.insert zi
            if let some (_, zs) := boolZeros[zi]? then
              if zs.any (fun u => !inS.contains u) then
                cands := cands.push zs
      let sorted := cands.qsort (fun a b => a.length < b.length)
      let mut grew := false
      for zs in sorted do
        let extra := zs.filter fun u => !inS.contains u
        if !extra.isEmpty && s.length + extra.length ≤ cap then
          for u in extra do
            inS := inS.insert u
            s := u :: s
          grew := true
      if !grew then break
  let mut seenZ : Std.HashSet Nat := {}
  let mut localZ : Array (Nat × List Var) := #[]
  for v in s do
    for zi in varToZeros.getD v [] do
      if !seenZ.contains zi then
        seenZ := seenZ.insert zi
        if let some (cIdx, zs) := boolZeros[zi]? then
          if zs.all inS.contains then
            localZ := localZ.push (cIdx, zs)
  let mut ordered : List Var := []
  let mut done : Std.HashSet Var := {}
  let mut rem : Array Var := s.toArray
  for _ in List.range s.length do
    if rem.isEmpty then break
    let mut bestIdx := 0
    let mut bestKey : Nat × Nat := (0, 0)
    for i in List.range rem.size do
      let v := rem[i]!
      let mut complete := 0
      let mut incident := 0
      for (_, zs) in localZ do
        if zs.contains v then
          incident := incident + 1
          if zs.all (fun u => u == v || done.contains u) then
            complete := complete + 1
      if i == 0 || complete > bestKey.1 || (complete == bestKey.1 && incident > bestKey.2) then
        bestIdx := i
        bestKey := (complete, incident)
    let chosen := rem[bestIdx]!
    done := done.insert chosen
    ordered := chosen :: ordered
    rem := rem.eraseIdx! bestIdx
  return (ordered.reverse, localZ.toList.map Prod.fst)

/-- Run bounded, verified DFS over either `e`'s own support (`expand = false`) or
its closed boolean neighborhood (`expand = true`), evaluated lazily only when
faster structural and affine checks do not already certify `e`. -/
def checkExprDfs (csArr : Array (ArithExpr F))
    (boolSet : Std.HashSet Var) (f : Facts F)
    (boolZeros : Array (Nat × List Var)) (varToZeros : Std.HashMap Var (List Nat))
    (e : ArithExpr F) (expand : Bool) (fuel : Nat) : Bool :=
  let seed := fastVarsDedup e
  if !expand && seed.length > 18 then false
  else
    let plan := planDfsOrder boolZeros varToZeros seed 18 expand
    runVerifiedDfs csArr boolSet f e plan.1 plan.2 fuel

private def isConstOne : ArithExpr F → Bool
  | .const k => k == 1
  | _ => false

/-- Phase-1 fast checker requiring no `buildBoolZeroIndex`: structural constants/vars,
products/complements, `directBool`, and `O(N · depth)` `SignedCert` affine checks. -/
def checkExprNoDfs (boolSet : Std.HashSet Var) (f : Facts F) : ArithExpr F → Bool
  | .const k => k == 0 || k == 1
  | .var v => f.forced.contains v || boolSet.contains v
  | .mul x y =>
      (checkExprNoDfs boolSet f x && checkExprNoDfs boolSet f y) ||
      boolAffineCheck boolSet f (.mul x y)
  | .sub x y =>
      (isConstOne x && checkExprNoDfs boolSet f y) ||
      boolAffineCheck boolSet f (.sub x y)
  | .add x y =>
      boolAffineCheck boolSet f (.add x y)

/-- Phase-2 fallback check (invoked lazily only for enables not discharged by `checkExprNoDfs`):
structural recursion with DFS over support / boolean neighborhood and direct polynomial identity. -/
def checkExprFallback (cs : List (ArithExpr F)) (csArr : Array (ArithExpr F))
    (boolSet : Std.HashSet Var) (f : Facts F)
    (boolZeros : Array (Nat × List Var)) (varToZeros : Std.HashMap Var (List Nat))
    (e : ArithExpr F) : Bool :=
  boolAffineCheck boolSet f e ||
    checkExprDfs csArr boolSet f boolZeros varToZeros e false (1 <<< 14) ||
    checkExprDfs csArr boolSet f boolZeros varToZeros e true (1 <<< 20) ||
    boolDirect cs e

def checkExprFast (cs : List (ArithExpr F)) (csArr : Array (ArithExpr F))
    (boolSet : Std.HashSet Var) (f : Facts F)
    (boolZeros : Array (Nat × List Var)) (varToZeros : Std.HashMap Var (List Nat)) :
    ArithExpr F → Bool
  | .const k => k == 0 || k == 1
  | .var v => f.forced.contains v || boolSet.contains v
  | .mul x y =>
      (checkExprFast cs csArr boolSet f boolZeros varToZeros x &&
        checkExprFast cs csArr boolSet f boolZeros varToZeros y) ||
      checkExprFallback cs csArr boolSet f boolZeros varToZeros (.mul x y)
  | .sub x y =>
      ((isConstOne x || Poly.Identical (Poly.ofExpr x) (Poly.const 1)) &&
        checkExprFast cs csArr boolSet f boolZeros varToZeros y) ||
      checkExprFallback cs csArr boolSet f boolZeros varToZeros (.sub x y)
  | .add x y =>
      checkExprFallback cs csArr boolSet f boolZeros varToZeros (.add x y)

/-- Build the inverted index of boolean-only constraints lazily (only if Phase-1 leaves
unresolved enables), using O(1) `List Nat` cons (zero array-cloning RC=2 overhead). -/
def buildBoolZeroIndex (cs : List (ArithExpr F)) (boolSet : Std.HashSet Var) :
    Array (Nat × List Var) × Std.HashMap Var (List Nat) := Id.run do
  let mut zeros : Array (Nat × List Var) := #[]
  let mut byVar : Std.HashMap Var (List Nat) := {}
  let mut cIdx := 0
  for c in cs do
    let vs := fastVarsDedup c
    if !vs.isEmpty && vs.all boolSet.contains then
      let zi := zeros.size
      zeros := zeros.push (cIdx, vs)
      for v in vs do
        byVar := byVar.insert v (zi :: byVar.getD v [])
    cIdx := cIdx + 1
  return (zeros, byVar)

/-- `O(E)` hash-bucketed deduplication of enable expressions (no `Hashable F` needed). -/
private def exprHash : ArithExpr F → UInt64
  | .const _ => 1
  | .var v => mixHash 2 (hash v)
  | .add x y => mixHash 3 (mixHash (exprHash x) (exprHash y))
  | .sub x y => mixHash 5 (mixHash (exprHash x) (exprHash y))
  | .mul x y => mixHash 7 (mixHash (exprHash x) (exprHash y))

private def fastDedupExprAux (seen : Std.HashMap UInt64 (List (ArithExpr F)))
    (acc : List (ArithExpr F)) : List (ArithExpr F) → List (ArithExpr F)
  | [] => acc
  | x :: rest =>
      let h := exprHash x
      let bucket := seen.getD h []
      if bucket.any (fun y => decide (y = x)) then
        fastDedupExprAux seen acc rest
      else
        fastDedupExprAux (seen.insert h (x :: bucket)) (x :: acc) rest

private def fastDedupExpr (xs : List (ArithExpr F)) : List (ArithExpr F) :=
  fastDedupExprAux {} [] xs

private def findCoeff (v : Var) : List (Var × F) → Option F
  | [] => none
  | (u, k) :: rest => if u == v then some k else findCoeff v rest

private def substCompositeAff (vid piv : Var) (pivCoeff : F)
    (A : List (Var × F) × F) (aff : List (Var × F) × F) : List (Var × F) × F :=
  match findCoeff piv aff.1 with
  | none => aff
  | some b =>
    let lam := b * pivCoeff⁻¹
    addAff (addAff aff (scaleAffine (-lam) A)) ([(vid, lam)], 0)

private def affFresh (vid : Var) (a : List (Var × F) × F) : Bool :=
  a.1.all fun t => t.1 != vid

private def buildDirectBoolMap (dbl : List (List (Var × F) × F)) :
    Std.HashMap UInt64 (List (List (Var × F) × F)) :=
  dbl.foldl insertDirectBoolMap {}

private structure VirtState (F : Type) where
  boolSet : Std.HashSet Var
  dbl : List (List (Var × F) × F)
  linAffs : List (List (Var × F) × F)
  mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))
  remItems : List (ArithExpr F × Option (List (Var × F) × F))

private def maxVarTerms : List (Var × F) → Var
  | [] => 0
  | (v, _) :: rest => max v (maxVarTerms rest)

private def maxVarAffList : List (List (Var × F) × F) → Var
  | [] => 0
  | a :: rest => max (maxVarTerms a.1) (maxVarAffList rest)

private def maxVarMulList : List ((List (Var × F) × F) × (List (Var × F) × F)) → Var
  | [] => 0
  | (a, b) :: rest => max (max (maxVarTerms a.1) (maxVarTerms b.1)) (maxVarMulList rest)

private def maxVarRemItems : List (ArithExpr F × Option (List (Var × F) × F)) → Var
  | [] => 0
  | (_, none) :: rest => maxVarRemItems rest
  | (_, some a) :: rest => max (maxVarTerms a.1) (maxVarRemItems rest)

private def maxVarVirt (st : VirtState F) : Var :=
  max (max (maxVarAffList st.dbl) (maxVarAffList st.linAffs))
    (max (maxVarMulList st.mulAffs) (maxVarRemItems st.remItems))

private def virtStateFresh (vid : Var) (st : VirtState F) : Bool :=
  st.dbl.all (affFresh vid) &&
  st.linAffs.all (affFresh vid) &&
  st.mulAffs.all (fun p => affFresh vid p.1 && affFresh vid p.2) &&
  st.remItems.all (fun p => match p.2 with | some a => affFresh vid a | none => true)

private def findNonBoolPivot (boolSet : Std.HashSet Var) : List (Var × F) → Option (Var × F)
  | [] => none
  | (v, k) :: rest =>
    if !boolSet.contains v && k != 0 then some (v, k)
    else findNonBoolPivot boolSet rest

private def selectCompositeAux (boolSet : Std.HashSet Var) :
    List (List (Var × F) × F) → Option ((List (Var × F) × F) × Var × F × Nat) →
    Option ((List (Var × F) × F) × Var × F × Nat)
  | [], best => best
  | a :: rest, best =>
    let best' :=
      match findNonBoolPivot boolSet a.1 with
      | none => best
      | some (piv, pivCoeff) =>
        let score := a.1.length * 2 + (if a.2 == 0 then 0 else 1)
        match best with
        | none => some (a, piv, pivCoeff, score)
        | some (_, _, _, bScore) =>
          if score < bScore then some (a, piv, pivCoeff, score) else best
    selectCompositeAux boolSet rest best'

private def selectComposite (boolSet : Std.HashSet Var) (dbl : List (List (Var × F) × F)) :
    Option ((List (Var × F) × F) × Var × F) :=
  (selectCompositeAux boolSet dbl none).map fun (a, piv, k, _) => (a, piv, k)

private def applyCompositeLift (vid piv : Var) (pivCoeff : F)
    (A : List (Var × F) × F) (st : VirtState F) : VirtState F :=
  let sub := substCompositeAff vid piv pivCoeff A
  { boolSet := st.boolSet.insert vid
    dbl := st.dbl.map sub
    linAffs := st.linAffs.map sub
    mulAffs := st.mulAffs.map fun p => (sub p.1, sub p.2)
    remItems := st.remItems.map fun p => (p.1, p.2.map sub) }

private def liftComposites : Nat → VirtState F → VirtState F
  | 0, st => st
  | fuel + 1, st =>
    match selectComposite st.boolSet st.dbl with
    | none => st
    | some (A, piv, pivCoeff) =>
      let vid := maxVarVirt st + 1
      if affFresh vid A && virtStateFresh vid st then
        liftComposites fuel (applyCompositeLift vid piv pivCoeff A st)
      else st

private def checkVirtualComposite (pre : PreResult F) (remaining : List (ArithExpr F)) :
    List (ArithExpr F) :=
  match selectComposite pre.boolSet pre.directList with
  | none => remaining
  | some _ =>
    let st0 : VirtState F :=
      { boolSet := pre.boolSet
        dbl := pre.directList
        linAffs := pre.linAffs
        mulAffs := pre.mulAffs
        remItems := remaining.map fun e => (e, affineOf e) }
    let stFin := liftComposites 16 st0
    let dbV := buildDirectBoolMap stFin.dbl
    let preV : PreResult F :=
      { boolSet := stFin.boolSet
        directBool := dbV
        directList := stFin.dbl
        cascades := []
        linAffs := stFin.linAffs
        mulAffs := stFin.mulAffs }
    let edgesV := allOrientedEdges preV.mulAffs
    let edgeMapV := buildPrefixEdgeMap edgesV
    let preV2 := refineBoolWithPrefixChains edgeMapV edgesV 3 preV
    let f1a := collectFactsFromPre preV2.boolSet preV2.directBool preV2.directList preV2.linAffs preV2.mulAffs
    let f1b := collectDirectSubstFacts preV2.boolSet 2 f1a
    let f2 := collectPrefixChainFacts preV2.boolSet f1b edgeMapV edgesV
    let f3 := collectMixedFacts preV2.boolSet f2 preV2.mulAffs
    let factsV := closeForcedZeros preV2.boolSet 32
      (closeMultiImplToParents preV2.boolSet 32 (collectDirectSubstFacts preV2.boolSet 12 f3))
    stFin.remItems.filterMap fun p =>
      match p.2 with
      | some aff' => if boolAffineCheckRaw preV2.boolSet factsV aff' then none else some p.1
      | none => some p.1

/-- Fast, complete, terminating boolean-enable certificate for an unactivated
chip `c`. Checks every unique send and memory enable of `c` against `c.constraints`
(discharging `Boolean c w` for `Activation.compile c` via `boolean_of_checkChipEnables`).
Builds `buildBoolZeroIndex` lazily only when an enable is not resolved by Phase-1
structural, `directBool`, `SignedCert`, or virtual-composite checks. -/
@[nospecialize] def checkChipEnables (c : Chip F) : Bool :=
  let enables := fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))
  if enables.isEmpty then true
  else
    let cs := c.constraints
    let pre0 := collectBoolAndPre cs
    let facts0 := collectFactsFromPre pre0.boolSet pre0.directBool pre0.directList pre0.linAffs pre0.mulAffs
    let rem0 := enables.filter fun e => !checkExprNoDfs pre0.boolSet facts0 e
    if rem0.isEmpty then true
    else
      let facts0b := collectDirectSubstFacts pre0.boolSet 2
        (collectMixedFacts pre0.boolSet facts0 pre0.mulAffs)
      let rem0b := rem0.filter fun e => !checkExprNoDfs pre0.boolSet facts0b e
      if rem0b.isEmpty then true
      else
        let edges := allOrientedEdges pre0.mulAffs
        let edgeMap := buildPrefixEdgeMap edges
        let pre := refineBoolWithPrefixChains edgeMap edges 3 pre0
        let facts1a := collectFactsFromPre pre.boolSet pre.directBool pre.directList pre.linAffs pre.mulAffs
        let facts1b := collectDirectSubstFacts pre.boolSet 2 facts1a
        let facts2 := collectPrefixChainFacts pre.boolSet facts1b edgeMap edges
        let facts3 := collectMixedFacts pre.boolSet facts2 pre.mulAffs
        let facts := closeForcedZeros pre.boolSet 32
          (closeMultiImplToParents pre.boolSet 32 (collectDirectSubstFacts pre.boolSet 12 facts3))
        let remaining := rem0b.filter fun e => !checkExprNoDfs pre.boolSet facts e
        if remaining.isEmpty then true
        else
          let focusVars := remaining.flatMap fastVarsDedup
          let factsExcl := closeMultiImplExcl pre.boolSet focusVars 16
            (collectDirectSubstFacts pre.boolSet 8
              (closeMultiImplExcl pre.boolSet focusVars 16 facts))
          let remExcl := remaining.filter fun e => !checkExprNoDfs pre.boolSet factsExcl e
          if remExcl.isEmpty then true
          else
            let remVirt := checkVirtualComposite pre remExcl
            if remVirt.isEmpty then true
            else
              let csArr := cs.toArray
              let idx := buildBoolZeroIndex cs pre.boolSet
              remVirt.all (checkExprFast cs csArr pre.boolSet factsExcl idx.1 idx.2)

private def fmtField (encode : F → Nat) (k : F) : String :=
  if k == 0 then "0"
  else if k == 1 then "1"
  else if k == -1 then "-1"
  else toString (encode k)

private def fmtExpr (encode : F → Nat) : ArithExpr F → String
  | .const k => fmtField encode k
  | .var v => s!"v{v}"
  | .add x y => s!"({fmtExpr encode x} + {fmtExpr encode y})"
  | .sub x y => s!"({fmtExpr encode x} - {fmtExpr encode y})"
  | .mul x y => s!"({fmtExpr encode x} * {fmtExpr encode y})"

/-- Diagnostic summary of any enable expressions in `c` rejected by `checkChipEnables`
(purely informative; only called on error paths in `Export.lean`). -/
@[nospecialize] def diagnoseChipEnables (encode : F → Nat) (c : Chip F) : String := Id.run do
  let enables := fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))
  let cs := c.constraints
  let pre0 := collectBoolAndPre cs
  let facts0 := collectFactsFromPre pre0.boolSet pre0.directBool pre0.directList pre0.linAffs pre0.mulAffs
  let rem0 := enables.filter fun e => !checkExprNoDfs pre0.boolSet facts0 e
  let facts0b := collectDirectSubstFacts pre0.boolSet 2
    (collectMixedFacts pre0.boolSet facts0 pre0.mulAffs)
  let rem0b := rem0.filter fun e => !checkExprNoDfs pre0.boolSet facts0b e
  let edges := allOrientedEdges pre0.mulAffs
  let edgeMap := buildPrefixEdgeMap edges
  let pre := refineBoolWithPrefixChains edgeMap edges 3 pre0
  let boolSet := pre.boolSet
  let facts1a := collectFactsFromPre boolSet pre.directBool pre.directList pre.linAffs pre.mulAffs
  let facts1b := collectDirectSubstFacts boolSet 2 facts1a
  let facts2 := collectPrefixChainFacts boolSet facts1b edgeMap edges
  let facts3 := collectMixedFacts boolSet facts2 pre.mulAffs
  let facts0c := closeForcedZeros boolSet 32
    (closeMultiImplToParents boolSet 32 (collectDirectSubstFacts boolSet 12 facts3))
  let rem0c := rem0b.filter fun e => !checkExprNoDfs boolSet facts0c e
  let focusVars := rem0c.flatMap fastVarsDedup
  let facts :=
    if rem0c.isEmpty then facts0c
    else closeMultiImplExcl boolSet focusVars 16
      (collectDirectSubstFacts boolSet 8 (closeMultiImplExcl boolSet focusVars 16 facts0c))
  let rem1 := checkVirtualComposite pre (rem0c.filter fun e => !checkExprNoDfs boolSet facts e)
  -- Fast bounded DFS check on at most 3 failing enables so diagnostics never stall.
  let csArr := cs.toArray
  let idx := buildBoolZeroIndex cs boolSet
  let mut bad : List (ArithExpr F) := []
  for e in rem1 do
    if bad.length ≥ 3 then break
    let okFast := checkExprDfs csArr boolSet facts idx.1 idx.2 e false 4096 ||
      checkExprDfs csArr boolSet facts idx.1 idx.2 e true 4096
    if !okFast then
      bad := e :: bad
  bad := bad.reverse
  let mut out := s!"[enables-diag] {c.name}: cs={cs.length} sends={c.sends.length} \
    mem={c.memory.length} uniqEn={enables.length} rem1={rem1.length} badSample={bad.length} \
    bools={boolSet.size} forced={facts.forced.size} exclPairs={facts.exclPairs.size} \
    impls={facts.implSet.size} multiImpls={facts.multiImpl.size} \
    cliques={facts.nextClique} db={facts.directList.length}\n"
  for e in bad do
    let vs := fastVarsDedup e
    let nonBool := vs.filter fun v => !boolSet.contains v
    let affDesc := match affineOf e with
      | none => "non-affine"
      | some (ts, k) =>
          let live := ts.filter fun (t : Var × F) => !facts.forced.contains t.1
          let sample := (live.take 16).map fun (v, cf) =>
            s!"({fmtField encode cf}*v{v}[b={boolSet.contains v},p={facts.parentsOf.getD v []},mi={facts.multiImpl.getD v []},clq={facts.cliqueOf.getD v []}])"
          s!"affine(c={fmtField encode k}, terms={ts.length}, live={live.length}, sample={sample})"
    let eStr := fmtExpr encode e
    let eShort := if eStr.length > 300 then toString (eStr.take 300) ++ "..." else eStr
    out := out ++ s!"  badEnable: vars={vs.length} nonBool={nonBool.take 12} {affDesc}\n"
    out := out ++ s!"    expr: {eShort}\n"
    let focus := if nonBool.isEmpty then vs.take 8 else nonBool.take 8
    let ancArr := collectAncestorVars facts focus 32
    let ancSample := ancArr.toList.map fun v =>
      s!"v{v}[p={facts.parentsOf.getD v []},mi={facts.multiImpl.getD v []},clq={facts.cliqueOf.getD v []}]"
    out := out ++ s!"    ancestors({ancArr.size}): {ancSample}\n"
    let focusSet := Std.HashSet.ofList ancArr.toList
    let mut shown := 0
    for con in cs do
      if shown < 24 then
        let cvs := fastVarsDedup con
        if cvs.any focusSet.contains then
          let csStr := fmtExpr encode con
          let csShort := if csStr.length > 260 then toString (csStr.take 260) ++ "..." else csStr
          out := out ++ s!"    con[{shown}](vars={cvs.length}): {csShort}\n"
          shown := shown + 1
  return out

end Aiur.Tiling.Bridge
