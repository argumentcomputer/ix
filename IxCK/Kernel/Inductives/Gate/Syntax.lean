module

public import IxCK.Kernel.ExprOps

@[expose] public section

/-!
# Gate G: shared syntax

The executed checks of gate G (`IxCK/Kernel/Inductives/Gate/`) restrict the inductive
installer to exactly the blocks Lean v4.34.1's `add_inductive` accepts. Each mirrors one
piece of `src/kernel/inductive.cpp` at the `v4.34.1` tag, cited as `IC:n` (line `n` of that
file); `LV:n` is `level.cpp`, `TC:n` is `type_checker.cpp`, `EQ:n` is `expr_eq_fn.cpp`,
`RF:n` is `replace_fn.cpp` and `FE:n` is `for_each_fn.cpp`.

This module holds the syntactic primitives the checks share. Every function is structural
recursion over a term or a list, with no higher-order argument, so that its first-order twin
is the same recursion.

Terms are IxCK's kernel terms as the Ixon reader produces them: closed, de Bruijn indexed,
`let` kept, sharing expanded, no metadata nodes, level parameters positional
(`Level.param i`).
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- A gate verdict. `reject` means Lean v4.34.1 rejects the block; `decline` means the gate
cannot decide, and the installer must refuse the block without claiming that Lean rejects
it. -/
inductive Verdict where
  | ok
  | reject (why : String)
  | decline (why : String)
  deriving DecidableEq, Repr, Inhabited

namespace Verdict

def isOk : Verdict → Bool
  | .ok => true
  | _ => false

/-- The first verdict that is not `ok`. -/
def andThen : Verdict → Verdict → Verdict
  | .ok, v => v
  | v, _ => v

end Verdict

/-- `n` is one of `names`. -/
def memKey (names : List (Key md)) (n : Key md) : Bool :=
  match names with
  | [] => false
  | m :: ms => m == n || memKey ms n

/-- The position of `n` in `names`. -/
def keyIndex? (names : List (Key md)) (n : Key md) : Option Nat :=
  match names with
  | [] => none
  | m :: ms => if m == n then some 0 else (keyIndex? ms n).map (· + 1)

/-- Does a constant of `names` occur in `e`? Lean's `find` with an `is_constant` test
(IC:314-321, IC:420-422, IC:1039-1047): a `proj` node's structure name is not an occurrence,
and a free variable is a leaf. -/
def occConst (names : List (Key md)) : Expr md → Bool
  | .const n _ => memKey names n
  | .app f a => occConst names f || occConst names a
  | .lam t b _ | .forallE t b _ => occConst names t || occConst names b
  | .letE t v b _ => occConst names t || occConst names v || occConst names b
  | .proj _ _ e => occConst names e
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => false

/-- Does a constant of `names` occur in `e`, free-variable annotations included? A `proj`
node's structure name is not an occurrence. Upstream con-leche's `Expr.occDeep`. -/
def occDeep (names : List (Key md)) : Expr md → Bool
  | .const n _ => memKey names n
  | .fvar _ ty => occDeep names ty
  | .app f a => occDeep names f || occDeep names a
  | .lam t b _ | .forallE t b _ => occDeep names t || occDeep names b
  | .letE t v b _ => occDeep names t || occDeep names v || occDeep names b
  | .proj _ _ e => occDeep names e
  | .bvar _ | .sort _ | .lit _ => false

/-- Does `e`, read at `d` binders below the point of interest, have a loose bound variable
that refers to one of the `cut` binders nearest that point? -/
def looseBelow (cut : Nat) (d : Nat) : Expr md → Bool
  | .bvar i => decide (d ≤ i) && decide (i < d + cut)
  | .app f a => looseBelow cut d f || looseBelow cut d a
  | .lam t b _ | .forallE t b _ => looseBelow cut d t || looseBelow cut (d + 1) b
  | .letE t v b _ => looseBelow cut d t || looseBelow cut d v || looseBelow cut (d + 1) b
  | .proj _ _ e => looseBelow cut d e
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => false

/-- The number of leading syntactic `∀` binders (`is_pi` loops, IC:313, IC:506-511). -/
def piCount : Expr md → Nat
  | .forallE _ b _ => piCount b + 1
  | _ => 0

/-- The body after `n` syntactic `∀` binders, if there are that many. -/
def stripPiN : Nat → Expr md → Option (Expr md)
  | 0, e => some e
  | n + 1, .forallE _ b _ => stripPiN n b
  | _ + 1, _ => none

/-- The binder domains of a syntactic `∀` telescope, outermost first, and its body. -/
def piDomains : Expr md → List (Expr md) × Expr md
  | .forallE t b _ =>
    let (ds, r) := piDomains b
    (t :: ds, r)
  | e => ([], e)

/-- The arguments of an application spine, outermost first (`get_app_args`). -/
def appArgs : Expr md → List (Expr md)
  | .app f a => appArgs f ++ [a]
  | _ => []

/-- The head of an application spine (`get_app_fn`). -/
def appHead : Expr md → Expr md
  | .app f _ => appHead f
  | e => e

/-- Lean's structural equality `is_equal` (EQ:66-109, `CompareBinderInfo = false`): binder
names and binder info are not compared, a `let`'s non-dependency flag is, and levels are
compared structurally. IxCK's binder metadata (`pw`, display) is not Lean data, so it is not
compared either. A free variable is compared by its index and annotation. -/
def leanEq : Expr md → Expr md → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i t, .fvar j u => i == j && leanEq t u
  | .sort u, .sort v => decide (u = v)
  | .const n us, .const m vs => n == m && decide (us = vs)
  | .app f a, .app g b => leanEq f g && leanEq a b
  | .lam t b _, .lam t' b' _ => leanEq t t' && leanEq b b'
  | .forallE t b _, .forallE t' b' _ => leanEq t t' && leanEq b b'
  | .letE t v b l, .letE t' v' b' l' =>
    leanEq t t' && leanEq v v' && leanEq b b' && l.nonDep == l'.nonDep
  | .lit a, .lit b => decide (a = b)
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && leanEq e e'
  | _, _ => false

/-- `leanEq` pointwise on two lists (`false` on a length mismatch). -/
def leanEqList : List (Expr md) → List (Expr md) → Bool
  | [], [] => true
  | a :: as, b :: bs => leanEq a b && leanEqList as bs
  | _, _ => false

/-- Option-valued conjunction: `none` as soon as either side is undecided. -/
def optAnd : Option Bool → Option Bool → Option Bool
  | some true, b => b
  | some false, _ => some false
  | none, some false => some false
  | none, _ => none

/-- `leanEq` with level lists compared by `Level.isEquivList` (semantic equality of
levels, complete within its fuel). `none` when a level comparison is undecided.

This is the comparison the gate uses wherever Lean compares terms built from stored
levels, because the Lean-to-Ixon compiler stores every level through `canonUniv`: two
stored levels that are equivalent may be spelt differently from Lean's, but a level that
Lean spells one way is stored as one fixed spelling of its class. -/
def eqUpToLevels : Expr md → Expr md → Option Bool
  | .bvar i, .bvar j => some (i == j)
  | .fvar i t, .fvar j u => optAnd (some (i == j)) (eqUpToLevels t u)
  | .sort u, .sort v => Level.isEquiv u v
  | .const n us, .const m vs => optAnd (some (n == m)) (Level.isEquivList us vs)
  | .app f a, .app g b => optAnd (eqUpToLevels f g) (eqUpToLevels a b)
  | .lam t b _, .lam t' b' _ => optAnd (eqUpToLevels t t') (eqUpToLevels b b')
  | .forallE t b _, .forallE t' b' _ => optAnd (eqUpToLevels t t') (eqUpToLevels b b')
  | .letE t v b l, .letE t' v' b' l' =>
    optAnd (some (l.nonDep == l'.nonDep))
      (optAnd (eqUpToLevels t t') (optAnd (eqUpToLevels v v') (eqUpToLevels b b')))
  | .lit a, .lit b => some (decide (a = b))
  | .proj s i e, .proj s' i' e' => optAnd (some (s == s' && i == i')) (eqUpToLevels e e')
  | _, _ => some false

/-- `eqUpToLevels` pointwise on two lists (`false` on a length mismatch). -/
def eqListUpToLevels : List (Expr md) → List (Expr md) → Option Bool
  | [], [] => some true
  | a :: as, b :: bs => optAnd (eqUpToLevels a b) (eqListUpToLevels as bs)
  | _, _ => some false

/-- Lean's `instantiate_rev e n vs` at `d` binders below the substitution point
(`instantiate.cpp`): the loose bound variable `d + i` with `i < n` becomes `vs[n - 1 - i]`,
lifted past the `d` binders; loose variables above `d + n` drop by `n`. No β-reduction. The
values may be open. -/
def instRev (vs : List (Expr md)) (n : Nat) (d : Nat) : Expr md → Expr md
  | .bvar j =>
    if j < d then .bvar j
    else if j - d < n then Expr.liftLooseBVars d 0 (vs.getD (n - 1 - (j - d)) (.bvar 0))
    else .bvar (j - n)
  | .app f a => .app (instRev vs n d f) (instRev vs n d a)
  | .lam t b m => .lam (instRev vs n d t) (instRev vs n (d + 1) b) m
  | .forallE t b m => .forallE (instRev vs n d t) (instRev vs n (d + 1) b) m
  | .letE t v b l => .letE (instRev vs n d t) (instRev vs n d v) (instRev vs n (d + 1) b) l
  | .proj s i e => .proj s i (instRev vs n d e)
  | e@(.fvar _ _) | e@(.sort _) | e@(.const _ _) | e@(.lit _) => e

/-- The level parameters `0, …, n-1` as levels: Lean's `lparams_to_levels` in IxCK's
positional convention. -/
def paramLevels (n : Nat) : List Level :=
  (List.range n).map Level.param

/-- `t` applied to `args`, in order. -/
def mkAppList (t : Expr md) : List (Expr md) → Expr md
  | [] => t
  | a :: as => mkAppList (.app t a) as

/-- The block's parameters as seen `d` binders below them: parameter `p` of `nP` is
`bvar (d + nP - 1 - p)`. -/
def paramBVarsFrom (nP d p : Nat) : Nat → List (Expr md)
  | 0 => []
  | n + 1 => .bvar (d + nP - 1 - p) :: paramBVarsFrom nP d (p + 1) n

def paramBVars (nP d : Nat) : List (Expr md) := paramBVarsFrom nP d 0 nP

/-! ## Lean's level instantiation

`instantiate_lparams` rebuilds every level node it changes with `mk_max`/`mk_imax`
(LV:301-336), which simplify. Lean compares the keys of nested occurrences found in copied
constructors (IC:1087) after that simplification, so the gate builds them the same way. -/

/-- `succ^k zero`. -/
def isExplicit : Level → Bool
  | .zero => true
  | .succ u => isExplicit u
  | _ => false

/-- The number of `succ`s on top of a level: Lean's `get_depth` on an explicit level and
the offset of `to_offset`. -/
def succDepth : Level → Nat
  | .succ u => succDepth u + 1
  | _ => 0

/-- Lean's `to_offset`: the level below its `succ`s. -/
def offsetBase : Level → Level
  | .succ u => offsetBase u
  | l => l

/-- `m` is `max a b` with `l` one of `a`, `b`. -/
def maxHas (m l : Level) : Bool :=
  match m with
  | .max a b => a == l || b == l
  | _ => false

/-- Lean's `mk_max` (LV:81-106). -/
def leanMkMax (l1 l2 : Level) : Level :=
  if isExplicit l1 && isExplicit l2 then
    if succDepth l1 ≥ succDepth l2 then l1 else l2
  else if l1 == l2 then l1
  else if l1 == .zero then l2
  else if l2 == .zero then l1
  else if maxHas l2 l1 then l2
  else if maxHas l1 l2 then l1
  else if offsetBase l1 == offsetBase l2 then
    if succDepth l1 > succDepth l2 then l1 else l2
  else .max l1 l2

/-- Lean's `mk_imax` (LV:112-123); `is_not_zero` is `Level.isNeverZero`. -/
def leanMkImax (l1 l2 : Level) : Level :=
  if Level.isNeverZero l2 then leanMkMax l1 l2
  else if l2 == .zero then l2
  else if l1 == .zero || l1 == .succ .zero then l2
  else if l1 == l2 then l1
  else .imax l1 l2

/-- Does `l` mention a parameter below `n` (one that the instantiation replaces)? -/
def touches (n : Nat) : Level → Bool
  | .zero => false
  | .param i => decide (i < n)
  | .succ u => touches n u
  | .max a b | .imax a b => touches n a || touches n b

/-- Lean's `instantiate(l, ps, ls)` (LV:317-336) with `ps` the parameters `0, …, n-1`: an
untouched node is kept; a parameter is replaced; a touched `max`/`imax` is rebuilt with
`leanMkMax`/`leanMkImax`, a touched `succ` with `succ`. -/
def leanInstLevel (us : List Level) : Level → Level
  | .zero => .zero
  | .param i => if i < us.length then us.getD i (.param i) else .param i
  | l@(.succ u) => if touches us.length l then .succ (leanInstLevel us u) else l
  | l@(.max a b) =>
    if touches us.length l then leanMkMax (leanInstLevel us a) (leanInstLevel us b) else l
  | l@(.imax a b) =>
    if touches us.length l then leanMkImax (leanInstLevel us a) (leanInstLevel us b) else l

def leanInstLevels (us : List Level) : List Level → List Level
  | [] => []
  | l :: ls => leanInstLevel us l :: leanInstLevels us ls

/-- Lean's `instantiate_lparams` (`instantiate.cpp`) on a term: every sort and constant
level through `leanInstLevel`. Binder metadata follows IxCK's own substitution; it is not
Lean data and no check compares it. -/
def leanInstExpr (us : List Level) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i t => .fvar i (leanInstExpr us t)
  | .sort u => .sort (leanInstLevel us u)
  | .const n vs => .const n (leanInstLevels us vs)
  | .app f a => .app (leanInstExpr us f) (leanInstExpr us a)
  | .lam t b m =>
    .lam (leanInstExpr us t) (leanInstExpr us b)
      { m with pw := Level.substPW (List.range us.length) us m.pw }
  | .forallE t b m =>
    .forallE (leanInstExpr us t) (leanInstExpr us b)
      { m with pw := Level.substPW (List.range us.length) us m.pw }
  | .letE t v b l => .letE (leanInstExpr us t) (leanInstExpr us v) (leanInstExpr us b) l
  | .lit l => .lit l
  | .proj s i e => .proj s i (leanInstExpr us e)

end Ix.Kernel.Inductives.Gate
