module

public import IxCK.Kernel.ExprOps

@[expose] public section

/-!
# Order-preserving `fvar` rebasing for closed and open `Expr` terms

Provides pure, first-order, fuel-free free-variable collection and order-preserving
index compaction (`rebaseFvars` / `unrebaseFvars`) plus fast-path entrypoints
(`rebaseOne`, `rebasePair`, `unrebaseResult`) so that:

* Closed subterms (`!hasFvar e`) run at canonical depth `0` with zero AST allocation.
* Already-compact open subterms (`idxs = [0, 1, ..., k - 1]`) avoid AST rewriting
  while compacting ambient depth `d` to `k`.
* Sparse open subterms (e.g., referencing outer `fvar` levels `{3, 7}` at depth `8`)
  are compacted order-preservingly to `{0, 1}` at depth `2`, yielding canonical
  α-normalized memo keys independent of surrounding unused binders.

Roundtrip, scope-preservation, and kernel α-renaming invariance theorems live in
`IxCK/Kernel/Verify/Rebase.lean`.
-/

namespace Ix.Kernel

/-- Fast closed-term check (`false` iff `e` contains no `fvar` nodes).
Definitionally `Expr.hasFvar` (O(1) via computed field in native Lean,
pure structural recursion in first-order compilation). -/
@[inline] def hasFvar (e : Expr md) : Bool :=
  e.hasFvar

/-- Insert `x` into a strictly ascending `List Nat`, preserving strict order
and uniqueness. -/
def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSortedNat x ys

/-- Accumulate all `fvar` indices reachable in `e` (including hereditarily inside
`fvar` type annotations) into the strictly ascending list `acc`. -/
def collectFvarIdxsAcc : Expr md → List Nat → List Nat
  | .bvar _, acc | .sort _, acc | .const _ _, acc | .lit _, acc => acc
  | .fvar idx ty, acc =>
    collectFvarIdxsAcc ty (insertSortedNat idx acc)
  | .app f a, acc =>
    collectFvarIdxsAcc a (collectFvarIdxsAcc f acc)
  | .lam ty body _, acc | .forallE ty body _, acc =>
    collectFvarIdxsAcc body (collectFvarIdxsAcc ty acc)
  | .letE ty val body _, acc =>
    collectFvarIdxsAcc body (collectFvarIdxsAcc val (collectFvarIdxsAcc ty acc))
  | .proj _ _ e, acc =>
    collectFvarIdxsAcc e acc

/-- Collect all unique `fvar` indices reachable in `e` (including inside `fvar`
type annotations), in strictly ascending order. -/
def collectFvarIdxs (e : Expr md) : List Nat :=
  collectFvarIdxsAcc e []

/-- Collect all unique `fvar` indices reachable in `a` or `b` (including inside
`fvar` type annotations), in strictly ascending order. -/
def collectFvarIdxs2 (a b : Expr md) : List Nat :=
  collectFvarIdxsAcc b (collectFvarIdxsAcc a [])

/-- Return `true` iff every index in `xs` is strictly less than `d`. -/
def allLt (d : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if x < d then allLt d xs else false

/-- Return `true` iff `idxs` equals `[start, start + 1, ..., start + idxs.length - 1]`. -/
def isRangeFrom (start : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => if x == start then isRangeFrom (start + 1) xs else false

/-- Return `true` iff `idxs` is the identity compaction `[0, 1, ..., idxs.length - 1]`
(including `[]`). -/
@[inline] def isIdentityIdxs (idxs : List Nat) : Bool :=
  isRangeFrom 0 idxs

/-- Find the 0-based position of `target` in `idxs`, starting from `pos`.
Returns `target` unchanged if `target` is absent. -/
def findIdxGo (target : Nat) : Nat → List Nat → Nat
  | _, [] => target
  | pos, y :: ys =>
    if target == y then pos
    else findIdxGo target (pos + 1) ys

/-- Map an original `fvar` index `idx` to its compacted index in `idxs`
(or `idx` unchanged if absent). -/
@[inline] def rebaseIdx (idxs : List Nat) (idx : Nat) : Nat :=
  findIdxGo idx 0 idxs

/-- First-order lookup of the `n`-th element of `idxs`, returning `orig` if out of range. -/
def unrebaseIdxGo (orig : Nat) : Nat → List Nat → Nat
  | _, [] => orig
  | 0, y :: _ => y
  | n + 1, _ :: ys => unrebaseIdxGo orig n ys

/-- Map a compacted `fvar` index `idx` back to its original level `idxs[idx]`
(or `idx` unchanged if `idx ≥ idxs.length`). -/
@[inline] def unrebaseIdx (idxs : List Nat) (idx : Nat) : Nat :=
  unrebaseIdxGo idx idx idxs

/-- Order-preserving compaction of `fvar` indices in `e` along `idxs`
(descending into `fvar` type annotations). Pure, first-order, fuel-free. -/
def rebaseFvars (idxs : List Nat) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar idx ty => .fvar (rebaseIdx idxs idx) (rebaseFvars idxs ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (rebaseFvars idxs f) (rebaseFvars idxs a)
  | .lam ty body bi => .lam (rebaseFvars idxs ty) (rebaseFvars idxs body) bi
  | .forallE ty body bi => .forallE (rebaseFvars idxs ty) (rebaseFvars idxs body) bi
  | .letE ty val body lmeta =>
    .letE (rebaseFvars idxs ty) (rebaseFvars idxs val) (rebaseFvars idxs body) lmeta
  | .lit l => .lit l
  | .proj s i e => .proj s i (rebaseFvars idxs e)

/-- Inverse of `rebaseFvars idxs`: expands compacted `fvar` indices `{0, ..., k - 1}`
back to their original levels `idxs[0], ..., idxs[k - 1]` (descending into `fvar`
type annotations). Pure, first-order, fuel-free. -/
def unrebaseFvars (idxs : List Nat) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar idx ty => .fvar (unrebaseIdx idxs idx) (unrebaseFvars idxs ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (unrebaseFvars idxs f) (unrebaseFvars idxs a)
  | .lam ty body bi => .lam (unrebaseFvars idxs ty) (unrebaseFvars idxs body) bi
  | .forallE ty body bi => .forallE (unrebaseFvars idxs ty) (unrebaseFvars idxs body) bi
  | .letE ty val body lmeta =>
    .letE (unrebaseFvars idxs ty) (unrebaseFvars idxs val) (unrebaseFvars idxs body) lmeta
  | .lit l => .lit l
  | .proj s i e => .proj s i (unrebaseFvars idxs e)

/-- Unrebase a result expression, skipping the traversal whenever `idxs` is empty
or already the identity range `[0, 1, ..., idxs.length - 1]`. -/
@[inline] def unrebaseResult (idxs : List Nat) (e : Expr md) : Expr md :=
  if isIdentityIdxs idxs then e else unrebaseFvars idxs e

/-- Single-expression rebasing entrypoint returning `(e', idxs, d')`:
* Closed fast path (`!hasFvar e`): returns `(e, [], 0)` with zero AST allocation.
* Already-compact open terms (`isIdentityIdxs idxs`, all `< d`): returns `(e, idxs, idxs.length)`
  with zero AST rewrite allocation.
* Sparse open terms (all `< d`): compacts via `rebaseFvars idxs e` to `(e', idxs, idxs.length)`.
* Out-of-scope fallback (`!allLt d idxs`): returns `(e, [], d)` unchanged so out-of-scope
  `fvar`s are never masked. -/
def rebaseOne (e : Expr md) (d : Nat) : Expr md × List Nat × Nat :=
  if !hasFvar e then
    (e, [], 0)
  else
    let idxs := collectFvarIdxs e
    if !allLt d idxs then
      (e, [], d)
    else if isIdentityIdxs idxs then
      (e, idxs, idxs.length)
    else
      (rebaseFvars idxs e, idxs, idxs.length)

/-- Pair rebasing entrypoint (e.g. for `defeq`) returning `(a', b', idxs, d')`:
* Closed fast path (`!hasFvar a && !hasFvar b`): returns `(a, b, [], 0)` with zero allocation.
* Already-compact open pairs (`isIdentityIdxs idxs`, all `< d`): returns `(a, b, idxs, idxs.length)`.
* Sparse open pairs (all `< d`): compacts both expressions via the shared strictly ascending
  table `idxs := collectFvarIdxs2 a b` to `(a', b', idxs, idxs.length)`.
* Out-of-scope fallback (`!allLt d idxs`): returns `(a, b, [], d)` unchanged. -/
def rebasePair (a b : Expr md) (d : Nat) : Expr md × Expr md × List Nat × Nat :=
  if !hasFvar a && !hasFvar b then
    (a, b, [], 0)
  else
    let idxs := collectFvarIdxs2 a b
    if !allLt d idxs then
      (a, b, [], d)
    else if isIdentityIdxs idxs then
      (a, b, idxs, idxs.length)
    else
      (rebaseFvars idxs a, rebaseFvars idxs b, idxs, idxs.length)

end Ix.Kernel
