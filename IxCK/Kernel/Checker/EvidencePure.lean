module

public import IxCK.Kernel.Env.KeyTrie
public import IxCK.Kernel.Checker.EqFast
public import IxCK.Kernel.Roles

@[expose] public section

/-!
# Pure `KeyTrie`-backed evidence locality check

Replaces `Std.HashSet` and recursive `Expr.hashW` (`UInt64`) hashing in
`Ix.Kernel.evidenceLocal` (`IxCK/Kernel/Roles.lean`) with a pure `KeyTrie`
closure walk and a zero-allocation `Expr` tree check (`evidenceLocalTrie`).

Soundness (`evidenceLocalTrie_sound : evidenceLocalTrie look c annVal proofs = true →
evidenceLocal look c annVal proofs = true`) is proved in
`IxCK/Kernel/Verify/EvidencePure.lean` using standard axioms only.
-/

namespace Ix.Kernel

/-- Number of AST nodes in an expression (always `≥ 1`). -/
def exprNodes : Expr md → Nat
  | .bvar _ => 1
  | .sort _ => 1
  | .const _ _ => 1
  | .lit _ => 1
  | .fvar _ t => 1 + exprNodes t
  | .proj _ _ x => 1 + exprNodes x
  | .app f a => 1 + exprNodes f + exprNodes a
  | .lam t b _ => 1 + exprNodes t + exprNodes b
  | .forallE t b _ => 1 + exprNodes t + exprNodes b
  | .letE t v b _ => 1 + exprNodes t + exprNodes v + exprNodes b

/-- Upper bound on the number of constant keys `constKeysGo` can record from `e`. -/
def exprKeyCap : Expr md → Nat
  | .bvar _ => 0
  | .sort _ => 0
  | .const _ _ => 1
  | .proj _ _ x => 1 + exprKeyCap x
  | .fvar _ t => exprKeyCap t
  | .app f a => exprKeyCap f + exprKeyCap a
  | .lam t b _ => exprKeyCap t + exprKeyCap b
  | .forallE t b _ => exprKeyCap t + exprKeyCap b
  | .letE t v b _ => exprKeyCap t + exprKeyCap v + exprKeyCap b
  | .lit l =>
    match l with
    | .natVal _ => 3
    | .strVal _ => 10

/-- Total AST node count of a list of expressions. -/
def exprListNodes : List (Expr md) → Nat
  | [] => 0
  | e :: es => exprNodes e + exprListNodes es

/-- Total key capacity upper bound of a list of expressions. -/
def exprListKeyCap : List (Expr md) → Nat
  | [] => 0
  | e :: es => exprKeyCap e + exprListKeyCap es

/-- Insert each key in `ks` not already in `seen` into both `seen` and `acc`. -/
def addKeysToTrie : List (Key md) → KeyTrie md Unit → List (Key md) →
    KeyTrie md Unit × List (Key md)
  | [], seen, acc => (seen, acc)
  | k :: ks, seen, acc =>
    if seen.contains k then addKeysToTrie ks seen acc
    else addKeysToTrie ks (seen.insert k ()) (k :: acc)

/-- Single-pass structural collection of all constant keys referenced by `e`,
deduplicated against `seen`, while simultaneously tallying `(nodes, keyCap)`. -/
def collectExprKeys : Expr md → KeyTrie md Unit → List (Key md) → Nat → Nat →
    KeyTrie md Unit × List (Key md) × Nat × Nat
  | .const k _, seen, acc, nodes, cap =>
    if seen.contains k then (seen, acc, nodes + 1, cap + 1)
    else (seen.insert k (), k :: acc, nodes + 1, cap + 1)
  | .proj s _ x, seen, acc, nodes, cap =>
    let (seen, acc) :=
      if seen.contains s then (seen, acc) else (seen.insert s (), s :: acc)
    collectExprKeys x seen acc (nodes + 1) (cap + 1)
  | .fvar _ t, seen, acc, nodes, cap =>
    collectExprKeys t seen acc (nodes + 1) cap
  | .app f a, seen, acc, nodes, cap =>
    let (seen, acc, nodes, cap) := collectExprKeys f seen acc (nodes + 1) cap
    collectExprKeys a seen acc nodes cap
  | .lam t b _, seen, acc, nodes, cap =>
    let (seen, acc, nodes, cap) := collectExprKeys t seen acc (nodes + 1) cap
    collectExprKeys b seen acc nodes cap
  | .forallE t b _, seen, acc, nodes, cap =>
    let (seen, acc, nodes, cap) := collectExprKeys t seen acc (nodes + 1) cap
    collectExprKeys b seen acc nodes cap
  | .letE t v b _, seen, acc, nodes, cap =>
    let (seen, acc, nodes, cap) := collectExprKeys t seen acc (nodes + 1) cap
    let (seen, acc, nodes, cap) := collectExprKeys v seen acc nodes cap
    collectExprKeys b seen acc nodes cap
  | .lit l, seen, acc, nodes, cap =>
    match l with
    | .natVal _ =>
      let (seen, acc) := addKeysToTrie litNatKeys seen acc
      (seen, acc, nodes + 1, cap + 3)
    | .strVal _ =>
      let (seen, acc) := addKeysToTrie litStrKeys seen acc
      (seen, acc, nodes + 1, cap + 10)
  | .bvar _, seen, acc, nodes, cap => (seen, acc, nodes + 1, cap)
  | .sort _, seen, acc, nodes, cap => (seen, acc, nodes + 1, cap)

/-- Single-pass structural collection over a list of expressions. -/
def collectExprKeysList : List (Expr md) → KeyTrie md Unit → List (Key md) → Nat → Nat →
    KeyTrie md Unit × List (Key md) × Nat × Nat
  | [], seen, acc, nodes, cap => (seen, acc, nodes, cap)
  | e :: es, seen, acc, nodes, cap =>
    let (seen, acc, nodes, cap) := collectExprKeys e seen acc nodes cap
    collectExprKeysList es seen acc nodes cap

/-- First-order check that every key in `ks` belongs to `cl`. -/
def allKeysIn (cl : KeyTrie md Unit) : List (Key md) → Bool
  | [] => true
  | k :: rest => cl.contains k && allKeysIn cl rest

/-- Zero-allocation structural check that every constant key referenced by `e`
belongs to `cl`. -/
def exprKeysIn (cl : KeyTrie md Unit) : Expr md → Bool
  | .const k _ => cl.contains k
  | .proj s _ x => cl.contains s && exprKeysIn cl x
  | .fvar _ t => exprKeysIn cl t
  | .app f a => exprKeysIn cl f && exprKeysIn cl a
  | .lam t b _ => exprKeysIn cl t && exprKeysIn cl b
  | .forallE t b _ => exprKeysIn cl t && exprKeysIn cl b
  | .letE t v b _ => exprKeysIn cl t && exprKeysIn cl v && exprKeysIn cl b
  | .lit l =>
    match l with
    | .natVal _ => allKeysIn cl litNatKeys
    | .strVal _ => allKeysIn cl litStrKeys
  | .bvar _ => true
  | .sort _ => true

/-- First-order check that every substituted proof in `proofs` resolves within `cl`. -/
def allProofsIn (cl : KeyTrie md Unit) (c : Key md) (annVal : Expr md) : List (Expr md) → Bool
  | [] => true
  | p :: rest =>
    exprKeysIn cl (exprSubstConstAllFO c annVal p) && allProofsIn cl c annVal rest

/-- Pure `KeyTrie`-backed closure walk from `todo` through `look`, tracking
remaining budget `goBudget` so that `some cl` certifies `Roles.refClosureGo`
completes within `walkFuel` and covers `cl`. -/
def refClosureTrie (look : Key md → Option (ConstantInfo md)) :
    Nat → List (Key md) → KeyTrie md Unit → Nat → Option (KeyTrie md Unit)
  | 0, _, _, _ => none
  | fuel + 1, todo, cl, goBudget =>
    match todo with
    | [] => some cl
    | k :: todo =>
      if cl.contains k then
        refClosureTrie look fuel todo cl goBudget
      else
        let cl' := cl.insert k ()
        match look k with
        | none => refClosureTrie look fuel todo cl' goBudget
        | some ci =>
          let refExprs := constantInfoRefExprsFO ci
          let refKeys := constantInfoRefKeysFO ci
          let (_, exprKeys, nodes, cap) :=
            collectExprKeysList refExprs cl' [] 0 0
          let stepCost := refKeys.length + cap
          if nodes ≤ walkFuel && stepCost ≤ goBudget then
            refClosureTrie look fuel (refKeys ++ exprKeys ++ todo) cl' (goBudget - stepCost)
          else none

/-- Pure HashSet-free, `UInt64`-hash-free evidence locality check.
Implies `Ix.Kernel.evidenceLocal look c annVal proofs = true`. -/
def evidenceLocalTrie (look : Key md → Option (ConstantInfo md)) (c : Key md) (annVal : Expr md)
    (proofs : List (Expr md)) : Bool :=
  let (_, annKeys, annNodes, annCap) := collectExprKeys annVal .empty [] 0 0
  let deps := evidenceDepKeysFO c
  let initCost := annCap + deps.length
  if annNodes ≤ walkFuel && initCost ≤ walkFuel then
    match refClosureTrie look walkFuel (annKeys ++ deps) .empty (walkFuel - initCost) with
    | none => false
    | some cl => allProofsIn cl c annVal proofs
  else false

end Ix.Kernel
