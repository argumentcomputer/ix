module

public import IxCK.Kernel.CoreDefs

@[expose] public section

/-!
# Recursor names and nested rules, syntactically

Two syntactic facts the uniform block install reads off a recursor.

**The names a recursor may not take.**  `natLitSupported` and
`strLitSupported` decide whether a literal may be read, and they decide it
by looking ten fixed keys up in the store.  Three of them (`Nat`, `Nat.zero`,
`Nat.succ`) are reserved basis keys, so no input declaration can fill or
change them; the other seven (`String`, `String.ofList`, `List`, `List.nil`,
`List.cons`, `Char`, `Char.ofNat`) are ordinary input declarations, and an
input is free to install them (that is how it earns string literals).

What must not happen is a recursor taking one of these keys: a recursor
stored as `List.cons` with `List.cons`'s type would flip `strLitSupported`
from `false` to `true`, and a string literal would read as one thing below
the block's recursors and as another above them.  The block install
therefore refuses such a recursor key outright (`reservedRecName`), which
makes both guards congruent across the recursors' cons, the equation the
model's reading law needs.

**A nested rule's instantiation** (`Expr.nestedRuleSyn`): the major's level
and parameter instantiations, read off a recursor type whose major is
outside its block.
-/

namespace Ix.Kernel

variable {md : Mode}

/-- The ten keys the two literal guards look up: the `Nat` guard's three and
the `String` guard's seven. -/
def litGuardNames : List (Key md) :=
  [natName, natZeroName, natSuccName,
   stringName, stringOfListName, listName, listNilName, listConsName,
   charName, charOfNatName]

/-- **A key no block recursor may take**: one the pinned basis blocks
reserve, one a literal guard looks up, or one of the certified `Nat`
operations (whose presence in the store is their certificate, so a recursor
stored under such a key would claim a capability nothing certified).  Type
formers and constructors are not held to this (an input must be able to
declare `List`, `List.cons` and `Nat.add`), which is why the block install
spends this predicate on the recursors alone and keeps `reservedBasisNames`
for every declaration. -/
def reservedRecName (n : Key md) : Bool :=
  reservedBasisNames.contains n || litGuardNames.contains n ||
    natOpNames.contains n || natDivModNames.contains n

namespace Expr

/-- **The syntactic reading of a nested rule's instantiation**: the
major's level and parameter instantiations, read off the recursor type's
major-premise domain
(`∀ …prefix… …indices…, ∀ (t : D.{lvls} p₁ … p_cnP i₁ … i_k), …`,
`k = mI - rP`).  The parameter instantiations are returned lowered into the
rule-prefix context (`rP` binders; `lowerBVars`): the lift-back roundtrip
certifies that no index variable occurs in them, and the domain's trailing
arguments must be exactly the index variables in order.  `none` when the
prefix exceeds the major's position, the major domain is not a
constant-headed application of exactly `cnP + k` arguments of this split
shape, or an instantiation fails the syntactic well-formedness guards
(closed, bounded by the prefix telescope, constants resolving by
`resolves`, levels declared in `lps`). -/
def nestedRuleSyn (resolves : Expr md → Bool) (lps : List LevelParam) (tyA : Expr md)
    (mI rP cnP : Nat) : Option (List Level × List (Expr md)) :=
  if rP ≤ mI then
    match tyA.stripPis mI with
    | some (_, .forallE dom _ _) =>
      match dom.getAppFn with
      | .const _D lvls =>
        let args := dom.getAppArgs
        let k := mI - rP
        let pins := (args.take cnP).map (lowerBVars k 0)
        if args.length = cnP + k ∧
            args.take cnP == pins.map (liftLooseBVars k 0) ∧
            args.drop cnP ==
              (List.range k).map (fun i => Expr.bvar (k - 1 - i)) ∧
            pins.all (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
              resolves p && p.allLevelParamsDefined lps) ∧
            lvls.all (Level.allParamsDefined lps) then
          some (lvls, pins)
        else none
      | _ => none
    | _ => none
  else none

end Expr

end Ix.Kernel
