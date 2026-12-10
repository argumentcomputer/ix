module

public import IxCK.Kernel.Level
public import IxCK.Kernel.Env.Indexed

@[expose] public section

/-!
# Fuel-erasure-ready pure level comparison (`3.3`)

Provides a direct, first-order, `HashMap`-free, `DecidableEq`-free level
comparison engine:
* `Level.peelSucc`: structural `.succ` peeling outside the fueled SCC
  (strips arbitrarily many `.succ` layers with **0 fuel decrement**).
* `Level.evalOne`: O(|l|), zero-fuel evaluation at `φ := fun _ => 1` for exact
  non-zero detection in `ProjEntry.fireOkPure`.
* `Level.geranLeqFO`: zero-closure structural twin of `Level.Geran.leq`.
* `Level.leqCorePure` (and its mutual single-scrutinee helpers): scrutinizes
  `fuel : Nat` only at entry (`| 0 => none | fuel + 1 => ...`) and passes
  `fuel` verbatim only to members of the same SCC (100% compliant with
  Certified Fuel Erasure and zero `_sparseCasesOn` / continuation closures).
* `Level.leqPure`, `Level.isEquivPure`, `Level.isEquivListPure`: `.pass` wrappers
  threading `fuel : Nat` verbatim.
* `ProjEntry.fireOkPure`, `andRescueSlotOkPure`, `andRescueSlotsPure`: zero-fuel
  tower and `And`-rescue guards over `Level.evalOne` and `Level.isAlwaysZero`.

Soundness is proved in `IxCK/Kernel/Verify/LevelFast.lean`.
-/

namespace Ix.Kernel

/-- Large default fuel (`2^62 - 1`) for unconditional exact Fuel Erasure
at external non-erased entrypoints (and certified fused `rowCap = 2^39` parity). -/
def fastLevelFuel : Nat := sorry

namespace Level

/-- Structurally strip all leading `.succ` constructors without consuming fuel. -/
def peelSucc : Level → Nat → Level × Nat := sorry

/-- Evaluate a level with every parameter assigned `1` (zero fuel, zero allocation).
Non-zero iff the level is not semantically identically zero. -/
def evalOne : Level → Nat := sorry

/-! ## First-order zero-closure `Geran.leq` -/

/-- First-order `Geran.Sub.isZero` (explicit 2 constructors). -/
@[inline] def geranSubIsZeroFO : Geran.Sub → Bool := sorry

/-- First-order `Geran.dominates` (nested single-scrutinee `match`, zero closures). -/
def geranDominatesFO (a b : Geran.Sub) : Bool := sorry

/-- First-order `t.any (Geran.dominates a)`. -/
def geranAnyDominatesFO (a : Geran.Sub) : List Geran.Sub → Bool := sorry

/-- First-order `Geran.le` (zero `List.all`/`List.any` closures). -/
def geranLeFO (t : List Geran.Sub) : List Geran.Sub → Bool := sorry

/-- Prepend `.const path k` for each `path ∈ paths`. -/
def geranAddConstPaths (k : Nat) : List (List LevelParam) → List Geran.Sub → List Geran.Sub := sorry

/-- Prepend the `.param x` sublevels for each `path ∈ paths`. -/
def geranAddParamPaths (x : LevelParam) (k : Nat) :
    List (List LevelParam) → List Geran.Sub → List Geran.Sub := sorry

/-- Prepend each condition `c ∈ cs` to `path`, accumulating into `acc`. -/
def geranPrependConds (path : List LevelParam) :
    List (List LevelParam) → List (List LevelParam) → List (List LevelParam) := sorry

/-- Cartesian prepend `[c ++ p | p ∈ paths, c ∈ cs]` (first-order, zero closures). -/
def geranCrossConds (cs : List (List LevelParam)) :
    List (List LevelParam) → List (List LevelParam) → List (List LevelParam) := sorry

/-- Structurally recursive first-order batch sublevel decomposition across all `paths`
(zero `WellFounded.fix`, zero `List.foldl` / `List.contains` closures). -/
def geranDecomposeAllFO (k : Nat) : Level → List (List LevelParam) → List Geran.Sub → List Geran.Sub := sorry

/-- First-order zero-closure twin of `Geran.leq`. -/
def geranLeqFO (l r : Level) (diff : Int) : Bool := sorry

/-! ## Single-scrutinee fuel-erasure-ready `leqCorePure` -/

/-- Split on parameter `p` being `0` vs `succ p` (`.peel` SCC member). -/
def leqCoreByCases : Nat → LevelParam → Level → Level → Int → Option Bool := sorry

/-- Handle `r' = .imax x y` when `l'` is not an active `imax` (`.peel` SCC member). -/
def leqCoreRightImax : Nat → Level → Level → Level → Int → Option Bool := sorry

/-- Handle `l' = .imax a b` when `r'` is not an `imax` (`.peel` SCC member). -/
def leqCoreLeftImax : Nat → Level → Level → Level → Int → Option Bool := sorry

/-- Handle `.imax a b` against `.imax x y` after the syntactic-equality check (`.peel` SCC member). -/
def leqCoreImaxPair : Nat → Level → Level → Level → Level → Int → Option Bool := sorry

/-- Direct first-order `HashMap`-free `leqCore` with zero-fuel `.succ` peeling
and nested single-scrutinee `match`es (zero `_sparseCasesOn`, zero `Level.decEq`).
Scrutinizes `fuel` only at entry (`0` vs `fuel + 1`) and passes `fuel` verbatim
only to members of this SCC, enabling Certified Fuel Erasure. -/
def leqCorePure : Nat → Level → Level → Int → Option Bool := sorry

/-- Zero-fuel 1-argument semantic zeroness check (`∀ φ, eval φ l = 0`),
globally pointer-memoizable in Formal Aiur. -/
def isAlwaysZero : Level → Bool := sorry

/-- Decide `l ≤ r` semantically using `leqCorePure` (`.pass` wrapper on `fuel`). -/
def leqPure (fuel : Nat) (l r : Level) : Option Bool := sorry

/-- Decide semantic equivalence of two levels using `leqPure` (`.pass` wrapper on `fuel`). -/
def isEquivPure (fuel : Nat) (l r : Level) : Option Bool := sorry

/-- Pointwise semantic equivalence of two level lists (nested single-scrutinee `match`,
`.pass` wrapper on `fuel`). -/
def isEquivListPure (fuel : Nat) : List Level → List Level → Option Bool := sorry

end Level

/-- Zero-fuel, `HashMap`-free tower fire guard for a `ProjEntry`.
Uses zero-fuel `Level.evalOne` on `structSort` and zero-fuel `Level.isAlwaysZero`
on the instantiated `fieldSort`. -/
def ProjEntry.fireOkPure (entry : ProjEntry md) (us : List Level) : Bool := sorry

/-- Indexed, zero-fuel single `And` rescue slot guard (`j ∈ {0, 1}`). -/
def andRescueSlotOkPure (final : FinalTrie md) (limit : Nat)
    (ctor : Key md) (nP : Nat) (ust : List Level) (j : Nat) : Bool := sorry

/-- Indexed, zero-fuel `And` rescue slot guard (unrolled over `{0, 1}`). -/
def andRescueSlotsPure (final : FinalTrie md) (limit : Nat)
    (ctor : Key md) (nP : Nat) (ust : List Level) : Bool := sorry

end Ix.Kernel
