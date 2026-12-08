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
def fastLevelFuel : Nat := 4611686018427387903

namespace Level

/-- Structurally strip all leading `.succ` constructors without consuming fuel. -/
def peelSucc : Level → Nat → Level × Nat
  | .succ s, acc => peelSucc s (acc + 1)
  | .zero, acc => (.zero, acc)
  | .max a b, acc => (.max a b, acc)
  | .imax a b, acc => (.imax a b, acc)
  | .param p, acc => (.param p, acc)

/-- Evaluate a level with every parameter assigned `1` (zero fuel, zero allocation).
Non-zero iff the level is not semantically identically zero. -/
def evalOne : Level → Nat
  | .zero => 0
  | .succ l => l.evalOne + 1
  | .max l r => Max.max l.evalOne r.evalOne
  | .imax l r => if Nat.beq r.evalOne 0 then 0 else Max.max l.evalOne r.evalOne
  | .param _ => 1

/-! ## First-order zero-closure `Geran.leq` -/

/-- First-order `Geran.Sub.isZero` (explicit 2 constructors). -/
@[inline] def geranSubIsZeroFO : Geran.Sub → Bool
  | .const _ c => Nat.beq c 0
  | .var _ _ _ => false

/-- First-order `Geran.dominates` (nested single-scrutinee `match`, zero closures). -/
def geranDominatesFO (a b : Geran.Sub) : Bool :=
  match a with
  | .const p c =>
    match b with
    | .const q c' => natListSubsetFO p q && Nat.ble c c'
    | .var q y k' => natListSubsetFO p q && natListContainsFO q y && Nat.ble c (k' + 1)
  | .var p x k =>
    match b with
    | .const _ _ => false
    | .var q y k' => natListSubsetFO p q && Nat.beq x y && Nat.ble k k'

/-- First-order `t.any (Geran.dominates a)`. -/
def geranAnyDominatesFO (a : Geran.Sub) : List Geran.Sub → Bool
  | [] => false
  | b :: bs => geranDominatesFO a b || geranAnyDominatesFO a bs

/-- First-order `Geran.le` (zero `List.all`/`List.any` closures). -/
def geranLeFO (t : List Geran.Sub) : List Geran.Sub → Bool
  | [] => true
  | a :: as => (geranSubIsZeroFO a || geranAnyDominatesFO a t) && geranLeFO t as

/-- Prepend `.const path k` for each `path ∈ paths`. -/
def geranAddConstPaths (k : Nat) : List (List LevelParam) → List Geran.Sub → List Geran.Sub
  | [], acc => acc
  | path :: paths, acc => geranAddConstPaths k paths (.const path k :: acc)

/-- Prepend the `.param x` sublevels for each `path ∈ paths`. -/
def geranAddParamPaths (x : LevelParam) (k : Nat) :
    List (List LevelParam) → List Geran.Sub → List Geran.Sub
  | [], acc => acc
  | path :: paths, acc =>
    let acc' :=
      if natListContainsFO path x then .var path x k :: acc
      else .var (x :: path) x k :: .const path k :: acc
    geranAddParamPaths x k paths acc'

/-- Prepend each condition `c ∈ cs` to `path`, accumulating into `acc`. -/
def geranPrependConds (path : List LevelParam) :
    List (List LevelParam) → List (List LevelParam) → List (List LevelParam)
  | [], acc => acc
  | c :: cs, acc => geranPrependConds path cs ((c ++ path) :: acc)

/-- Cartesian prepend `[c ++ p | p ∈ paths, c ∈ cs]` (first-order, zero closures). -/
def geranCrossConds (cs : List (List LevelParam)) :
    List (List LevelParam) → List (List LevelParam) → List (List LevelParam)
  | [], acc => acc
  | p :: ps, acc => geranCrossConds cs ps (geranPrependConds p cs acc)

/-- Structurally recursive first-order batch sublevel decomposition across all `paths`
(zero `WellFounded.fix`, zero `List.foldl` / `List.contains` closures). -/
def geranDecomposeAllFO (k : Nat) : Level → List (List LevelParam) → List Geran.Sub → List Geran.Sub
  | .zero, paths, acc => geranAddConstPaths k paths acc
  | .succ u, paths, acc => geranDecomposeAllFO (k + 1) u paths acc
  | .max u v, paths, acc =>
    geranDecomposeAllFO k v paths (geranDecomposeAllFO k u paths acc)
  | .imax u v, paths, acc =>
    geranDecomposeAllFO k u (geranCrossConds (Geran.nzConds v) paths [])
      (geranDecomposeAllFO k v paths acc)
  | .param x, paths, acc => geranAddParamPaths x k paths acc

/-- First-order zero-closure twin of `Geran.leq`. -/
def geranLeqFO (l r : Level) (diff : Int) : Bool :=
  if 0 ≤ diff then
    geranLeFO (geranDecomposeAllFO diff.natAbs r [[]] []) (geranDecomposeAllFO 0 l [[]] [])
  else
    geranLeFO (geranDecomposeAllFO 0 r [[]] []) (geranDecomposeAllFO diff.natAbs l [[]] [])

/-! ## Single-scrutinee fuel-erasure-ready `leqCorePure` -/

mutual

/-- Split on parameter `p` being `0` vs `succ p` (`.peel` SCC member). -/
def leqCoreByCases : Nat → LevelParam → Level → Level → Int → Option Bool
  | 0, _, _, _, _ => none
  | fuel + 1, p, l', r', d =>
    match leqCorePure fuel (levelSimplifyFO (levelSubstFO [p] [.zero] l'))
        (levelSimplifyFO (levelSubstFO [p] [.zero] r')) d with
    | some true =>
      leqCorePure fuel (levelSimplifyFO (levelSubstFO [p] [.succ (.param p)] l'))
        (levelSimplifyFO (levelSubstFO [p] [.succ (.param p)] r')) d
    | some false => some false
    | none => none

/-- Handle `r' = .imax x y` when `l'` is not an active `imax` (`.peel` SCC member). -/
def leqCoreRightImax : Nat → Level → Level → Level → Int → Option Bool
  | 0, _, _, _, _ => none
  | fuel + 1, l', x, y, d =>
    match y with
    | .param p => leqCoreByCases fuel p l' (.imax x (.param p)) d
    | .imax j k => leqCorePure fuel l' (.max (.imax x k) (.imax j k)) d
    | .max j k => leqCorePure fuel l' (levelSimplifyFO (.max (.imax x j) (.imax x k))) d
    | .zero => none
    | .succ _ => none

/-- Handle `l' = .imax a b` when `r'` is not an `imax` (`.peel` SCC member). -/
def leqCoreLeftImax : Nat → Level → Level → Level → Int → Option Bool
  | 0, _, _, _, _ => none
  | fuel + 1, a, b, r', d =>
    match b with
    | .param p => leqCoreByCases fuel p (.imax a (.param p)) r' d
    | .imax x₁ y₁ => leqCorePure fuel (.max (.imax a y₁) (.imax x₁ y₁)) r' d
    | .max x₁ y₁ => leqCorePure fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) r' d
    | .zero => none
    | .succ _ => none

/-- Handle `.imax a b` against `.imax x y` after the syntactic-equality check (`.peel` SCC member). -/
def leqCoreImaxPair : Nat → Level → Level → Level → Level → Int → Option Bool
  | 0, _, _, _, _, _ => none
  | fuel + 1, a, b, x, y, d =>
    match b with
    | .param p => leqCoreByCases fuel p (.imax a (.param p)) (.imax x y) d
    | .imax x₁ y₁ =>
      match y with
      | .param p => leqCoreByCases fuel p (.imax a (.imax x₁ y₁)) (.imax x (.param p)) d
      | .zero => leqCorePure fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) d
      | .succ _ => leqCorePure fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) d
      | .max _ _ => leqCorePure fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) d
      | .imax _ _ => leqCorePure fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) d
    | .max x₁ y₁ =>
      match y with
      | .param p => leqCoreByCases fuel p (.imax a (.max x₁ y₁)) (.imax x (.param p)) d
      | .zero =>
        leqCorePure fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) d
      | .succ _ =>
        leqCorePure fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) d
      | .max _ _ =>
        leqCorePure fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) d
      | .imax _ _ =>
        leqCorePure fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) d
    | .zero => leqCoreRightImax fuel (.imax a .zero) x y d
    | .succ s => leqCoreRightImax fuel (.imax a (.succ s)) x y d

/-- Direct first-order `HashMap`-free `leqCore` with zero-fuel `.succ` peeling
and nested single-scrutinee `match`es (zero `_sparseCasesOn`, zero `Level.decEq`).
Scrutinizes `fuel` only at entry (`0` vs `fuel + 1`) and passes `fuel` verbatim
only to members of this SCC, enabling Certified Fuel Erasure. -/
def leqCorePure : Nat → Level → Level → Int → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, l, r, diff =>
    let pl := peelSucc l 0
    let pr := peelSucc r 0
    let l' := pl.1
    let r' := pr.1
    let d : Int := diff - (pl.2 : Int) + (pr.2 : Int)
    if levelIsZeroLitFO l' && decide (d ≥ 0) then some true
    else if levelIsZeroLitFO r' && decide (d < 0) then some false
    else
      match l' with
      | .zero =>
        match r' with
        | .zero => none
        | .succ _ => none
        | .param _ => some (decide (d ≥ 0))
        | .max x y =>
          match leqCorePure fuel l' x d with
          | some true => some true
          | some false => leqCorePure fuel l' y d
          | none => none
        | .imax x y => leqCoreRightImax fuel l' x y d
      | .succ _ =>
        match r' with
        | .zero => none
        | .succ _ => none
        | .max _ _ => none
        | .param _ => none
        | .imax x y => leqCoreRightImax fuel l' x y d
      | .param a =>
        match r' with
        | .zero => some false
        | .succ _ => none
        | .param x => some (Nat.beq a x && decide (d ≥ 0))
        | .max x y =>
          match leqCorePure fuel l' x d with
          | some true => some true
          | some false =>
            match leqCorePure fuel l' y d with
            | some true => some true
            | some false =>
              some (if Geran.withinBudget l' r' then geranLeqFO l' r' d else false)
            | none => none
          | none => none
        | .imax x y => leqCoreRightImax fuel l' x y d
      | .max a b =>
        match leqCorePure fuel a r' d with
        | some true => leqCorePure fuel b r' d
        | some false => some false
        | none => none
      | .imax a b =>
        match r' with
        | .imax x y =>
          if levelEqFO a x && levelEqFO b y && decide (d ≥ 0) then some true
          else leqCoreImaxPair fuel a b x y d
        | .zero => leqCoreLeftImax fuel a b r' d
        | .succ _ => leqCoreLeftImax fuel a b r' d
        | .max _ _ => leqCoreLeftImax fuel a b r' d
        | .param _ => leqCoreLeftImax fuel a b r' d

end

/-- Zero-fuel 1-argument semantic zeroness check (`∀ φ, eval φ l = 0`),
globally pointer-memoizable in Formal Aiur. -/
def isAlwaysZero : Level → Bool
  | .zero => true
  | .succ _ => false
  | .param _ => false
  | .max a b => isAlwaysZero a && isAlwaysZero b
  | .imax _ b => isAlwaysZero b

/-- Decide `l ≤ r` semantically using `leqCorePure` (`.pass` wrapper on `fuel`). -/
def leqPure (fuel : Nat) (l r : Level) : Option Bool :=
  leqCorePure fuel (levelSimplifyFO l) (levelSimplifyFO r) 0

/-- Decide semantic equivalence of two levels using `leqPure` (`.pass` wrapper on `fuel`). -/
def isEquivPure (fuel : Nat) (l r : Level) : Option Bool :=
  if levelEqFO l r then some true
  else
    let sl := levelSimplifyFO l
    let sr := levelSimplifyFO r
    if levelEqFO sl sr then some true
    else
      match leqCorePure fuel sl sr 0 with
      | some true => leqCorePure fuel sr sl 0
      | some false => some false
      | none => none

/-- Pointwise semantic equivalence of two level lists (nested single-scrutinee `match`,
`.pass` wrapper on `fuel`). -/
def isEquivListPure (fuel : Nat) : List Level → List Level → Option Bool
  | [], rs =>
    match rs with
    | [] => some true
    | _ :: _ => some false
  | l :: ls, rs =>
    match rs with
    | [] => some false
    | r :: rs' =>
      match isEquivPure fuel l r with
      | some true => isEquivListPure fuel ls rs'
      | some false => some false
      | none => none

end Level

/-- Zero-fuel, `HashMap`-free tower fire guard for a `ProjEntry`.
Uses zero-fuel `Level.evalOne` on `structSort` and zero-fuel `Level.isAlwaysZero`
on the instantiated `fieldSort`. -/
def ProjEntry.fireOkPure (entry : ProjEntry md) (us : List Level) : Bool :=
  if !Nat.beq entry.structSort.evalOne 0 then true
  else Level.isAlwaysZero (levelSubstFO entry.levelParams us entry.fieldSort)

/-- Indexed, zero-fuel single `And` rescue slot guard (`j ∈ {0, 1}`). -/
def andRescueSlotOkPure (final : FinalTrie md) (limit : Nat)
    (ctor : Key md) (nP : Nat) (ust : List Level) (j : Nat) : Bool :=
  match indexedFindProj? final limit andName j with
  | some e =>
    keyEqFO e.ctor ctor && Nat.beq e.numParams nP && Nat.beq e.numFields 2 &&
      e.fireOkPure ust
  | none => false

/-- Indexed, zero-fuel `And` rescue slot guard (unrolled over `{0, 1}`). -/
def andRescueSlotsPure (final : FinalTrie md) (limit : Nat)
    (ctor : Key md) (nP : Nat) (ust : List Level) : Bool :=
  andRescueSlotOkPure final limit ctor nP ust 0 &&
  andRescueSlotOkPure final limit ctor nP ust 1

end Ix.Kernel
