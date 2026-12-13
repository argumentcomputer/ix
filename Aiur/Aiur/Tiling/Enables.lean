import Aiur.Tiling.Refinement
import Aiur.Optimized.Grouping.Memo
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-!
# Boolean enables, checked

LogUp's field balance is read as integer counts only if every send and memory
enable is `0` or `1` on every row (`Bridge.Boolean`). `checkEnables c` decides a
certificate for that from the activated chip's own constraints, so the fact is
a consequence of `(lower idOf c).Holds w` rather than a hypothesis.

An enable `e` is certified (`boolCert cs e`) when

* it is identically `0` or `1`;
* some constraint of `cs` is identical to `e·(e − 1)` or to `e − e·e`;
* it is a product `x·y` of certified factors; or
* it is `1 − x` for a certified `x`.

Identity is decided by the sound normal form of `Poly.lean`. The certificate is
syntactic: an enable the checker cannot certify is rejected, never assumed.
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

/-- `boolEnum` over the certified-boolean variables of an explicit list `V0` instead of
every certified-boolean variable near `e`. -/
def boolEnumOn (cs : List (ArithExpr F)) (V0 : List Var) (e : ArithExpr F) : Bool :=
  let V := V0.dedup.filter fun v => boolDirect cs (.var v)
  let C := cs.filter fun c => (varsOf c).all (· ∈ V)
  decide (V.length ≤ 12) && (varsOf e).all (· ∈ V) &&
    V.sublists.all fun S =>
      !(C.all fun c => decide (c.denote (indicator S) = 0)) ||
        decide (e.denote (indicator S) = 0) || decide (e.denote (indicator S) = 1)

/-- The variables that are the only variable outside `E` of some constraint. -/
def boolOneOut (cs : List (ArithExpr F)) (E : List Var) : List Var :=
  (cs.filterMap fun c =>
    match (varsOf c).dedup.filter (· ∉ E) with
    | [v] => some v
    | _ => none).dedup

/-- `boolEnum` over the variables of `e` alone, or together with one variable that
completes a constraint over them. A default arm nested in a multi-arm parent has the
enable `Σ I − Σ J` (parent arms minus sibling arms); `boolEnum` gives up on it when the
parent's selector group pulls more than 12 variables in, although the constraints relating
`I`, `J` and the single nested-match selector already decide it. -/
def boolEnumNear (cs : List (ArithExpr F)) (e : ArithExpr F) : Bool :=
  let E := (varsOf e).dedup
  boolEnumOn cs E e || (boolOneOut cs E).any fun v => boolEnumOn cs (E ++ [v]) e

/-- `boolEnumOn` with `lim` in place of the bound `12` on the enumerated variables. -/
def boolEnumOnUpTo (cs : List (ArithExpr F)) (lim : Nat) (V0 : List Var) (e : ArithExpr F) :
    Bool :=
  let V := V0.dedup.filter fun v => boolDirect cs (.var v)
  let C := cs.filter fun c => (varsOf c).all (· ∈ V)
  decide (V.length ≤ lim) && (varsOf e).all (· ∈ V) &&
    V.sublists.all fun S =>
      !(C.all fun c => decide (c.denote (indicator S) = 0)) ||
        decide (e.denote (indicator S) = 0) || decide (e.denote (indicator S) = 1)

/-- The variables of `e`, followed by those of every constraint over certified-boolean
variables that shares a variable with `e` and has at least `minOut` variables outside `e`'s
and at least `minVars` variables in all. -/
def boolCloseVars (cs : List (ArithExpr F)) (minOut minVars : Nat) (e : ArithExpr F) :
    List Var :=
  let E := (varsOf e).dedup
  let near := cs.filter fun c =>
    (varsOf c).any (· ∈ E) && decide (minOut ≤ ((varsOf c).dedup.filter (· ∉ E)).length) &&
      decide (minVars ≤ (varsOf c).dedup.length) &&
      (varsOf c).all fun v => boolDirect cs (.var v)
  E ++ ((near.flatMap varsOf).dedup.filter (· ∉ E))

/-- Case analysis over at most `2^18` assignments of the variables of `e` and of nearby
selector constraints. A merged default-arm enable `1 − Σ I + Σ J` relates selectors at several
nesting levels: their parent groups and the constraint placing `J` under its parent arm are
needed, while the chains of single default selectors below an arm are not. The candidates are
every nearby constraint with two outside variables, then only the wide ones (six or more
variables: whole selector groups). -/
def boolEnumClose (cs : List (ArithExpr F)) (e : ArithExpr F) : Bool :=
  boolEnumOnUpTo cs 18 (boolCloseVars cs 2 0 e) e ||
    boolEnumOnUpTo cs 18 (boolCloseVars cs 1 6 e) e

/-! ### Hierarchical one-hot groups

A merged lookup enable is a sum of selectors of mutually exclusive match arms
nested at different depths. Each nesting level only relates a child group `T` to
the parent arms `U` it refines (`Σ T·(Σ U − Σ T) = 0`), so no single constraint
covers the whole sum. `boolHier` starts from a one-hot group `J` (`boolSum`'s
premise) and repeatedly replaces parent arms `U` by a child group `T`; every
list reached has at most one variable set, so a sum of distinct variables among
them is `0` or `1`. -/

/-- `T` is a certified one-hot group: distinct variables, each one and their sum
certified boolean, and fewer than `bound` of them. -/
def hierGroup (cs : List (ArithExpr F)) (bound : Nat) (T : List Var) : Bool :=
  decide T.Nodup && decide (T.length < bound) && T.all (fun j => boolDirect cs (.var j)) &&
    boolDirect cs (sumExpr T)

/-- Search heuristic for a refinement of `S` by the child group `T` of the parent
arms `U`: it brings in a new variable and keeps the target variables `I`. -/
def hierUseful (I S T U : List Var) : Bool :=
  !U.isEmpty && !(T.all (· ∈ S)) && !(U.any (· ∈ I))

/-- The refinement of the at-most-one list `S` by a constraint `x·y` with
`x = Σ T` a one-hot group and `y ≡ Σ U − Σ T` for parent arms `U ⊆ S`: if a
variable of `T` is set then so is one of `U`, so the variables of `S` outside `U`
are clear. -/
def hierRefine (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var) (x y : ArithExpr F) :
    Option (List Var) :=
  match addVars x with
  | none => none
  | some T =>
    let U := (varsOf y).dedup.filter (· ∉ T)
    if (hierUseful I S T U && U.all (· ∈ S) &&
        Poly.Identical (Poly.ofExpr y) (Poly.ofExpr (.sub (sumExpr U) (sumExpr T))) &&
        hierGroup cs bound T) = true then
      some (S.filter (· ∉ U) ++ T)
    else none

/-- `hierRefine` by the constraint `c`, read as `x·y` or as `y·x`. -/
def hierAt (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var) :
    ArithExpr F → Option (List Var)
  | .mul x y =>
    match hierRefine cs bound I S x y with
    | some S' => some S'
    | none => hierRefine cs bound I S y x
  | _ => none

/-- The first refinement of `S` by a constraint of `ds`. -/
def hierStep (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var) :
    List (ArithExpr F) → Option (List Var)
  | [] => none
  | c :: ds =>
    match hierAt cs bound I S c with
    | some S' => some S'
    | none => hierStep cs bound I S ds

/-- Refine `S` until it covers `I`, no refinement applies, or `fuel` runs out. -/
def hierSat (cs : List (ArithExpr F)) (bound : Nat) (I : List Var) :
    Nat → List Var → List Var
  | 0, S => S
  | fuel + 1, S =>
    if (I.all (· ∈ S)) = true then S
    else
      match hierStep cs bound I S cs with
      | some S' => hierSat cs bound I fuel S'
      | none => S

/-- `e` is `d` or `1 − d` for `d = Σ U − Σ T`, where the constraint `x·y` with `x = Σ T`
and `y ≡ d` relates a one-hot child group `T` to parent arms `U ⊆ S`. This is the
selector of a default arm: the parent arms minus the sibling arms. -/
def hierSplitAt (cs : List (ArithExpr F)) (bound : Nat) (S : List Var) (e : ArithExpr F) :
    ArithExpr F → Bool
  | .mul x y =>
    match addVars x with
    | none => false
    | some T =>
      let U := (varsOf y).dedup.filter (· ∉ T)
      let d : ArithExpr F := .sub (sumExpr U) (sumExpr T)
      U.all (· ∈ S) &&
        (Poly.Identical (Poly.ofExpr e) (Poly.ofExpr d) ||
          Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (.sub (.const 1) d))) &&
        Poly.Identical (Poly.ofExpr y) (Poly.ofExpr d) && hierGroup cs bound T
  | _ => false

/-- `e` is `0` or `1` given that `S` has at most one variable set: either `I ⊆ S` and
`shape` says that `e` is `Σ I` or `1 − Σ I`, or `hierSplitAt` applies. -/
def hierCover (cs : List (ArithExpr F)) (bound : Nat) (I S : List Var) (shape : Bool)
    (e : ArithExpr F) : Bool :=
  (shape && I.all fun v => v ∈ S) || cs.any (hierSplitAt cs bound S e)

/-- Some one-hot group `J`, refined by `hierSat` towards the distinct variables `I` of `e`,
passes `hierCover`. -/
def boolHierOn (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  let I := (varsOf e).dedup
  let shape := Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (sumExpr I)) ||
    Poly.Identical (Poly.ofExpr e) (Poly.ofExpr (.sub (.const 1) (sumExpr I)))
  !I.isEmpty &&
    cs.any fun c =>
      let J := (varsOf c).dedup
      hierGroup cs bound J && hierCover cs bound I (hierSat cs bound I cs.length J) shape e

/-- The variables of a one-hot group `T`, meeting `E`, that a constraint `Σ T·(0 − Σ T)`
forces to `0`. This is the shape of a merged arm whose parent arms are all statically
unreachable. -/
def hierZeroAt (cs : List (ArithExpr F)) (bound : Nat) (E : List Var) :
    ArithExpr F → List Var
  | .mul x y =>
    match addVars x with
    | none => []
    | some T =>
      if (T.any (· ∈ E) &&
          Poly.Identical (Poly.ofExpr y) (Poly.ofExpr (.sub (.const 0) (sumExpr T))) &&
          hierGroup cs bound T) = true then T
      else []
  | _ => []

/-- `e` with every variable in `Z` replaced by `0`. -/
def zeroSubst (Z : List Var) (e : ArithExpr F) : ArithExpr F :=
  Z.foldr (fun z e => substVar z 0 e) e

/-- `boolHierOn` for `e` with its variables forced to `0` by `hierZeroAt` removed. -/
def boolHier (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  let E := (varsOf e).dedup
  boolHierOn cs bound (zeroSubst (cs.flatMap (hierZeroAt cs bound E)) e)

def boolAny (cs : List (ArithExpr F)) (bound : Nat) (e : ArithExpr F) : Bool :=
  boolCert cs e || boolSum cs bound e || boolLinear cs bound e || boolEnum cs e ||
    boolEnumNear cs e || boolHier cs bound e || boolEnumClose cs e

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

theorem boolDirect_sound {cs : List (ArithExpr F)} {e : ArithExpr F} {w : Var → F}
    (h : boolDirect cs e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolDirect, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (h | h) | ⟨c, hc, h | h⟩
  · left
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr] at this
    simpa [Poly.denote] using this
  · right
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr] at this
    simpa [Poly.denote, Poly.const, Mono.eval] using this
  · have zero := sat c hc
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr, zero] at this
    simp only [boolExpr, Scalar.Circuit.ArithExpr.denote] at this
    rcases mul_eq_zero.mp this.symm with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · have zero := sat c hc
    have := Poly.Identical.denote w h
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr, zero] at this
    simp only [Scalar.Circuit.ArithExpr.denote] at this
    have : e.denote w * (1 - e.denote w) = 0 := by rw [mul_sub, mul_one]; exact this.symm
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm

theorem boolCert_sound {cs : List (ArithExpr F)} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w) :
    ∀ {e : ArithExpr F}, boolCert cs e = true → e.denote w = 0 ∨ e.denote w = 1
  | .const _, h => boolDirect_sound h sat
  | .var _, h => boolDirect_sound h sat
  | .add _ _, h => boolDirect_sound h sat
  | .mul x y, h => by
      simp only [boolCert, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨hx, hy⟩
      · exact boolDirect_sound h sat
      · have bx := boolCert_sound sat hx
        have byy := boolCert_sound sat hy
        simp only [Scalar.Circuit.ArithExpr.denote]
        rcases bx with bx | bx <;> rcases byy with byy | byy <;> simp [bx, byy]
  | .sub x y, h => by
      simp only [boolCert, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨hx, hy⟩
      · exact boolDirect_sound h sat
      · have one := Poly.Identical.denote w hx
        rw [Poly.denote_ofExpr] at one
        simp only [Poly.denote, Poly.const, Mono.eval] at one
        simp only [List.map_cons, List.map_nil, List.prod_nil, mul_one, List.sum_cons,
          List.sum_nil, add_zero] at one
        have byy := boolCert_sound sat hy
        simp only [Scalar.Circuit.ArithExpr.denote, one]
        rcases byy with byy | byy <;> simp [byy]

theorem substVar_denote (v : Var) (k : F) (w : Var → F) (at_ : w v = k) :
    ∀ e : ArithExpr F, (substVar v k e).denote w = e.denote w
  | .const _ => rfl
  | .var u => by
      by_cases h : u = v
      · subst h; simp [substVar, Scalar.Circuit.ArithExpr.denote, at_]
      · simp [substVar, h, Scalar.Circuit.ArithExpr.denote]
  | .add x y => by simp [substVar, Scalar.Circuit.ArithExpr.denote, substVar_denote v k w at_ x,
      substVar_denote v k w at_ y]
  | .sub x y => by simp [substVar, Scalar.Circuit.ArithExpr.denote, substVar_denote v k w at_ x,
      substVar_denote v k w at_ y]
  | .mul x y => by simp [substVar, Scalar.Circuit.ArithExpr.denote, substVar_denote v k w at_ x,
      substVar_denote v k w at_ y]

theorem addVars_denote {w : Var → F} :
    ∀ {e : ArithExpr F} {I : List Var}, addVars e = some I → e.denote w = (I.map w).sum
  | .var v, I, h => by
      simp only [addVars, Option.some.injEq] at h
      subst h; simp [Scalar.Circuit.ArithExpr.denote]
  | .add x y, I, h => by
      simp only [addVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [Scalar.Circuit.ArithExpr.denote, addVars_denote ha, addVars_denote hb]
  | .const _, _, h => by simp [addVars] at h
  | .sub _ _, _, h => by simp [addVars] at h
  | .mul _ _, _, h => by simp [addVars] at h

theorem sumExpr_denote (w : Var → F) (vs : List Var) : (sumExpr vs).denote w = (vs.map w).sum := by
  induction vs with
  | nil => simp [sumExpr, Scalar.Circuit.ArithExpr.denote]
  | cons v vs ih =>
      simp only [sumExpr, List.foldr_cons] at ih ⊢
      simp [Scalar.Circuit.ArithExpr.denote, ih]

/-- A sum of `0`/`1` values over a finset is the number of ones. -/
theorem finset_sum_bits {S : Finset Var} {w : Var → F} (bits : ∀ j ∈ S, w j = 0 ∨ w j = 1) :
    ∑ j ∈ S, w j = ((S.filter fun j => w j = 1).card : F) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rcases bits j hj with h | h <;> simp [h]

theorem boolSum_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F} {w : Var → F}
    (small : SmallCast F bound) (h : boolSum cs bound e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold boolSum at h
  cases hI : addVars e with
  | none => simp [hI] at h
  | some I =>
    simp only [hI, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at h
    obtain ⟨nodupI, c, _, ⟨⟨sub, bitsJ⟩, sumJ⟩, short⟩ := h
    set J := (varsOf c).dedup
    have nodupJ : J.Nodup := List.nodup_dedup _
    have bits : ∀ j ∈ J.toFinset, w j = 0 ∨ w j = 1 := fun j hj => by
      have := boolDirect_sound (bitsJ j (List.mem_toFinset.mp hj)) sat
      simpa [Scalar.Circuit.ArithExpr.denote] using this
    have total := boolDirect_sound sumJ sat
    rw [sumExpr_denote, ← List.sum_toFinset _ nodupJ, finset_sum_bits bits] at total
    set k := (J.toFinset.filter fun j => w j = 1).card
    have kle : k ≤ J.length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le J)
    have kOne : k ≤ 1 := by
      rcases total with t | t
      · have := small k (by omega) t; omega
      · by_contra big
        have : ((k - 1 : Nat) : F) = 0 := by
          rw [Nat.cast_sub (by omega), t]; simp
        have := small (k - 1) (by omega) this
        omega
    have subset : I.toFinset ⊆ J.toFinset := fun i hi =>
      List.mem_toFinset.mpr (sub i (List.mem_toFinset.mp hi))
    have bitsI : ∀ i ∈ I.toFinset, w i = 0 ∨ w i = 1 := fun i hi => bits i (subset hi)
    rw [addVars_denote hI, ← List.sum_toFinset _ nodupI, finset_sum_bits bitsI]
    have le : (I.toFinset.filter fun j => w j = 1).card ≤ k :=
      Finset.card_le_card (Finset.filter_subset_filter _ subset)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le.trans kOne) with h0 | h1
    · left; rw [h0]; simp
    · right; rw [h1]; simp

theorem boolLinear_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F} {w : Var → F}
    (small : SmallCast F bound) (h : boolLinear cs bound e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  change Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1
  simp only [boolLinear, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨_, sum⟩, same | compl⟩ := h
  · have := Poly.Identical.denote w same
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
    rw [this]
    exact boolSum_sound small sum sat
  · have := Poly.Identical.denote w compl
    rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
    rw [this]
    simp only [Scalar.Circuit.ArithExpr.denote]
    rcases boolSum_sound small sum sat with b | b <;> simp [b]

theorem denote_congr_vars {w a : Var → F} :
    ∀ (x : ArithExpr F), (∀ v ∈ varsOf x, w v = a v) →
      Scalar.Circuit.ArithExpr.denote w x = Scalar.Circuit.ArithExpr.denote a x
  | .const _, _ => rfl
  | .var v, h => by simp [Scalar.Circuit.ArithExpr.denote, h v (by simp [varsOf])]
  | .add x y, h => by
      simp only [Scalar.Circuit.ArithExpr.denote]
      rw [denote_congr_vars x fun v hv => h v (by simp [varsOf, hv]),
        denote_congr_vars y fun v hv => h v (by simp [varsOf, hv])]
  | .sub x y, h => by
      simp only [Scalar.Circuit.ArithExpr.denote]
      rw [denote_congr_vars x fun v hv => h v (by simp [varsOf, hv]),
        denote_congr_vars y fun v hv => h v (by simp [varsOf, hv])]
  | .mul x y, h => by
      simp only [Scalar.Circuit.ArithExpr.denote]
      rw [denote_congr_vars x fun v hv => h v (by simp [varsOf, hv]),
        denote_congr_vars y fun v hv => h v (by simp [varsOf, hv])]

theorem boolEnum_sound {cs : List (ArithExpr F)} {e : ArithExpr F} {w : Var → F}
    (h : boolEnum cs e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  change Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1
  simp only [boolEnum, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, inV⟩, cases⟩ := h
  set V := boolVars cs e
  have bits : ∀ v ∈ V, w v = 0 ∨ w v = 1 := by
    intro v hv
    have hb : boolDirect cs (.var v) = true := (List.mem_filter.mp hv).2
    simpa [Scalar.Circuit.ArithExpr.denote] using boolDirect_sound hb sat
  set S := V.filter fun v => decide (w v = 1)
  have agree : ∀ v ∈ V, w v = indicator S v := by
    intro v hv
    simp only [indicator, S, List.mem_filter, decide_eq_true_eq]
    rcases bits v hv with h0 | h1
    · have : ¬ w v = 1 := by rw [h0]; exact zero_ne_one
      simp [h0]
    · simp [hv, h1]
  have hS := cases S (List.mem_sublists.mpr (List.filter_sublist))
  have congrE := denote_congr_vars e fun v hv => agree v (inV v hv)
  rw [congrE]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hS
  rcases hS with (hC | h0) | h1
  · exfalso
    have : (cs.filter fun c => (varsOf c).all (· ∈ V)).all
        (fun c => decide (Scalar.Circuit.ArithExpr.denote (indicator S) c = 0)) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      have hc' := List.mem_filter.mp hc
      have allV : ∀ v ∈ varsOf c, v ∈ V := by
        simpa [List.all_eq_true] using hc'.2
      rw [decide_eq_true_eq, ← denote_congr_vars c fun v hv => agree v (allV v hv)]
      exact sat c hc'.1
    rw [this] at hC
    exact Bool.false_ne_true hC.symm
  · exact Or.inl h0
  · exact Or.inr h1

theorem boolEnumOn_sound {cs : List (ArithExpr F)} {V0 : List Var} {e : ArithExpr F}
    {w : Var → F} (h : boolEnumOn cs V0 e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  change Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1
  simp only [boolEnumOn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, inV⟩, cases⟩ := h
  set V := V0.dedup.filter fun v => boolDirect cs (.var v)
  have bits : ∀ v ∈ V, w v = 0 ∨ w v = 1 := by
    intro v hv
    have hb : boolDirect cs (.var v) = true := (List.mem_filter.mp hv).2
    simpa [Scalar.Circuit.ArithExpr.denote] using boolDirect_sound hb sat
  set S := V.filter fun v => decide (w v = 1)
  have agree : ∀ v ∈ V, w v = indicator S v := by
    intro v hv
    simp only [indicator, S, List.mem_filter, decide_eq_true_eq]
    rcases bits v hv with h0 | h1
    · have : ¬ w v = 1 := by rw [h0]; exact zero_ne_one
      simp [h0]
    · simp [hv, h1]
  have hS := cases S (List.mem_sublists.mpr (List.filter_sublist))
  have congrE := denote_congr_vars e fun v hv => agree v (inV v hv)
  rw [congrE]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hS
  rcases hS with (hC | h0) | h1
  · exfalso
    have : (cs.filter fun c => (varsOf c).all (· ∈ V)).all
        (fun c => decide (Scalar.Circuit.ArithExpr.denote (indicator S) c = 0)) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      have hc' := List.mem_filter.mp hc
      have allV : ∀ v ∈ varsOf c, v ∈ V := by
        simpa [List.all_eq_true] using hc'.2
      rw [decide_eq_true_eq, ← denote_congr_vars c fun v hv => agree v (allV v hv)]
      exact sat c hc'.1
    rw [this] at hC
    exact Bool.false_ne_true hC.symm
  · exact Or.inl h0
  · exact Or.inr h1

theorem boolEnumNear_sound {cs : List (ArithExpr F)} {e : ArithExpr F} {w : Var → F}
    (h : boolEnumNear cs e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolEnumNear, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨_, _, h⟩
  · exact boolEnumOn_sound h sat
  · exact boolEnumOn_sound h sat

theorem boolEnumOnUpTo_sound {cs : List (ArithExpr F)} {lim : Nat} {V0 : List Var}
    {e : ArithExpr F} {w : Var → F} (h : boolEnumOnUpTo cs lim V0 e = true)
    (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  change Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1
  simp only [boolEnumOnUpTo, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, inV⟩, cases⟩ := h
  set V := V0.dedup.filter fun v => boolDirect cs (.var v)
  have bits : ∀ v ∈ V, w v = 0 ∨ w v = 1 := by
    intro v hv
    have hb : boolDirect cs (.var v) = true := (List.mem_filter.mp hv).2
    simpa [Scalar.Circuit.ArithExpr.denote] using boolDirect_sound hb sat
  set S := V.filter fun v => decide (w v = 1)
  have agree : ∀ v ∈ V, w v = indicator S v := by
    intro v hv
    simp only [indicator, S, List.mem_filter, decide_eq_true_eq]
    rcases bits v hv with h0 | h1
    · have : ¬ w v = 1 := by rw [h0]; exact zero_ne_one
      simp [h0]
    · simp [hv, h1]
  have hS := cases S (List.mem_sublists.mpr (List.filter_sublist))
  have congrE := denote_congr_vars e fun v hv => agree v (inV v hv)
  rw [congrE]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hS
  rcases hS with (hC | h0) | h1
  · exfalso
    have : (cs.filter fun c => (varsOf c).all (· ∈ V)).all
        (fun c => decide (Scalar.Circuit.ArithExpr.denote (indicator S) c = 0)) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      have hc' := List.mem_filter.mp hc
      have allV : ∀ v ∈ varsOf c, v ∈ V := by
        simpa [List.all_eq_true] using hc'.2
      rw [decide_eq_true_eq, ← denote_congr_vars c fun v hv => agree v (allV v hv)]
      exact sat c hc'.1
    rw [this] at hC
    exact Bool.false_ne_true hC.symm
  · exact Or.inl h0
  · exact Or.inr h1

theorem boolEnumClose_sound {cs : List (ArithExpr F)} {e : ArithExpr F} {w : Var → F}
    (h : boolEnumClose cs e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolEnumClose, Bool.or_eq_true] at h
  rcases h with h | h
  · exact boolEnumOnUpTo_sound h sat
  · exact boolEnumOnUpTo_sound h sat

/-- Every variable of `S` is `0` or `1`, and at most one of them is `1`. -/
def AtMostOne (w : Var → F) (S : List Var) : Prop :=
  (∀ v ∈ S, w v = 0 ∨ w v = 1) ∧ ∀ a ∈ S, ∀ b ∈ S, w a = 1 → w b = 1 → a = b

omit [DecidableEq F] in
theorem AtMostOne.mono {w : Var → F} {S S' : List Var} (h : AtMostOne w S)
    (sub : ∀ v ∈ S', v ∈ S) : AtMostOne w S' :=
  ⟨fun v hv => h.1 v (sub v hv), fun a ha b hb => h.2 a (sub a ha) b (sub b hb)⟩

omit [DecidableEq F] in
theorem sum_eq_zero_of_clear {w : Var → F} {L : List Var}
    (bits : ∀ v ∈ L, w v = 0 ∨ w v = 1) (clear : ∀ v ∈ L, w v ≠ 1) : (L.map w).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact (bits v hv).resolve_right (clear v hv)

omit [DecidableEq F] in
theorem AtMostOne.sum_eq_one {w : Var → F} :
    ∀ {L : List Var}, AtMostOne w L → L.Nodup → ∀ t ∈ L, w t = 1 → (L.map w).sum = 1
  | [], _, _, t, ht, _ => by simp at ht
  | x :: xs, h, nd, t, ht, wt => by
    have tail : AtMostOne w xs := h.mono fun v hv => List.mem_cons_of_mem x hv
    have xNot : x ∉ xs := (List.nodup_cons.mp nd).1
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | ht'
    · have clear : ∀ v ∈ xs, w v ≠ 1 := fun v hv wv =>
        xNot (h.2 v (List.mem_cons_of_mem _ hv) t List.mem_cons_self wv wt ▸ hv)
      rw [sum_eq_zero_of_clear tail.1 clear, wt, add_zero]
    · have wx : w x = 0 := (h.1 x List.mem_cons_self).resolve_right fun wx =>
        xNot (h.2 x List.mem_cons_self t ht wx wt ▸ ht')
      rw [wx, zero_add]
      exact AtMostOne.sum_eq_one tail (List.nodup_cons.mp nd).2 t ht' wt

theorem AtMostOne.sum_bool {w : Var → F} {L : List Var} (h : AtMostOne w L) (nd : L.Nodup) :
    (L.map w).sum = 0 ∨ (L.map w).sum = 1 := by
  by_cases some : ∃ t ∈ L, w t = 1
  · obtain ⟨t, ht, wt⟩ := some
    exact Or.inr (h.sum_eq_one nd t ht wt)
  · simp only [not_exists, not_and] at some
    exact Or.inl (sum_eq_zero_of_clear h.1 some)

theorem atMostOne_of_hierGroup {cs : List (ArithExpr F)} {bound : Nat} {T : List Var}
    {w : Var → F} (small : SmallCast F bound) (h : hierGroup cs bound T = true)
    (sat : Scalar.Circuit.Satisfies cs w) : AtMostOne w T := by
  simp only [hierGroup, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨nodupT, short⟩, bitsT⟩, sumT⟩ := h
  have bits : ∀ j ∈ T, w j = 0 ∨ w j = 1 := fun j hj => by
    simpa [Scalar.Circuit.ArithExpr.denote] using boolDirect_sound (bitsT j hj) sat
  refine ⟨bits, ?_⟩
  have bitsF : ∀ j ∈ T.toFinset, w j = 0 ∨ w j = 1 := fun j hj =>
    bits j (List.mem_toFinset.mp hj)
  have total := boolDirect_sound sumT sat
  rw [sumExpr_denote, ← List.sum_toFinset _ nodupT, finset_sum_bits bitsF] at total
  have kle : (T.toFinset.filter fun j => w j = 1).card ≤ T.length :=
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le T)
  have kOne : (T.toFinset.filter fun j => w j = 1).card ≤ 1 := by
    generalize (T.toFinset.filter fun j => w j = 1).card = k at total kle
    rcases total with t | t
    · have := small k (by omega) t; omega
    · by_contra big
      have : ((k - 1 : Nat) : F) = 0 := by
        rw [Nat.cast_sub (by omega), t]; simp
      have := small (k - 1) (by omega) this
      omega
  intro a ha b hb wa wb
  exact Finset.card_le_one.mp kOne a (by simp [ha, wa]) b (by simp [hb, wb])

theorem hierRefine_sound {cs : List (ArithExpr F)} {bound : Nat} {I S S' : List Var}
    {x y : ArithExpr F} {w : Var → F} (small : SmallCast F bound)
    (sat : Scalar.Circuit.Satisfies cs w) (amo : AtMostOne w S)
    (h : hierRefine cs bound I S x y = some S')
    (zero : Scalar.Circuit.ArithExpr.denote w x * Scalar.Circuit.ArithExpr.denote w y = 0) :
    AtMostOne w S' := by
  unfold hierRefine at h
  cases hT : addVars x with
  | none => simp [hT] at h
  | some T =>
    simp only [hT] at h
    split at h
    · rename_i cond
      cases h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at cond
      obtain ⟨⟨⟨_, Usub⟩, ident⟩, grp⟩ := cond
      have amoT := atMostOne_of_hierGroup small grp sat
      have nodupT : T.Nodup := by
        simp only [hierGroup, Bool.and_eq_true, decide_eq_true_eq] at grp
        exact grp.1.1.1
      set U := (varsOf y).dedup.filter (· ∉ T)
      have hx : Scalar.Circuit.ArithExpr.denote w x = (T.map w).sum := addVars_denote hT
      have hy : Scalar.Circuit.ArithExpr.denote w y = (U.map w).sum - (T.map w).sum := by
        have := Poly.Identical.denote (a := w) ident
        rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
        rw [this]
        have hU : Scalar.Circuit.ArithExpr.denote w (sumExpr U) = (U.map w).sum :=
          sumExpr_denote w U
        have hT' : Scalar.Circuit.ArithExpr.denote w (sumExpr T) = (T.map w).sum :=
          sumExpr_denote w T
        simp only [Scalar.Circuit.ArithExpr.denote]
        rw [hU, hT']
      have key : ∀ b ∈ T, w b = 1 → ∀ a ∈ S, w a = 1 → a ∈ U := by
        intro b hb wb a ha wa
        have sT := amoT.sum_eq_one nodupT b hb wb
        rw [hx, hy, sT, one_mul] at zero
        have sU : (U.map w).sum = 1 := sub_eq_zero.mp zero
        by_contra aU
        apply (one_ne_zero : (1 : F) ≠ 0)
        rw [← sU]
        apply sum_eq_zero_of_clear (fun v hv => amo.1 v (Usub v hv))
        intro u hu wu
        exact aU (amo.2 a ha u (Usub u hu) wa wu ▸ hu)
      refine ⟨fun v hv => ?_, fun a ha b hb wa wb => ?_⟩
      · rcases List.mem_append.mp hv with hv | hv
        · exact amo.1 v (List.mem_filter.mp hv).1
        · exact amoT.1 v hv
      · rcases List.mem_append.mp ha with ha | ha <;>
          rcases List.mem_append.mp hb with hb | hb
        · exact amo.2 a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 wa wb
        · have aS := List.mem_filter.mp ha
          exact absurd (key b hb wb a aS.1 wa) (by simpa using aS.2)
        · have bS := List.mem_filter.mp hb
          exact absurd (key a ha wa b bS.1 wb) (by simpa using bS.2)
        · exact amoT.2 a ha b hb wa wb
    · cases h

theorem hierAt_sound {cs : List (ArithExpr F)} {bound : Nat} {I S S' : List Var}
    {c : ArithExpr F} {w : Var → F} (small : SmallCast F bound)
    (sat : Scalar.Circuit.Satisfies cs w) (amo : AtMostOne w S)
    (h : hierAt cs bound I S c = some S') (zero : Scalar.Circuit.ArithExpr.denote w c = 0) :
    AtMostOne w S' := by
  cases c with
  | mul x y =>
    simp only [Scalar.Circuit.ArithExpr.denote] at zero
    simp only [hierAt] at h
    split at h
    · rename_i hr
      cases h
      exact hierRefine_sound small sat amo hr zero
    · exact hierRefine_sound small sat amo h (by rw [mul_comm]; exact zero)
  | _ => simp [hierAt] at h

theorem hierStep_sound {cs : List (ArithExpr F)} {bound : Nat} {I : List Var} {w : Var → F}
    (small : SmallCast F bound) (sat : Scalar.Circuit.Satisfies cs w) :
    ∀ {ds : List (ArithExpr F)} {S S' : List Var}, (∀ c ∈ ds, c ∈ cs) → AtMostOne w S →
      hierStep cs bound I S ds = some S' → AtMostOne w S'
  | [], _, _, _, _, h => by simp [hierStep] at h
  | c :: ds, S, S', sub, amo, h => by
    simp only [hierStep] at h
    split at h
    · rename_i hr
      cases h
      exact hierAt_sound small sat amo hr (sat c (sub c List.mem_cons_self))
    · exact hierStep_sound small sat (fun d hd => sub d (List.mem_cons_of_mem _ hd)) amo h

theorem hierSat_sound {cs : List (ArithExpr F)} {bound : Nat} {I : List Var} {w : Var → F}
    (small : SmallCast F bound) (sat : Scalar.Circuit.Satisfies cs w) :
    ∀ (fuel : Nat) {S : List Var}, AtMostOne w S → AtMostOne w (hierSat cs bound I fuel S)
  | 0, _, amo => amo
  | fuel + 1, S, amo => by
    simp only [hierSat]
    split
    · exact amo
    · split
      · rename_i hs
        exact hierSat_sound small sat fuel (hierStep_sound small sat (fun _ h => h) amo hs)
      · exact amo

theorem hierSplitAt_sound {cs : List (ArithExpr F)} {bound : Nat} {S : List Var}
    {e c : ArithExpr F} {w : Var → F} (small : SmallCast F bound)
    (sat : Scalar.Circuit.Satisfies cs w) (amo : AtMostOne w S)
    (h : hierSplitAt cs bound S e c = true) (zero : Scalar.Circuit.ArithExpr.denote w c = 0) :
    Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1 := by
  cases c with
  | mul x y =>
    simp only [hierSplitAt] at h
    cases hT : addVars x with
    | none => simp [hT] at h
    | some T =>
      simp only [hT, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨⟨⟨Usub, shape⟩, ident⟩, grp⟩ := h
      set U := (varsOf y).dedup.filter (· ∉ T)
      have amoT := atMostOne_of_hierGroup small grp sat
      have nodupT : T.Nodup := by
        simp only [hierGroup, Bool.and_eq_true, decide_eq_true_eq] at grp
        exact grp.1.1.1
      have amoU : AtMostOne w U := amo.mono Usub
      have nodupU : U.Nodup := (List.nodup_dedup _).filter _
      have hU : Scalar.Circuit.ArithExpr.denote w (sumExpr U) = (U.map w).sum :=
        sumExpr_denote w U
      have hT' : Scalar.Circuit.ArithExpr.denote w (sumExpr T) = (T.map w).sum :=
        sumExpr_denote w T
      have hx : Scalar.Circuit.ArithExpr.denote w x = (T.map w).sum := addVars_denote hT
      have hy := Poly.Identical.denote (a := w) ident
      rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at hy
      simp only [Scalar.Circuit.ArithExpr.denote] at zero hy
      rw [hU, hT'] at hy
      rw [hx, hy] at zero
      have d01 : (U.map w).sum - (T.map w).sum = 0 ∨ (U.map w).sum - (T.map w).sum = 1 := by
        rcases amoT.sum_bool nodupT with t | t
        · rw [t, sub_zero]; exact amoU.sum_bool nodupU
        · rw [t, one_mul] at zero; rw [t]; exact Or.inl zero
      rcases shape with same | compl
      · have := Poly.Identical.denote (a := w) same
        rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
        simp only [Scalar.Circuit.ArithExpr.denote] at this
        rw [this, hU, hT']; exact d01
      · have := Poly.Identical.denote (a := w) compl
        rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
        simp only [Scalar.Circuit.ArithExpr.denote] at this
        rw [this, hU, hT']
        rcases d01 with b | b <;> simp [b]
  | _ => simp [hierSplitAt] at h

theorem boolHierOn_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F}
    {w : Var → F} (small : SmallCast F bound) (h : boolHierOn cs bound e = true)
    (sat : Scalar.Circuit.Satisfies cs w) :
    Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1 := by
  simp only [boolHierOn, hierCover, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, c, _, grp, cover⟩ := h
  have amoJ := atMostOne_of_hierGroup small grp sat
  have amoS := hierSat_sound small sat cs.length (I := (varsOf e).dedup) amoJ
  rcases cover with ⟨shape, cover⟩ | ⟨d, hd, split⟩
  · have amoI : AtMostOne w (varsOf e).dedup := amoS.mono cover
    have s01 := amoI.sum_bool (List.nodup_dedup _)
    have hs : Scalar.Circuit.ArithExpr.denote w (sumExpr (varsOf e).dedup) =
        ((varsOf e).dedup.map w).sum := sumExpr_denote w _
    rcases shape with same | compl
    · have := Poly.Identical.denote (a := w) same
      rw [Poly.denote_ofExpr, Poly.denote_ofExpr, hs] at this
      rw [this]; exact s01
    · have := Poly.Identical.denote (a := w) compl
      rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at this
      rw [this]
      simp only [Scalar.Circuit.ArithExpr.denote]
      rw [hs]
      rcases s01 with b | b <;> simp [b]
  · exact hierSplitAt_sound small sat amoS split (sat d hd)

theorem hierZeroAt_sound {cs : List (ArithExpr F)} {bound : Nat} {E : List Var}
    {c : ArithExpr F} {v : Var} {w : Var → F} (small : SmallCast F bound)
    (sat : Scalar.Circuit.Satisfies cs w) (hv : v ∈ hierZeroAt cs bound E c)
    (zero : Scalar.Circuit.ArithExpr.denote w c = 0) : w v = 0 := by
  cases c with
  | mul x y =>
    simp only [hierZeroAt] at hv
    cases hT : addVars x with
    | none => simp [hT] at hv
    | some T =>
      simp only [hT] at hv
      split at hv
      · rename_i cond
        simp only [Bool.and_eq_true] at cond
        obtain ⟨⟨_, ident⟩, grp⟩ := cond
        have amoT := atMostOne_of_hierGroup small grp sat
        have nodupT : T.Nodup := by
          simp only [hierGroup, Bool.and_eq_true, decide_eq_true_eq] at grp
          exact grp.1.1.1
        have hx : Scalar.Circuit.ArithExpr.denote w x = (T.map w).sum := addVars_denote hT
        have hs : Scalar.Circuit.ArithExpr.denote w (sumExpr T) = (T.map w).sum :=
          sumExpr_denote w T
        have hy := Poly.Identical.denote (a := w) ident
        rw [Poly.denote_ofExpr, Poly.denote_ofExpr] at hy
        simp only [Scalar.Circuit.ArithExpr.denote] at zero hy
        rw [hs] at hy
        rw [hx, hy, zero_sub, mul_neg, neg_eq_zero, mul_self_eq_zero] at zero
        refine (amoT.1 v hv).resolve_right fun wv => ?_
        rw [amoT.sum_eq_one nodupT v hv wv] at zero
        exact one_ne_zero zero
      · simp at hv
  | _ => simp [hierZeroAt] at hv

theorem zeroSubst_denote {w : Var → F} {Z : List Var} (zero : ∀ z ∈ Z, w z = 0)
    (e : ArithExpr F) :
    Scalar.Circuit.ArithExpr.denote w (zeroSubst Z e) = Scalar.Circuit.ArithExpr.denote w e := by
  induction Z with
  | nil => rfl
  | cons z Z ih =>
    have step : Scalar.Circuit.ArithExpr.denote w (substVar z 0 (zeroSubst Z e)) =
        Scalar.Circuit.ArithExpr.denote w (zeroSubst Z e) :=
      substVar_denote z 0 w (zero z List.mem_cons_self) _
    exact step.trans (ih fun u hu => zero u (List.mem_cons_of_mem _ hu))

theorem boolHier_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F} {w : Var → F}
    (small : SmallCast F bound) (h : boolHier cs bound e = true)
    (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  change Scalar.Circuit.ArithExpr.denote w e = 0 ∨ Scalar.Circuit.ArithExpr.denote w e = 1
  have zero : ∀ z ∈ cs.flatMap (hierZeroAt cs bound (varsOf e).dedup), w z = 0 := by
    intro z hz
    obtain ⟨c, hc, hz⟩ := List.mem_flatMap.mp hz
    exact hierZeroAt_sound small sat hz (sat c hc)
  rw [← zeroSubst_denote zero e]
  exact boolHierOn_sound small h sat

theorem boolAny_sound {cs : List (ArithExpr F)} {bound : Nat} {e : ArithExpr F} {w : Var → F}
    (small : SmallCast F bound) (h : boolAny cs bound e = true) (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolAny, Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact boolCert_sound sat h
  · exact boolSum_sound small h sat
  · exact boolLinear_sound small h sat
  · exact boolEnum_sound h sat
  · exact boolEnumNear_sound h sat
  · exact boolHier_sound small h sat
  · exact boolEnumClose_sound h sat

theorem boolCertAt_sound {cs : List (ArithExpr F)} {bound : Nat} {sel : Var} {e : ArithExpr F}
    {w : Var → F} (small : SmallCast F bound) (h : boolCertAt cs bound sel e = true)
    (sat : Scalar.Circuit.Satisfies cs w) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [boolCertAt, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨⟨c, hc, silent⟩, h⟩
  · exact boolAny_sound small h sat
  · by_cases on : w sel = 1
    · rw [← substVar_denote sel 1 w on e]
      exact boolAny_sound small h sat
    · left
      have := Poly.Identical.denote w silent
      rw [Poly.denote_ofExpr, Poly.denote_ofExpr, sat c hc] at this
      simp only [Scalar.Circuit.ArithExpr.denote] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr (Ne.symm on))

/-- `checkEnables` discharges `Boolean` on every row satisfying the activated
chip's constraints. -/
theorem boolean_of_checkEnables {bound : Nat} (small : SmallCast F bound) {c : Chip F}
    (ok : checkEnables bound c = true) {w : Var → F}
    (sat : Scalar.Circuit.Satisfies (Activation.compile c).constraints w) : Boolean c w := by
  simp only [checkEnables, Bool.and_eq_true, List.all_eq_true] at ok
  exact ⟨fun s hs => boolCertAt_sound small (ok.1 s hs) sat,
    fun m hm => boolCertAt_sound small (ok.2 m hm) sat⟩

/-! ## Fast, complete exporter enable checker

Checks booleanity directly on the unactivated chip `c`, before
`Activation.compile` threads the row selector through every constant-bearing
constraint. On inactive rows (`w c.numVars = 0`), `Activation.compile`'s silence
guards force every send and memory enable to `0`; on active rows (`w c.numVars = 1`),
every activated constraint and enable evaluates identically to `c`'s own.

The checker extracts directly boolean variables from degree-≤-2 univariate
constraints, reads forced zeros (including `S·(S + 1) = 0`) and pairwise
exclusions from uniform affine linear/product constraints, handles arbitrary-size
mutually exclusive affine sums directly, and falls back to fuel-bounded,
early-pruned branch-and-bound search over closed boolean neighborhoods. -/

section FastEnables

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

theorem extractQuad_denote {v : Var} :
    ∀ {p : Poly F} {c0 c1 c2 : F},
      extractQuad v p = some (c0, c1, c2) →
      ∀ w : Var → F, p.denote w = c0 + c1 * w v + c2 * (w v * w v)
  | [], c0, c1, c2, h, w => by
      simp only [extractQuad, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Poly.denote]
  | (m, k) :: rest, c0, c1, c2, h, w => by
      simp only [extractQuad, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r0, r1, r2⟩, hr, hstep⟩ := h
      have ih := extractQuad_denote hr w
      rw [Poly.denote_cons, ih]
      by_cases hm0 : m == []
      · simp only [hm0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl, rfl⟩ := hstep
        have hm : m = [] := beq_iff_eq.mp hm0
        subst hm
        simp only [Mono.eval_nil, mul_one]
        ring
      · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hm1 : m == [v]
        · simp only [hm1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          have hm : m = [v] := beq_iff_eq.mp hm1
          subst hm
          simp only [Mono.eval_cons, Mono.eval_nil, mul_one]
          ring
        · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hm2 : m == [v, v]
          · simp only [hm2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl, rfl⟩ := hstep
            have hm : m = [v, v] := beq_iff_eq.mp hm2
            subst hm
            simp only [Mono.eval_cons, Mono.eval_nil, mul_one]
            ring
          · simp only [hm2, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hstep

/-- Whether `c0 + c1·x + c2·x² = 0` forces `x ∈ {0, 1}` (or is unsatisfiable). -/
def forcesBoolQuad (c0 c1 c2 : F) : Bool :=
  if c2 != 0 then c0 == 0 && c2 + c1 == 0
  else if c1 != 0 then c0 == 0 || c1 + c0 == 0
  else c0 != 0

theorem forcesBoolQuad_sound {c0 c1 c2 x : F}
    (hf : forcesBoolQuad c0 c1 c2 = true) (hz : c0 + c1 * x + c2 * (x * x) = 0) :
    x = 0 ∨ x = 1 := by
  unfold forcesBoolQuad at hf
  by_cases h2 : c2 = 0
  · subst h2
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hf hz
    by_cases h1 : c1 = 0
    · subst h1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        zero_mul, add_zero] at hf hz
      exact False.elim (hf hz)
    · have h1b : (c1 != 0) = true := bne_iff_ne.mpr h1
      simp only [h1b, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with rfl | hsum
      · rw [zero_add] at hz
        exact Or.inl ((mul_eq_zero.mp hz).resolve_left h1)
      · have h0 : c0 = -c1 := eq_neg_of_add_eq_zero_right hsum
        rw [h0] at hz
        have : c1 * (x - 1) = 0 := by linear_combination hz
        exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1))
  · have h2b : (c2 != 0) = true := bne_iff_ne.mpr h2
    simp only [h2b, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨rfl, hsum⟩ := hf
    have h1 : c1 = -c2 := eq_neg_of_add_eq_zero_right hsum
    rw [h1] at hz
    have : c2 * (x * (x - 1)) = 0 := by linear_combination hz
    have hprod := (mul_eq_zero.mp this).resolve_left h2
    rcases mul_eq_zero.mp hprod with hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr (sub_eq_zero.mp hx1)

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

theorem univarBoolVar_sound {c : ArithExpr F} {v : Var} {w : Var → F}
    (h : univarBoolVar c = some v) (hc : c.denote w = 0) :
    w v = 0 ∨ w v = 1 := by
  unfold univarBoolVar at h
  cases hd : singleVar? c with
  | none => simp [hd] at h
  | some u =>
    simp only [hd] at h
    split at h
    · cases hq : extractQuad u (Poly.norm (Poly.ofExpr c)) with
      | none => simp [hq] at h
      | some triple =>
        rcases triple with ⟨c0, c1, c2⟩
        simp only [hq] at h
        split at h
        · rename_i hf
          simp only [Option.some.injEq] at h
          subst h
          have hden := extractQuad_denote hq w
          rw [Poly.denote_norm, Poly.denote_ofExpr] at hden
          change c.denote w = _ at hden
          rw [hc] at hden
          exact forcesBoolQuad_sound hf hden.symm
        · cases h
    · cases h

/-- Denotation of an affine form `(terms, const)`. -/
def affineDenote (w : Var → F) (a : List (Var × F) × F) : F :=
  (a.1.map fun t => t.2 * w t.1).sum + a.2

/-- Negate all term coefficients of an affine term list. -/
def negTerms (ts : List (Var × F)) : List (Var × F) :=
  ts.map fun t => (t.1, -t.2)

omit [DecidableEq F] in
theorem negTerms_sum (w : Var → F) : ∀ ts : List (Var × F),
    ((negTerms ts).map fun t => t.2 * w t.1).sum = -(ts.map fun t => t.2 * w t.1).sum
  | [] => by simp [negTerms]
  | (_, _) :: rest => by
      have ih := negTerms_sum w rest
      unfold negTerms at ih ⊢
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- Scale all coefficients and the constant term of an affine form by `s`. -/
def scaleAffine (s : F) (a : List (Var × F) × F) : List (Var × F) × F :=
  (a.1.map fun t => (t.1, s * t.2), s * a.2)

omit [DecidableEq F] in
theorem scaleAffine_denote (w : Var → F) (s : F) (a : List (Var × F) × F) :
    affineDenote w (scaleAffine s a) = s * affineDenote w a := by
  unfold affineDenote scaleAffine
  suffices ∀ ts : List (Var × F),
      ((ts.map fun t => (t.1, s * t.2)).map fun t => t.2 * w t.1).sum =
        s * (ts.map fun t => t.2 * w t.1).sum by
    rw [this a.1]; ring
  intro ts
  induction ts with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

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

omit [DecidableEq F] in
private theorem splitTerms_sum (w : Var → F) : ∀ zs : List (Var × F),
    ((splitTerms zs).1.map fun t => t.2 * w t.1).sum +
      ((splitTerms zs).2.map fun t => t.2 * w t.1).sum =
    (zs.map fun t => t.2 * w t.1).sum
  | [] => by simp [splitTerms]
  | [_] => by simp [splitTerms]
  | _ :: _ :: rest => by
      have ih := splitTerms_sum w rest
      simp only [splitTerms, List.map_cons, List.sum_cons]
      linear_combination ih

private def mergeTerms : List (Var × F) → List (Var × F) → List (Var × F)
  | [], ys => ys
  | xs, [] => xs
  | (v1, k1) :: xs, (v2, k2) :: ys =>
      if v1 ≤ v2 then (v1, k1) :: mergeTerms xs ((v2, k2) :: ys)
      else (v2, k2) :: mergeTerms ((v1, k1) :: xs) ys

omit [DecidableEq F] in
private theorem mergeTerms_sum (w : Var → F) : ∀ xs ys : List (Var × F),
    ((mergeTerms xs ys).map fun t => t.2 * w t.1).sum =
      (xs.map fun t => t.2 * w t.1).sum + (ys.map fun t => t.2 * w t.1).sum
  | [], ys => by simp [mergeTerms]
  | _ :: _, [] => by simp [mergeTerms]
  | (v1, k1) :: xs, (v2, k2) :: ys => by
      unfold mergeTerms
      split
      · simp only [List.map_cons, List.sum_cons, mergeTerms_sum w xs ((v2, k2) :: ys)]
        ring
      · simp only [List.map_cons, List.sum_cons, mergeTerms_sum w ((v1, k1) :: xs) ys]
        ring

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

omit [DecidableEq F] in
private theorem mergeSortTerms_sum (w : Var → F) : ∀ zs : List (Var × F),
    ((mergeSortTerms zs).map fun t => t.2 * w t.1).sum =
      (zs.map fun t => t.2 * w t.1).sum
  | [] => by simp [mergeSortTerms]
  | [_] => by simp [mergeSortTerms]
  | x :: y :: rest => by
      have hlen := splitTerms_lengths rest
      have hsp := splitTerms_sum w rest
      unfold mergeSortTerms
      simp only [mergeTerms_sum]
      rw [mergeSortTerms_sum w (x :: (splitTerms rest).1),
          mergeSortTerms_sum w (y :: (splitTerms rest).2)]
      simp only [List.map_cons, List.sum_cons]
      linear_combination hsp
termination_by zs => zs.length
decreasing_by
  all_goals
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

private theorem coalesceTerms_sum (w : Var → F) : ∀ zs : List (Var × F),
    ((coalesceTerms zs).map fun t => t.2 * w t.1).sum =
      (zs.map fun t => t.2 * w t.1).sum
  | [] => by simp [coalesceTerms]
  | [(_, _)] => by
      unfold coalesceTerms
      split
      · rename_i hk; subst hk; simp
      · rfl
  | (v1, k1) :: (v2, k2) :: rest => by
      unfold coalesceTerms
      split
      · rename_i heq; subst heq
        rw [coalesceTerms_sum w ((v1, k1 + k2) :: rest)]
        simp only [List.map_cons, List.sum_cons]
        ring
      · split
        · rename_i hk; subst hk
          rw [coalesceTerms_sum w ((v2, k2) :: rest)]
          simp only [List.map_cons, List.sum_cons, zero_mul, zero_add]
        · simp only [List.map_cons, List.sum_cons, coalesceTerms_sum w ((v2, k2) :: rest)]
termination_by zs => zs.length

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

theorem normalizeTerms_sum (w : Var → F) (ts : List (Var × F)) :
    ((normalizeTerms ts).map fun t => t.2 * w t.1).sum =
      (ts.map fun t => t.2 * w t.1).sum := by
  unfold normalizeTerms
  split
  · rfl
  · dsimp only
    split
    · rw [List.map_reverse, List.sum_reverse]
    · rw [coalesceTerms_sum, mergeSortTerms_sum]

private def constVal? : ArithExpr F → Option F
  | .const c => some c
  | _ => none

omit [DecidableEq F] in
private theorem constVal?_denote (w : Var → F) :
    ∀ {e : ArithExpr F} {c : F}, constVal? e = some c → e.denote w = c
  | .const _, _, h => by simp only [constVal?, Option.some.injEq] at h; subst h; rfl
  | .var _, _, h => by cases h
  | .add _ _, _, h => by cases h
  | .sub _ _, _, h => by cases h
  | .mul _ _, _, h => by cases h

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

theorem collectAffineTerms_denote (w : Var → F) :
    ∀ {e : ArithExpr F} {scale : F} {ts : List (Var × F)} {k : F} {res : List (Var × F) × F},
      collectAffineTerms scale e ts k = some res →
      affineDenote w res = scale * e.denote w + affineDenote w (ts, k)
  | .const c, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.some.injEq] at h
      subst h
      simp only [affineDenote, Scalar.Circuit.ArithExpr.denote]
      ring
  | .var v, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.some.injEq] at h
      subst h
      split
      · rename_i hs; subst hs
        simp only [affineDenote, Scalar.Circuit.ArithExpr.denote, zero_mul, zero_add]
      · simp only [affineDenote, Scalar.Circuit.ArithExpr.denote, List.map_cons, List.sum_cons]
        ring
  | .add x y, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ts1, k1⟩, hx, hy⟩ := h
      rw [collectAffineTerms_denote w hy, collectAffineTerms_denote w hx]
      simp only [Scalar.Circuit.ArithExpr.denote]
      ring
  | .sub x y, scale, ts, k, res, h => by
      simp only [collectAffineTerms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ts1, k1⟩, hx, hy⟩ := h
      rw [collectAffineTerms_denote w hy, collectAffineTerms_denote w hx]
      simp only [Scalar.Circuit.ArithExpr.denote]
      ring
  | .mul x y, scale, ts, k, res, h => by
      unfold collectAffineTerms at h
      cases hcx : constVal? x with
      | some c =>
        simp only [hcx] at h
        have hxden : x.denote w = c := constVal?_denote w hcx
        rw [collectAffineTerms_denote w h]
        change scale * c * y.denote w + affineDenote w (ts, k) =
          scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
        rw [hxden]
        ring
      | none =>
        cases hcy : constVal? y with
        | some c =>
          simp only [hcx, hcy] at h
          have hyden : y.denote w = c := constVal?_denote w hcy
          rw [collectAffineTerms_denote w h]
          change scale * c * x.denote w + affineDenote w (ts, k) =
            scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
          rw [hyden]
          ring
        | none =>
          simp only [hcx, hcy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨tx, cx⟩, hx, hstep⟩ := h
          have hdx := collectAffineTerms_denote w hx
          simp only [affineDenote, List.map_nil, List.sum_nil, zero_add, one_mul, add_zero] at hdx
          split at hstep
          · rename_i hempty
            have hnil : normalizeTerms tx = [] := List.isEmpty_iff.mp hempty
            have htx0 : (tx.map fun t => t.2 * w t.1).sum = 0 := by
              rw [← normalizeTerms_sum w tx, hnil]; rfl
            have hxeq : x.denote w = cx := hdx.symm.trans (by rw [htx0, zero_add])
            rw [collectAffineTerms_denote w hstep]
            change scale * cx * y.denote w + affineDenote w (ts, k) =
              scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
            rw [hxeq]
            ring
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
            obtain ⟨⟨ty, cy⟩, hy, hstep2⟩ := hstep
            have hdy := collectAffineTerms_denote w hy
            simp only [affineDenote, List.map_nil, List.sum_nil, zero_add, one_mul, add_zero] at hdy
            split at hstep2
            · rename_i hempty
              have hnil : normalizeTerms ty = [] := List.isEmpty_iff.mp hempty
              have hty0 : (ty.map fun t => t.2 * w t.1).sum = 0 := by
                rw [← normalizeTerms_sum w ty, hnil]; rfl
              have hyeq : y.denote w = cy := hdy.symm.trans (by rw [hty0, zero_add])
              rw [collectAffineTerms_denote w hstep2]
              change scale * cy * x.denote w + affineDenote w (ts, k) =
                scale * (x.denote w * y.denote w) + affineDenote w (ts, k)
              rw [hyeq]
              ring
            · cases hstep2

/-- Extract the canonical sorted affine form of `e` in `O(|e| log |e|)` if `e` is affine. -/
def affineOf (e : ArithExpr F) : Option (List (Var × F) × F) :=
  match collectAffineTerms 1 e [] 0 with
  | some (ts, k) => some (normalizeTerms ts, k)
  | none => none

theorem affineOf_denote (w : Var → F) {e : ArithExpr F} {a : List (Var × F) × F}
    (h : affineOf e = some a) : e.denote w = affineDenote w a := by
  unfold affineOf at h
  cases hc : collectAffineTerms 1 e [] 0 with
  | none => simp [hc] at h
  | some pair =>
      rcases pair with ⟨ts, k⟩
      simp only [hc, Option.some.injEq] at h
      subst h
      have hden := collectAffineTerms_denote w hc
      simp only [affineDenote, normalizeTerms_sum, List.map_nil, List.sum_nil,
        zero_add, one_mul, add_zero] at hden ⊢
      exact hden.symm

/-- Check whether a list of variables is strictly ascending (hence duplicate-free). -/
def isStrictAsc : List Var → Bool
  | [] | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictAsc (y :: rest)

theorem isStrictAsc_gt_all {x : Var} :
    ∀ {xs : List Var}, isStrictAsc (x :: xs) = true → ∀ y ∈ xs, x < y
  | [], _, _, hy => by cases hy
  | z :: rest, h, y, hy => by
      simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1
      · exact Nat.lt_trans h.1 (isStrictAsc_gt_all h.2 y hy')

theorem isStrictAsc_nodup : ∀ {xs : List Var}, isStrictAsc xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, h => by
      have hgt := isStrictAsc_gt_all h
      simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (hgt x hx), isStrictAsc_nodup h.2⟩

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

theorem uniformOf_sound {a : List (Var × F) × F} {vs : List Var} {r : F}
    (h : uniformOf a = some (vs, r)) :
    vs.Nodup ∧ ∀ w : Var → F, affineDenote w a = 0 → (vs.map w).sum = r := by
  unfold uniformOf at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k⟩
    simp only [ha] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hk, hall⟩, hasc⟩ := hcond
      refine ⟨isStrictAsc_nodup hasc, fun w hzero => ?_⟩
      unfold affineDenote at hzero
      rw [ha] at hzero
      have hfactor : ∀ ts : List (Var × F), (∀ t ∈ ts, t.2 = k) →
          (ts.map fun t => t.2 * w t.1).sum = k * ((ts.map Prod.fst).map w).sum := by
        intro ts hts
        induction ts with
        | nil => simp
        | cons t tl ih =>
            have htk : t.2 = k := hts t (List.mem_cons_self ..)
            have htl := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons, htk, htl, mul_add]
      have hsum := hfactor ((v0, k) :: rest) fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht'
        · rfl
        · exact hall t ht'
      rw [hsum] at hzero
      have hmul : k * (((v0, k) :: rest).map Prod.fst |>.map w).sum = -a.2 :=
        eq_neg_of_add_eq_zero_left hzero
      have := congrArg (· * k⁻¹) hmul
      rw [mul_comm k, mul_assoc, mul_inv_cancel₀ hk, mul_one] at this
      exact this
    · cases h

/-- Strip leading negations and nonzero constant factors without changing the zero set. -/
def peelScale : ArithExpr F → ArithExpr F
  | .sub (.const c) x => if c == 0 then peelScale x else .sub (.const c) x
  | .mul (.const k) x => if k != 0 then peelScale x else .mul (.const k) x
  | .mul x (.const k) => if k != 0 then peelScale x else .mul x (.const k)
  | e => e

theorem peelScale_zero_iff (w : Var → F) :
    ∀ e : ArithExpr F, (peelScale e).denote w = 0 → e.denote w = 0
  | .const _ => id
  | .var _ => id
  | .add _ _ => id
  | .sub (.const c) x => by
      unfold peelScale
      split
      · rename_i hc
        have hc0 : c = 0 := beq_iff_eq.mp hc
        intro h
        have hx := peelScale_zero_iff w x h
        simp [Scalar.Circuit.ArithExpr.denote, hc0, hx]
      · exact id
  | .sub (.var _) _ => id
  | .sub (.add _ _) _ => id
  | .sub (.sub _ _) _ => id
  | .sub (.mul _ _) _ => id
  | .mul (.const k) x => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w x h
        simp [Scalar.Circuit.ArithExpr.denote, hx]
      · exact id
  | .mul (.var v) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.var v) h
        simp [Scalar.Circuit.ArithExpr.denote] at hx ⊢
        simp [hx]
      · exact id
  | .mul (.add a b) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.add a b) h
        change ArithExpr.denote w (.add a b) * k = 0
        rw [hx, zero_mul]
      · exact id
  | .mul (.sub a b) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.sub a b) h
        change ArithExpr.denote w (.sub a b) * k = 0
        rw [hx, zero_mul]
      · exact id
  | .mul (.mul a b) (.const k) => by
      unfold peelScale
      split
      · intro h
        have hx := peelScale_zero_iff w (.mul a b) h
        change ArithExpr.denote w (.mul a b) * k = 0
        rw [hx, zero_mul]
      · exact id
  | .mul (.var _) (.var _) => id
  | .mul (.var _) (.add _ _) => id
  | .mul (.var _) (.sub _ _) => id
  | .mul (.var _) (.mul _ _) => id
  | .mul (.add _ _) (.var _) => id
  | .mul (.add _ _) (.add _ _) => id
  | .mul (.add _ _) (.sub _ _) => id
  | .mul (.add _ _) (.mul _ _) => id
  | .mul (.sub _ _) (.var _) => id
  | .mul (.sub _ _) (.add _ _) => id
  | .mul (.sub _ _) (.sub _ _) => id
  | .mul (.sub _ _) (.mul _ _) => id
  | .mul (.mul _ _) (.var _) => id
  | .mul (.mul _ _) (.add _ _) => id
  | .mul (.mul _ _) (.sub _ _) => id
  | .mul (.mul _ _) (.mul _ _) => id

theorem peelScale_of_zero (w : Var → F) :
    ∀ e : ArithExpr F, e.denote w = 0 → (peelScale e).denote w = 0
  | .const _ => id
  | .var _ => id
  | .add _ _ => id
  | .sub (.const c) x => by
      unfold peelScale
      split
      · rename_i hc
        have hc0 : c = 0 := beq_iff_eq.mp hc
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote, hc0, zero_sub, neg_eq_zero] at h
        exact peelScale_of_zero w x h
      · exact id
  | .sub (.var _) _ => id
  | .sub (.add _ _) _ => id
  | .sub (.sub _ _) _ => id
  | .sub (.mul _ _) _ => id
  | .mul (.const k) x => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w x ((mul_eq_zero.mp h).resolve_left hk0)
      · exact id
  | .mul (.var v) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.var v) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.add a b) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.add a b) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.sub a b) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.sub a b) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.mul a b) (.const k) => by
      unfold peelScale
      split
      · rename_i hk
        have hk0 : k ≠ 0 := bne_iff_ne.mp hk
        intro h
        simp only [Scalar.Circuit.ArithExpr.denote] at h
        exact peelScale_of_zero w (.mul a b) ((mul_eq_zero.mp h).resolve_right hk0)
      · exact id
  | .mul (.var _) (.var _) => id
  | .mul (.var _) (.add _ _) => id
  | .mul (.var _) (.sub _ _) => id
  | .mul (.var _) (.mul _ _) => id
  | .mul (.add _ _) (.var _) => id
  | .mul (.add _ _) (.add _ _) => id
  | .mul (.add _ _) (.sub _ _) => id
  | .mul (.add _ _) (.mul _ _) => id
  | .mul (.sub _ _) (.var _) => id
  | .mul (.sub _ _) (.add _ _) => id
  | .mul (.sub _ _) (.sub _ _) => id
  | .mul (.sub _ _) (.mul _ _) => id
  | .mul (.mul _ _) (.var _) => id
  | .mul (.mul _ _) (.add _ _) => id
  | .mul (.mul _ _) (.sub _ _) => id
  | .mul (.mul _ _) (.mul _ _) => id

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

private theorem sum_partition_pm {k0 : F} (hneq : k0 ≠ -k0) (w : Var → F) :
    ∀ ts : List (Var × F), (∀ t ∈ ts, t.2 = k0 ∨ t.2 = -k0) →
      (ts.map fun t => t.2 * w t.1).sum =
        k0 * (((ts.filter fun t => t.2 == k0).map Prod.fst).map w).sum -
        k0 * (((ts.filter fun t => t.2 == -k0).map Prod.fst).map w).sum
  | [], _ => by simp
  | (v, k) :: rest, hall => by
      have ih := sum_partition_pm hneq w rest (fun t ht => hall t (List.mem_cons_of_mem _ ht))
      rcases hall (v, k) (List.mem_cons_self ..) with hk | hk
      · dsimp only at hk; rw [hk]
        have h2 : (k0 == -k0) = false := by cases h : (k0 == -k0) <;> simp_all
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, h2, Bool.false_eq_true,
          List.map_cons, List.sum_cons, ih]
        ring
      · dsimp only at hk; rw [hk]
        have h1 : (-k0 == k0) = false := by cases h : (-k0 == k0) <;> simp_all [Ne.symm]
        simp only [List.filter_cons, h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          List.map_cons, List.sum_cons, ih]
        ring

theorem semiUniformOf_sound {a : List (Var × F) × F} {p : Var} {C : List Var} {r : F}
    (h : semiUniformOf a = some (p, C, r)) :
    C.Nodup ∧ ∀ w : Var → F, affineDenote w a = 0 → w p - (C.map w).sum = r := by
  unfold semiUniformOf at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k0⟩
    simp only [ha] at h
    split at h
    · cases h
    · rename_i hne0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne0
      obtain ⟨hk0, hneq⟩ := hne0
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        obtain ⟨hall, hasc⟩ := hcond
        have hndAll : (a.1.map Prod.fst).Nodup := ha ▸ isStrictAsc_nodup hasc
        have hpart : ∀ w : Var → F, (a.1.map fun t => t.2 * w t.1).sum =
            k0 * (((a.1.filter fun t => t.2 == k0).map Prod.fst).map w).sum -
            k0 * (((a.1.filter fun t => t.2 == -k0).map Prod.fst).map w).sum := by
          intro w
          rw [ha]
          exact sum_partition_pm hneq w ((v0, k0) :: rest) hall
        have h2 : (k0 == -k0) = false := by cases h' : (k0 == -k0) <;> simp_all
        have hsameEq : (((v0, k0) :: rest).filter fun t => t.2 == k0).map Prod.fst =
            v0 :: (rest.filter fun t => t.2 == k0).map Prod.fst := by
          simp
        have hoppEq : (((v0, k0) :: rest).filter fun t => t.2 == -k0).map Prod.fst =
            (rest.filter fun t => t.2 == -k0).map Prod.fst := by
          simp [h2]
        simp only [List.filter_cons, beq_self_eq_true, h2, Bool.false_eq_true, ↓reduceIte,
          List.map_cons] at h
        cases hrestSame : (rest.filter fun t => t.2 == k0).map Prod.fst with
        | nil =>
          cases hrestOpp : (rest.filter fun t => t.2 == -k0).map Prod.fst with
          | nil => simp [hrestSame, hrestOpp] at h
          | cons o0 orest =>
            simp only [hrestSame, hrestOpp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hsub : (o0 :: orest).Sublist (a.1.map Prod.fst) := by
              rw [ha, ← hrestOpp, ← hoppEq]; exact List.Sublist.map Prod.fst List.filter_sublist
            refine ⟨hndAll.sublist hsub, fun w hzero => ?_⟩
            unfold affineDenote at hzero
            rw [hpart w, ha, hsameEq, hoppEq, hrestSame, hrestOpp] at hzero
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hzero
            have hmul : k0 * (w v0 - (w o0 + (orest.map w).sum)) = -a.2 := by
              linear_combination hzero
            have hres := congrArg (· * k0⁻¹) hmul
            rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hk0, mul_one] at hres
            simpa [List.map_cons, List.sum_cons] using hres
        | cons s1 srest' =>
          cases hrestOpp : (rest.filter fun t => t.2 == -k0).map Prod.fst with
          | nil => simp [hrestSame, hrestOpp] at h
          | cons o0 orest =>
            cases orest with
            | nil =>
              simp only [hrestSame, hrestOpp, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hsub : (v0 :: s1 :: srest').Sublist (a.1.map Prod.fst) := by
                rw [ha, ← hrestSame, ← hsameEq]; exact List.Sublist.map Prod.fst List.filter_sublist
              refine ⟨hndAll.sublist hsub, fun w hzero => ?_⟩
              unfold affineDenote at hzero
              rw [hpart w, ha, hsameEq, hoppEq, hrestSame, hrestOpp] at hzero
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hzero
              have hmul : k0 * (w o0 - (w v0 + (w s1 + (srest'.map w).sum))) = a.2 := by
                linear_combination -hzero
              have hres := congrArg (· * k0⁻¹) hmul
              rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hk0, mul_one] at hres
              simpa [List.map_cons, List.sum_cons] using hres
            | cons _ _ => simp [hrestSame, hrestOpp] at h
      · cases h

/-- Zero-allocation check that no integer `m ∈ [start, start + len)` casts to `r` in `F`.
Unconditionally sound in every field, with no external `SmallCast` bound. -/
def noRootFromAux (r : F) : Nat → F → Bool
  | 0, _ => true
  | n + 1, cur => cur != r && noRootFromAux r n (cur + 1)

def noRootFrom (start len : Nat) (r : F) : Bool :=
  noRootFromAux r len (start : F)

theorem noRootFromAux_spec {r : F} :
    ∀ (len start : Nat), noRootFromAux r len (start : F) = true →
      ∀ m, start ≤ m → m < start + len → (m : F) ≠ r
  | 0, _, _, _, hlo, hhi => by omega
  | n + 1, start, h, m, hlo, hhi => by
      simp only [noRootFromAux, Bool.and_eq_true, bne_iff_ne] at h
      by_cases hm : m = start
      · subst hm; exact h.1
      · have hsucc : ((start + 1 : Nat) : F) = (start : F) + 1 := Nat.cast_succ start
        exact noRootFromAux_spec n (start + 1) (hsucc ▸ h.2) m (by omega) (by omega)

theorem noRootFrom_spec {start len m : Nat} {r : F}
    (h : noRootFrom start len r = true) (hlo : start ≤ m) (hhi : m < start + len) :
    (m : F) ≠ r :=
  noRootFromAux_spec len start h m hlo hhi

theorem sum_eq_card_bits {vs : List Var} {w : Var → F}
    (hnd : vs.Nodup) (hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1) :
    (vs.map w).sum = ((vs.toFinset.filter fun v => w v = 1).card : F) ∧
      (vs.toFinset.filter fun v => w v = 1).card ≤ vs.length := by
  have hbf : ∀ v ∈ vs.toFinset, w v = 0 ∨ w v = 1 :=
    fun v hv => hbits v (List.mem_toFinset.mp hv)
  refine ⟨?_, (Finset.card_filter_le _ _).trans (List.toFinset_card_le vs)⟩
  rw [← List.sum_toFinset _ hnd, finset_sum_bits hbf]

theorem sum_ne_of_one_mem {vs : List Var} {w : Var → F} {r : F} {x : Var}
    (hnd : vs.Nodup) (hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1)
    (hno : noRootFrom 1 vs.length r = true) (hx : x ∈ vs) (hx1 : w x = 1) :
    (vs.map w).sum ≠ r := by
  obtain ⟨hsum, hle⟩ := sum_eq_card_bits hnd hbits
  rw [hsum]
  have hmem : x ∈ vs.toFinset.filter (fun v => w v = 1) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hx1⟩
  have hpos : 1 ≤ (vs.toFinset.filter fun v => w v = 1).card :=
    Finset.one_le_card.mpr ⟨x, hmem⟩
  exact noRootFrom_spec hno hpos (by omega)

theorem sum_ne_of_two_mem {vs : List Var} {w : Var → F} {r : F} {x y : Var}
    (hnd : vs.Nodup) (hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1)
    (hno : noRootFrom 2 (vs.length - 1) r = true)
    (hx : x ∈ vs) (hy : y ∈ vs) (hne : x ≠ y) (hx1 : w x = 1) (hy1 : w y = 1) :
    (vs.map w).sum ≠ r := by
  obtain ⟨hsum, hle⟩ := sum_eq_card_bits hnd hbits
  rw [hsum]
  have hmx : x ∈ vs.toFinset.filter (fun v => w v = 1) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hx1⟩
  have hmy : y ∈ vs.toFinset.filter (fun v => w v = 1) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hy1⟩
  have htwo : 2 ≤ (vs.toFinset.filter fun v => w v = 1).card :=
    Finset.one_lt_card.mpr ⟨x, hmx, y, hmy, hne⟩
  exact noRootFrom_spec hno htwo (by omega)

/-- Linear-time intersection of two sorted `Var` lists. -/
def intersectSorted : List Var → List Var → List Var
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
      if x == y then x :: intersectSorted xs ys
      else if x < y then intersectSorted xs (y :: ys)
      else intersectSorted (x :: xs) ys

omit [Field F] [DecidableEq F] in
theorem intersectSorted_mem : ∀ {xs ys : List Var} {v : Var},
    v ∈ intersectSorted xs ys → v ∈ xs ∧ v ∈ ys
  | [], _, _, h => by simp [intersectSorted] at h
  | _ :: _, [], _, h => by simp [intersectSorted] at h
  | x :: xs, y :: ys, v, h => by
      unfold intersectSorted at h
      split at h
      · rename_i heq
        have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        · have ih := intersectSorted_mem h'
          exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩
      · split at h
        · have ih := intersectSorted_mem h
          exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
        · have ih := intersectSorted_mem h
          exact ⟨ih.1, List.mem_cons_of_mem _ ih.2⟩

/-- Linear-time subset test for two sorted `Var` lists. -/
def isSubsetSorted : List Var → List Var → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x == y then isSubsetSorted xs ys
      else if y < x then isSubsetSorted (x :: xs) ys
      else false

omit [Field F] [DecidableEq F] in
theorem isSubsetSorted_sound : ∀ {xs ys : List Var},
    isSubsetSorted xs ys = true → ∀ v ∈ xs, v ∈ ys
  | [], _, _, _, hv => by cases hv
  | _ :: _, [], h, _, _ => by simp [isSubsetSorted] at h
  | x :: xs, y :: ys, h, v, hv => by
      unfold isSubsetSorted at h
      split at h
      · rename_i heq
        have hxy : x = y := beq_iff_eq.mp heq
        subst hxy
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (isSubsetSorted_sound h v hv')
      · split at h
        · exact List.mem_cons_of_mem _ (isSubsetSorted_sound h v hv)
        · cases h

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

omit [DecidableEq F] in
theorem boolSound_empty (w : Var → F) : BoolSound w {} := by
  intro v hv; simp at hv

omit [DecidableEq F] in
theorem forcedSound_empty (w : Var → F) : ForcedSound w {} := by
  intro v hv; simp at hv

omit [DecidableEq F] in
theorem exclSound_empty (w : Var → F) : ExclSound w {} := by
  intro x y hxy; simp at hxy

omit [DecidableEq F] in
theorem factsSound_empty (w : Var → F) : FactsSound w (Facts.empty : Facts F) where
  forced := forcedSound_empty w
  excl := exclSound_empty w
  impl := fun _ _ h => by simp [Facts.empty] at h
  clique := fun _ _ _ _ h => by simp [Facts.empty] at h
  cliqueMem := fun _ _ h => by simp [Facts.empty] at h
  fresh := fun _ _ h => by simp [Facts.empty] at h
  direct := fun _ _ h => by simp [Facts.empty] at h
  directList := fun _ h => by simp [Facts.empty] at h
  multiImpl := fun _ _ h => by simp [Facts.empty] at h

omit [DecidableEq F] in
theorem boolSound_insert {w : Var → F} {S : Std.HashSet Var} {v : Var}
    (hS : BoolSound w S) (hv : w v = 0 ∨ w v = 1) : BoolSound w (S.insert v) := by
  intro u hu
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with rfl | hu'
  · exact hv
  · exact hS u hu'

omit [DecidableEq F] in
theorem forcedSound_insert {w : Var → F} {S : Std.HashSet Var} {v : Var}
    (hS : ForcedSound w S) (hv : w v = 0) : ForcedSound w (S.insert v) := by
  intro u hu
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with rfl | hu'
  · exact hv
  · exact hS u hu'

omit [DecidableEq F] in
theorem exclSound_insert {w : Var → F} {S : Std.HashSet (Var × Var)} {x y : Var}
    (hS : ExclSound w S) (hxy : ¬ (w x = 1 ∧ w y = 1)) : ExclSound w (S.insert (x, y)) := by
  intro a b hab
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | hab'
  · exact hxy
  · exact hS a b hab'

omit [DecidableEq F] in
theorem implSound_insert {w : Var → F} {S : Std.HashSet (Var × Var)} {x y : Var}
    (hS : ImplSound w S) (hxy : w x = 1 → w y = 1) : ImplSound w (S.insert (x, y)) := by
  intro a b hab
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | hab'
  · exact hxy
  · exact hS a b hab'

def insertAllVars (S : Std.HashSet Var) (vs : List Var) : Std.HashSet Var :=
  vs.foldl (fun acc v => acc.insert v) S

omit [DecidableEq F] in
theorem forcedSound_insertAllVars {w : Var → F} {S : Std.HashSet Var} {vs : List Var}
    (hS : ForcedSound w S) (hvs : ∀ v ∈ vs, w v = 0) :
    ForcedSound w (insertAllVars S vs) := by
  unfold insertAllVars
  induction vs generalizing S with
  | nil => exact hS
  | cons v rest ih =>
      exact ih (forcedSound_insert hS (hvs v (List.mem_cons_self ..)))
        (fun u hu => hvs u (List.mem_cons_of_mem _ hu))

def insertAllPairs (S : Std.HashSet (Var × Var)) (xs ys : List Var) : Std.HashSet (Var × Var) :=
  xs.foldl (fun acc x =>
    ys.foldl (fun acc2 y =>
      if x != y then (acc2.insert (x, y)).insert (y, x) else acc2) acc) S

omit [DecidableEq F] in
theorem exclSound_insertAllPairs {w : Var → F} {S : Std.HashSet (Var × Var)} {xs ys : List Var}
    (hS : ExclSound w S) (hxy : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) :
    ExclSound w (insertAllPairs S xs ys) := by
  have inner : ∀ (x : Var) (zs : List Var) (T : Std.HashSet (Var × Var)),
      ExclSound w T → (∀ y ∈ zs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) →
      ExclSound w (zs.foldl (fun acc2 y =>
        if x != y then (acc2.insert (x, y)).insert (y, x) else acc2) T) := by
    intro x zs
    induction zs with
    | nil => intro T hT _; exact hT
    | cons y zs' ihy =>
        intro T hT hx
        apply ihy
        · dsimp only
          split
          · rename_i hne
            have hne' : x ≠ y := bne_iff_ne.mp hne
            have hno := hx y (List.mem_cons_self ..) hne'
            exact exclSound_insert (exclSound_insert hT hno) (fun ⟨hy1, hx1⟩ => hno ⟨hx1, hy1⟩)
          · exact hT
        · intro z hz; exact hx z (List.mem_cons_of_mem _ hz)
  unfold insertAllPairs
  induction xs generalizing S with
  | nil => exact hS
  | cons x rest ih =>
      apply ih
      · exact inner x ys S hS (fun y hy => hxy x (List.mem_cons_self ..) y hy)
      · intro a ha b hb; exact hxy a (List.mem_cons_of_mem _ ha) b hb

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

omit [DecidableEq F] in
private theorem implSound_insertImplSet {w : Var → F} {S : Std.HashSet (Var × Var)}
    {cs : List Var} {p : Var} (hS : ImplSound w S) (hcs : ∀ c ∈ cs, w c = 1 → w p = 1) :
    ImplSound w (insertImplSet S cs p) := by
  unfold insertImplSet
  induction cs generalizing S with
  | nil => exact hS
  | cons c rest ih =>
      apply ih
      · dsimp only
        split
        · exact implSound_insert hS (hcs c (List.mem_cons_self ..))
        · exact hS
      · intro u hu; exact hcs u (List.mem_cons_of_mem _ hu)

private def insertCliqueVars (cid : Nat) :
    List Var → Std.HashMap Var (List Nat) → Std.HashMap Var (List Nat)
  | [], m => m
  | v :: rest, m => insertCliqueVars cid rest (m.insert v (cid :: m.getD v []))

omit [Field F] [DecidableEq F] in
private theorem mem_insertCliqueVars (cid : Nat) :
    ∀ (vs : List Var) (m : Std.HashMap Var (List Nat)) (x c : Nat),
      c ∈ (insertCliqueVars cid vs m).getD x [] →
      (c = cid ∧ x ∈ vs) ∨ c ∈ m.getD x []
  | [], _, _, _, h => Or.inr h
  | v :: rest, m, x, c, h => by
      unfold insertCliqueVars at h
      rcases mem_insertCliqueVars cid rest (m.insert v (cid :: m.getD v [])) x c h with
        ⟨rfl, hx⟩ | h'
      · exact Or.inl ⟨rfl, List.mem_cons_of_mem _ hx⟩
      · rw [Std.HashMap.getD_insert] at h'
        by_cases hxv : (v == x) = true
        · rw [if_pos hxv] at h'
          have hveq : v = x := beq_iff_eq.mp hxv
          subst hveq
          rcases List.mem_cons.mp h' with rfl | h''
          · exact Or.inl ⟨rfl, List.mem_cons_self ..⟩
          · exact Or.inr h''
        · rw [if_neg hxv] at h'
          exact Or.inr h'

omit [Field F] [DecidableEq F] in
private theorem mem_insertCliqueVars_old (cid : Nat) :
    ∀ (vs : List Var) (m : Std.HashMap Var (List Nat)) (x c : Nat),
      c ∈ m.getD x [] → c ∈ (insertCliqueVars cid vs m).getD x []
  | [], _, _, _, h => h
  | v :: rest, m, x, c, h => by
      unfold insertCliqueVars
      apply mem_insertCliqueVars_old cid rest _ x c
      rw [Std.HashMap.getD_insert]
      by_cases hxv : (v == x) = true
      · rw [if_pos hxv]
        have hveq : v = x := beq_iff_eq.mp hxv
        subst hveq
        exact List.mem_cons_of_mem _ h
      · rw [if_neg hxv]; exact h

omit [Field F] [DecidableEq F] in
private theorem mem_insertCliqueVars_of_mem (cid : Nat) :
    ∀ (vs : List Var) (m : Std.HashMap Var (List Nat)) (x : Var),
      x ∈ vs → cid ∈ (insertCliqueVars cid vs m).getD x []
  | [], _, _, hx => by cases hx
  | v :: rest, m, x, hx => by
      unfold insertCliqueVars
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact mem_insertCliqueVars_old cid rest _ x cid (by
          rw [Std.HashMap.getD_insert]
          simp)
      · exact mem_insertCliqueVars_of_mem cid rest _ x hx'

private def insertMultiImpl (M : Std.HashMap Var (List (List Var))) (cs : List Var) (P : List Var) :
    Std.HashMap Var (List (List Var)) :=
  cs.foldl (fun acc c =>
    let cur := acc.getD c []
    if cur.any (· == P) then acc else acc.insert c (P :: cur)) M

omit [DecidableEq F] in
private theorem multiImplSound_insertMultiImpl {w : Var → F}
    {M : Std.HashMap Var (List (List Var))} {cs P : List Var}
    (hM : MultiImplSound w M) (hcs : ∀ c ∈ cs, w c = 1 → (P.map w).sum = 1) :
    MultiImplSound w (insertMultiImpl M cs P) := by
  unfold insertMultiImpl
  induction cs generalizing M with
  | nil => exact hM
  | cons c rest ih =>
      apply ih
      · dsimp only
        split
        · exact hM
        · intro v Q hQ hv1
          rw [Std.HashMap.getD_insert] at hQ
          by_cases hcv : (c == v) = true
          · rw [if_pos hcv] at hQ
            have hceq : c = v := beq_iff_eq.mp hcv
            subst hceq
            rcases List.mem_cons.mp hQ with rfl | hQ'
            · exact hcs c (List.mem_cons_self ..) hv1
            · exact hM c Q hQ' hv1
          · rw [if_neg hcv] at hQ
            exact hM v Q hQ hv1
      · intro u hu; exact hcs u (List.mem_cons_of_mem _ hu)

private def affineHash (a : List (Var × F) × F) : UInt64 :=
  let init : UInt64 :=
    if a.2 == 0 then 11 else if a.2 == 1 then 13 else if a.2 == -1 then 17 else 19
  a.1.foldl (fun h t =>
    let tag : UInt64 := if t.2 == 1 then 1 else if t.2 == -1 then 2 else 3
    mixHash h (mixHash (hash t.1) tag)) init

def Facts.addForcedVars (f : Facts F) (vs : List Var) : Facts F :=
  { f with forced := insertAllVars f.forced vs }

omit [DecidableEq F] in
theorem FactsSound.addForcedVars_sound {w : Var → F} {f : Facts F} {vs : List Var}
    (hf : FactsSound w f) (hvs : ∀ v ∈ vs, w v = 0) :
    FactsSound w (f.addForcedVars vs) :=
  { hf with forced := forcedSound_insertAllVars hf.forced hvs }

def Facts.addExclPairs (f : Facts F) (xs ys : List Var) : Facts F :=
  { f with exclPairs := insertAllPairs f.exclPairs xs ys }

omit [DecidableEq F] in
theorem FactsSound.addExclPairs_sound {w : Var → F} {f : Facts F} {xs ys : List Var}
    (hf : FactsSound w f) (hxy : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) :
    FactsSound w (f.addExclPairs xs ys) :=
  { hf with excl := exclSound_insertAllPairs hf.excl hxy }

def Facts.addImpls (f : Facts F) (cs : List Var) (p : Var) : Facts F :=
  { f with
    implSet := insertImplSet f.implSet cs p
    parentsOf := insertParents f.parentsOf cs p }

omit [DecidableEq F] in
theorem FactsSound.addImpls_sound {w : Var → F} {f : Facts F} {cs : List Var} {p : Var}
    (hf : FactsSound w f) (hcs : ∀ c ∈ cs, w c = 1 → w p = 1) :
    FactsSound w (f.addImpls cs p) :=
  { hf with impl := implSound_insertImplSet hf.impl hcs }

def Facts.addClique (f : Facts F) (vs : List Var) : Facts F :=
  if vs.length < 2 then f
  else
    let cid := f.nextClique
    { f with
      cliqueOf := insertCliqueVars cid vs f.cliqueOf
      cliqueMembers := f.cliqueMembers.insert cid vs
      nextClique := cid + 1 }

omit [DecidableEq F] in
theorem FactsSound.addClique_sound {w : Var → F} {f : Facts F} {vs : List Var}
    (hf : FactsSound w f) (hvs : ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) :
    FactsSound w (f.addClique vs) := by
  unfold Facts.addClique
  split
  · exact hf
  · refine { hf with clique := ?_, cliqueMem := ?_, fresh := ?_ }
    · intro x y cid hne hx hy
      rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf x cid hx with ⟨rfl, hx'⟩ | hx'
      · rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf y f.nextClique hy with ⟨_, hy'⟩ | hy'
        · exact hvs x hx' y hy' hne
        · exact False.elim (Nat.lt_irrefl f.nextClique (hf.fresh y f.nextClique hy'))
      · rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf y cid hy with ⟨rfl, _⟩ | hy'
        · exact False.elim (Nat.lt_irrefl f.nextClique (hf.fresh x f.nextClique hx'))
        · exact hf.clique x y cid hne hx' hy'
    · intro cid v hv
      dsimp only at hv
      rw [Std.HashMap.getD_insert] at hv
      by_cases hc : (f.nextClique == cid) = true
      · rw [if_pos hc] at hv
        have hceq : f.nextClique = cid := beq_iff_eq.mp hc
        subst hceq
        exact mem_insertCliqueVars_of_mem f.nextClique vs f.cliqueOf v hv
      · rw [if_neg hc] at hv
        exact mem_insertCliqueVars_old f.nextClique vs f.cliqueOf v cid (hf.cliqueMem cid v hv)
    · intro v cid hcid
      dsimp only at hcid ⊢
      rcases mem_insertCliqueVars f.nextClique vs f.cliqueOf v cid hcid with ⟨rfl, _⟩ | h'
      · omega
      · have := hf.fresh v cid h'; omega

def Facts.addMultiImpls (f : Facts F) (cs : List Var) (P : List Var) : Facts F :=
  if P.length < 2 then f
  else { f with multiImpl := insertMultiImpl f.multiImpl cs P }

omit [DecidableEq F] in
theorem FactsSound.addMultiImpls_sound {w : Var → F} {f : Facts F} {cs P : List Var}
    (hf : FactsSound w f) (hcs : ∀ c ∈ cs, w c = 1 → (P.map w).sum = 1) :
    FactsSound w (f.addMultiImpls cs P) := by
  unfold Facts.addMultiImpls
  split
  · exact hf
  · exact { hf with multiImpl := multiImplSound_insertMultiImpl hf.multiImpl hcs }

def Facts.addDirectBool (f : Facts F) (a : List (Var × F) × F) : Facts F :=
  let h := affineHash a
  let cur := f.directBool.getD h []
  if cur.any (fun x => decide (x = a)) then f
  else
    { f with
      directBool := f.directBool.insert h (a :: cur)
      directList := a :: f.directList }

theorem FactsSound.addDirectBool_sound {w : Var → F} {f : Facts F} {a : List (Var × F) × F}
    (hf : FactsSound w f) (ha : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    FactsSound w (f.addDirectBool a) := by
  unfold Facts.addDirectBool
  dsimp only
  split
  · exact hf
  · refine { hf with direct := ?_, directList := ?_ }
    · intro k x hx
      dsimp only at hx
      rw [Std.HashMap.getD_insert] at hx
      by_cases hk : (affineHash a == k) = true
      · rw [if_pos hk] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hf.direct (affineHash a) x hx'
      · rw [if_neg hk] at hx
        exact hf.direct k x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hf.directList x hx'

def Facts.ofDirectBool (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F)) : Facts F :=
  { (Facts.empty : Facts F) with directBool := db, directList := dbl }

omit [DecidableEq F] in
theorem factsSound_ofDirectBool {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {dbl : List (List (Var × F) × F)}
    (hdb : DirectBoolSound w db)
    (hdbl : ∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) :
    FactsSound w (Facts.ofDirectBool db dbl) where
  forced := forcedSound_empty w
  excl := exclSound_empty w
  impl := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  clique := fun _ _ _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  cliqueMem := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  fresh := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h
  direct := hdb
  directList := hdbl
  multiImpl := fun _ _ h => by simp [Facts.ofDirectBool, Facts.empty] at h

/-- Pass 1: collect all variables forced into `{0, 1}` by univariate degree-≤-3 constraints. -/
def collectBoolVars (cs : List (ArithExpr F)) : Std.HashSet Var :=
  cs.foldl (fun acc c =>
    match univarBoolVar c with
    | some v => acc.insert v
    | none => acc) {}

theorem collectBoolVars_sound {cs : List (ArithExpr F)} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w) : BoolSound w (collectBoolVars cs) := by
  unfold collectBoolVars
  suffices ∀ (ds : List (ArithExpr F)) (acc : Std.HashSet Var),
      BoolSound w acc → Scalar.Circuit.Satisfies ds w →
      BoolSound w (ds.foldl (fun acc c =>
        match univarBoolVar c with | some v => acc.insert v | none => acc) acc) by
    exact this cs {} (boolSound_empty w) sat
  intro ds
  induction ds with
  | nil => intro acc hacc _; exact hacc
  | cons c rest ih =>
      intro acc hacc hsat
      apply ih
      · dsimp only
        cases hu : univarBoolVar c with
        | none => exact hacc
        | some v => exact boolSound_insert hacc (univarBoolVar_sound hu (hsat c (List.mem_cons_self ..)))
      · intro d hd; exact hsat d (List.mem_cons_of_mem _ hd)

/-- Normalize a nonempty affine form so its leading variable has coefficient `1`. -/
private def monicAffine (a : List (Var × F) × F) : Option (F × (List (Var × F) × F)) :=
  match a.1 with
  | [] => none
  | (_, k) :: _ => if k == 0 then none else some (k, scaleAffine k⁻¹ a)

private theorem monicAffine_denote {a : List (Var × F) × F} {k : F} {m : List (Var × F) × F}
    (h : monicAffine a = some (k, m)) (w : Var → F) :
    k ≠ 0 ∧ affineDenote w m = k⁻¹ * affineDenote w a := by
  unfold monicAffine at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd _ =>
    rcases hd with ⟨v0, k0⟩
    simp only [ha] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by intro hk; simp [hk] at hne, scaleAffine_denote w k0⁻¹ a⟩

private def insertDirectBoolMap (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (a : List (Var × F) × F) : Std.HashMap UInt64 (List (List (Var × F) × F)) :=
  let h := affineHash a
  db.insert h (a :: db.getD h [])

private theorem directBoolSound_insert {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))} {a : List (Var × F) × F}
    (hdb : DirectBoolSound w db) (ha : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    DirectBoolSound w (insertDirectBoolMap db a) := by
  intro k x hx
  unfold insertDirectBoolMap at hx
  dsimp only at hx
  rw [Std.HashMap.getD_insert] at hx
  by_cases hk : (affineHash a == k) = true
  · rw [if_pos hk] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hdb (affineHash a) x hx'
  · rw [if_neg hk] at hx
    exact hdb k x hx

private def insertDirectBoolPair
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (dbl : List (List (Var × F) × F))
    (a : List (Var × F) × F) :
    Std.HashMap UInt64 (List (List (Var × F) × F)) × List (List (Var × F) × F) × Bool :=
  let h := affineHash a
  let cur := db.getD h []
  if cur.any (fun x => decide (x = a)) then (db, dbl, false)
  else (db.insert h (a :: cur), a :: dbl, true)

private theorem insertDirectBoolPair_sound {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {dbl : List (List (Var × F) × F)} {a : List (Var × F) × F}
    (hdb : DirectBoolSound w db)
    (hdbl : ∀ x ∈ dbl, affineDenote w x = 0 ∨ affineDenote w x = 1)
    (ha : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    let res := insertDirectBoolPair db dbl a
    DirectBoolSound w res.1 ∧ ∀ x ∈ res.2.1, affineDenote w x = 0 ∨ affineDenote w x = 1 := by
  unfold insertDirectBoolPair
  dsimp only
  split
  · exact ⟨hdb, hdbl⟩
  · refine ⟨?_, ?_⟩
    · intro k x hx
      rw [Std.HashMap.getD_insert] at hx
      by_cases hk : (affineHash a == k) = true
      · rw [if_pos hk] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hdb (affineHash a) x hx'
      · rw [if_neg hk] at hx
        exact hdb k x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hdbl x hx'

/-- Check whether `a` or `1 - a` is stored in a `directBool` map. -/
private def checkDirectBoolMap (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (a : List (Var × F) × F) : Bool :=
  let b1 := db.getD (affineHash a) []
  if b1.any (fun x => decide (x = a)) then true
  else
    let comp := (negTerms a.1, 1 - a.2)
    let b2 := db.getD (affineHash comp) []
    b2.any (fun x => decide (x = comp))

private theorem checkDirectBoolMap_sound {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))} {a : List (Var × F) × F}
    (hdb : DirectBoolSound w db) (h : checkDirectBoolMap db a = true) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 := by
  unfold checkDirectBoolMap at h
  dsimp only at h
  split at h
  · rename_i h1
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp h1
    have hxa : x = a := of_decide_eq_true hxe
    exact hxa ▸ hdb (affineHash a) x hx
  · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp h
    have hxc : x = (negTerms a.1, 1 - a.2) := of_decide_eq_true hxe
    have hd := hdb (affineHash (negTerms a.1, 1 - a.2)) x hx
    rw [hxc] at hd
    have hrel : affineDenote w (negTerms a.1, 1 - a.2) = 1 - affineDenote w a := by
      unfold affineDenote; rw [negTerms_sum]; ring
    rw [hrel] at hd
    rcases hd with h0 | h1
    · exact Or.inr (by linear_combination -h0)
    · exact Or.inl (by linear_combination -h1)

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

private theorem recordDirectBoolOpt_sound {w : Var → F}
    {affA affB a : List (Var × F) × F}
    (h : recordDirectBoolOpt affA affB = some a)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 := by
  unfold recordDirectBoolOpt at h
  cases hmA : monicAffine affA with
  | none => simp [hmA] at h
  | some pA =>
    rcases pA with ⟨ka, mA⟩
    cases hmB : monicAffine affB with
    | none => simp [hmA, hmB] at h
    | some pB =>
      rcases pB with ⟨kb, mB⟩
      simp only [hmA, hmB] at h
      have hA := monicAffine_denote hmA w
      have hB := monicAffine_denote hmB w
      have hmprod : affineDenote w mA * affineDenote w mB = 0 := by
        rw [hA.2, hB.2]; linear_combination ka⁻¹ * kb⁻¹ * hprod
      split at h
      · rename_i hsame
        have h1 : mA.1 = mB.1 := of_decide_eq_true hsame
        split at h
        · rename_i hsub
          simp only [Option.some.injEq] at h; subst h
          have hsub' : mA.2 - mB.2 = 1 := beq_iff_eq.mp hsub
          have hrel : affineDenote w mB = affineDenote w mA - 1 := by
            unfold affineDenote; rw [h1]; linear_combination -hsub'
          rw [hrel] at hmprod
          rcases mul_eq_zero.mp hmprod with h0 | h1'
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1')
        · split at h
          · rename_i hsub
            simp only [Option.some.injEq] at h; subst h
            have hsub' : mB.2 - mA.2 = 1 := beq_iff_eq.mp hsub
            have hrel : affineDenote w mA = affineDenote w mB - 1 := by
              unfold affineDenote; rw [h1]; linear_combination -hsub'
            rw [hrel] at hmprod
            rcases mul_eq_zero.mp hmprod with h1' | h0
            · exact Or.inr (sub_eq_zero.mp h1')
            · exact Or.inl h0
          · cases h
      · cases h

private def recordDirectBoolMap (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (affA affB : List (Var × F) × F) : Std.HashMap UInt64 (List (List (Var × F) × F)) :=
  match recordDirectBoolOpt affA affB with
  | some a => insertDirectBoolMap db a
  | none => db

private theorem recordDirectBoolMap_sound {w : Var → F}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {affA affB : List (Var × F) × F} (hdb : DirectBoolSound w db)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    DirectBoolSound w (recordDirectBoolMap db affA affB) := by
  unfold recordDirectBoolMap
  cases ho : recordDirectBoolOpt affA affB with
  | none => exact hdb
  | some a => exact directBoolSound_insert hdb (recordDirectBoolOpt_sound ho hprod)

private def addAff (a b : List (Var × F) × F) : List (Var × F) × F :=
  (normalizeTerms (a.1 ++ b.1), a.2 + b.2)

private theorem addAff_denote (w : Var → F) (a b : List (Var × F) × F) :
    affineDenote w (addAff a b) = affineDenote w a + affineDenote w b := by
  unfold addAff affineDenote
  dsimp only
  rw [normalizeTerms_sum, List.map_append, List.sum_append]
  ring

private def negAff (a : List (Var × F) × F) : List (Var × F) × F :=
  (negTerms a.1, -a.2)

omit [DecidableEq F] in
private theorem negAff_denote (w : Var → F) (a : List (Var × F) × F) :
    affineDenote w (negAff a) = -affineDenote w a := by
  unfold negAff affineDenote
  dsimp only
  rw [negTerms_sum]
  ring

private def canonAff (a : List (Var × F) × F) : List (Var × F) × F :=
  match monicAffine a with
  | some (_, m) => m
  | none => a

private theorem canonAff_zero_iff (w : Var → F) (a : List (Var × F) × F) :
    affineDenote w (canonAff a) = 0 ↔ affineDenote w a = 0 := by
  unfold canonAff
  cases hm : monicAffine a with
  | none => rfl
  | some pm =>
    rcases pm with ⟨k, m⟩
    have hden := monicAffine_denote hm w
    rw [hden.2, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (inv_ne_zero hden.1), Or.inr⟩

private def extractVarRoot (aff : List (Var × F) × F) : Option (Var × F) :=
  match aff.1 with
  | [(v, k)] => if k == 0 then none else some (v, -aff.2 * k⁻¹)
  | _ => none

private theorem extractVarRoot_sound {aff : List (Var × F) × F} {v : Var} {r : F} {w : Var → F}
    (h : extractVarRoot aff = some (v, r)) (hz : affineDenote w aff = 0) : w v = r := by
  unfold extractVarRoot at h
  cases ha : aff.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k0⟩
    cases rest with
    | cons _ _ => simp [ha] at h
    | nil =>
      simp only [ha] at h
      split at h
      · cases h
      · rename_i hk0
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hne : k0 ≠ 0 := by intro hk; simp [hk] at hk0
        unfold affineDenote at hz
        rw [ha] at hz
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hz
        have hmul : k0 * w v0 = -aff.2 := eq_neg_of_add_eq_zero_left hz
        have hres := congrArg (· * k0⁻¹) hmul
        rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hne, mul_one] at hres
        exact hres

private def splitVarCoeff (v : Var) : List (Var × F) → Option (F × List (Var × F))
  | [] => none
  | (u, k) :: rest =>
      if u == v then
        if k == 0 then none else some (k, rest)
      else
        match splitVarCoeff v rest with
        | some (kv, rest') => some (kv, (u, k) :: rest')
        | none => none

private theorem splitVarCoeff_sum (w : Var → F) (v : Var) :
    ∀ {ts : List (Var × F)} {kv : F} {rest' : List (Var × F)},
      splitVarCoeff v ts = some (kv, rest') →
      kv ≠ 0 ∧ (ts.map fun t => t.2 * w t.1).sum =
        kv * w v + (rest'.map fun t => t.2 * w t.1).sum
  | [], _, _, h => by simp [splitVarCoeff] at h
  | (u, k) :: rest, kv, rest', h => by
      unfold splitVarCoeff at h
      split at h
      · rename_i huv
        have heq : u = v := beq_iff_eq.mp huv
        subst heq
        split at h
        · cases h
        · rename_i hk0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by intro hk; simp [hk] at hk0, by simp [List.map_cons, List.sum_cons]⟩
      · cases hrec : splitVarCoeff v rest with
        | none => simp [hrec] at h
        | some pair =>
          rcases pair with ⟨kv0, rest0⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hne, hsum⟩ := splitVarCoeff_sum w v hrec
          refine ⟨hne, ?_⟩
          simp only [List.map_cons, List.sum_cons, hsum]
          ring

/-- Solve `aff = 0` for `v` when `v` has a nonzero coefficient in `aff`:
returns `e` such that `affineDenote w aff = 0 → w v = affineDenote w e`. -/
private def extractCascadeAff (v : Var) (aff : List (Var × F) × F) :
    Option (List (Var × F) × F) :=
  match splitVarCoeff v aff.1 with
  | none => none
  | some (kv, rest) =>
      some (rest.map fun t => (t.1, -t.2 * kv⁻¹), -aff.2 * kv⁻¹)

private theorem extractCascadeAff_sound {v : Var} {aff e : List (Var × F) × F} {w : Var → F}
    (h : extractCascadeAff v aff = some e) (hz : affineDenote w aff = 0) :
    w v = affineDenote w e := by
  unfold extractCascadeAff at h
  cases hsp : splitVarCoeff v aff.1 with
  | none => simp [hsp] at h
  | some pair =>
    rcases pair with ⟨kv, rest⟩
    simp only [hsp, Option.some.injEq] at h
    subst h
    obtain ⟨hne, hsum⟩ := splitVarCoeff_sum w v hsp
    unfold affineDenote at hz ⊢
    rw [hsum] at hz
    have hmap : ∀ ls : List (Var × F),
        ((ls.map fun t => (t.1, -t.2 * kv⁻¹)).map fun t => t.2 * w t.1).sum =
          -kv⁻¹ * (ls.map fun t => t.2 * w t.1).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
    rw [hmap rest]
    have hmul : kv * w v = -((rest.map fun t => t.2 * w t.1).sum + aff.2) := by
      linear_combination hz
    have hres := congrArg (· * kv⁻¹) hmul
    rw [mul_comm kv, mul_assoc, mul_inv_cancel₀ hne, mul_one] at hres
    rw [hres]
    ring

private def affSubVar (e : List (Var × F) × F) (v : Var) : List (Var × F) × F :=
  (normalizeTerms ((v, (-1 : F)) :: e.1), e.2)

private theorem affSubVar_denote (w : Var → F) (e : List (Var × F) × F) (v : Var) :
    affineDenote w (affSubVar e v) = affineDenote w e - w v := by
  unfold affSubVar affineDenote
  dsimp only
  rw [normalizeTerms_sum]
  simp only [List.map_cons, List.sum_cons]
  ring

private def affVarSub (v : Var) (e : List (Var × F) × F) : List (Var × F) × F :=
  (normalizeTerms ((v, (1 : F)) :: negTerms e.1), -e.2)

private theorem affVarSub_denote (w : Var → F) (v : Var) (e : List (Var × F) × F) :
    affineDenote w (affVarSub v e) = w v - affineDenote w e := by
  unfold affVarSub affineDenote
  dsimp only
  rw [normalizeTerms_sum]
  simp only [List.map_cons, List.sum_cons, negTerms_sum]
  ring

private def isKnownBoolAff (boolSet : Std.HashSet Var)
    (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
    (e : List (Var × F) × F) : Bool :=
  match e.1 with
  | [] => e.2 == 0 || e.2 == 1
  | [(u, k)] =>
      if boolSet.contains u && ((k == 1 && e.2 == 0) || (k == -1 && e.2 == 1)) then true
      else checkDirectBoolMap db e
  | _ => checkDirectBoolMap db e

private theorem isKnownBoolAff_sound {w : Var → F} {boolSet : Std.HashSet Var}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))} {e : List (Var × F) × F}
    (hb : BoolSound w boolSet) (hdb : DirectBoolSound w db)
    (h : isKnownBoolAff boolSet db e = true) :
    affineDenote w e = 0 ∨ affineDenote w e = 1 := by
  unfold isKnownBoolAff at h
  cases he : e.1 with
  | nil =>
    simp only [he, Bool.or_eq_true, beq_iff_eq] at h
    unfold affineDenote; rw [he]; simpa using h
  | cons hd rest =>
    rcases hd with ⟨u, k⟩
    cases rest with
    | cons _ _ =>
      simp only [he] at h
      exact checkDirectBoolMap_sound hdb h
    | nil =>
      simp only [he] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨hbu, ⟨rfl, he2⟩ | ⟨rfl, he2⟩⟩ := hc
        · unfold affineDenote; rw [he, he2]
          simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] using hb u hbu
        · unfold affineDenote; rw [he, he2]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_one_mul]
          rcases hb u hbu with hu0 | hu1
          · right; rw [hu0]; ring
          · left; rw [hu1]; ring
      · exact checkDirectBoolMap_sound hdb h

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

private structure PreSound (w : Var → F) (st : PreState F) : Prop where
  bool : BoolSound w st.boolSet
  direct : DirectBoolSound w st.directBool
  directList : ∀ a ∈ st.directList, affineDenote w a = 0 ∨ affineDenote w a = 1
  zGuard : ∀ k m, m ∈ st.zeroGuards.getD k [] → w k.1 = 0 ∨ affineDenote w m = 0
  oGuard : ∀ k m, m ∈ st.oneGuards.getD k [] → w k.1 = 1 ∨ affineDenote w m = 0
  casc : ∀ c ∈ st.cascades,
    (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  linOk : ∀ a ∈ st.linAffs, affineDenote w a = 0
  mulOk : ∀ p ∈ st.mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0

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

private theorem recordHalfGuard_sound {w : Var → F} {st : PreState F}
    {affV affOther : List (Var × F) × F} (hst : PreSound w st)
    (hprod : affineDenote w affV * affineDenote w affOther = 0) :
    PreSound w (recordHalfGuard st affV affOther) := by
  unfold recordHalfGuard
  cases hvr : extractVarRoot affV with
  | none => simp [hvr]; exact hst
  | some pair =>
    rcases pair with ⟨v, r⟩
    simp only [hvr]
    have hor : w v = r ∨ affineDenote w affOther = 0 := by
      rcases mul_eq_zero.mp hprod with hl | hr
      · exact Or.inl (extractVarRoot_sound hvr hl)
      · exact Or.inr hr
    by_cases hr0 : (r == 0) = true
    · rw [if_pos hr0]
      have hreq : r = 0 := beq_iff_eq.mp hr0
      rw [hreq] at hor
      let st1 : PreState F :=
        match monicAffine affOther with
        | some (_, m) =>
            let key := (v, varsListHash m.1)
            let bs :=
              if (st.oneGuards.getD key []).any (fun m2 => decide (m.1 = m2.1) && m.2 != m2.2) then
                st.boolSet.insert v
              else st.boolSet
            { st with boolSet := bs, zeroGuards := st.zeroGuards.insert key (m :: st.zeroGuards.getD key []) }
        | none => st
      have hst1 : PreSound w st1 := by
        dsimp only [st1]
        cases hm : monicAffine affOther with
        | none => simp [hm]; exact hst
        | some pm =>
          rcases pm with ⟨km, m⟩
          simp only [hm]
          have hmden := monicAffine_denote hm w
          have horm : w v = 0 ∨ affineDenote w m = 0 := by
            rcases hor with hv0 | ho0
            · exact Or.inl hv0
            · exact Or.inr (by rw [hmden.2, ho0, mul_zero])
          refine { hst with bool := ?_, zGuard := ?_ }
          · dsimp only
            split
            · rename_i hmatch
              obtain ⟨m2, hm2mem, hm2cond⟩ := List.any_eq_true.mp hmatch
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hm2cond
              have h1 := hst.oGuard (v, varsListHash m.1) m2 hm2mem
              dsimp only at h1
              apply boolSound_insert hst.bool
              rcases horm with hv0 | hm0
              · exact Or.inl hv0
              · rcases h1 with hv1 | hm20
                · exact Or.inr hv1
                · exfalso
                  have hce : m.2 = m2.2 := by
                    unfold affineDenote at hm0 hm20
                    rw [hm2cond.1] at hm0
                    linear_combination hm0 - hm20
                  exact hm2cond.2 hce
            · exact hst.bool
          · intro k x hx
            dsimp only at hx
            rw [Std.HashMap.getD_insert] at hx
            by_cases hk : ((v, varsListHash m.1) == k) = true
            · rw [if_pos hk] at hx
              have hkeq : (v, varsListHash m.1) = k := beq_iff_eq.mp hk
              rw [← hkeq]
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact horm
              · exact hst.zGuard (v, varsListHash m.1) x hx'
            · rw [if_neg hk] at hx
              exact hst.zGuard k x hx
      change PreSound w (if !st1.boolSet.contains v then
        match extractCascadeAff v affOther with
        | some e => { st1 with cascades := (v, false, e) :: st1.cascades }
        | none => st1
        else st1)
      split
      · cases hcasc : extractCascadeAff v affOther with
        | none => simp [hcasc]; exact hst1
        | some e =>
          simp only [hcasc]
          refine { hst1 with casc := ?_ }
          intro c hc
          dsimp only at hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · dsimp only
            rcases hor with hv0 | ho0
            · exact Or.inl hv0
            · exact Or.inr (extractCascadeAff_sound hcasc ho0)
          · exact hst1.casc c hc'
      · exact hst1
    · rw [if_neg hr0]
      by_cases hr1 : (r == 1) = true
      · rw [if_pos hr1]
        have hreq : r = 1 := beq_iff_eq.mp hr1
        rw [hreq] at hor
        let st1 : PreState F :=
          match monicAffine affOther with
          | some (_, m) =>
              let key := (v, varsListHash m.1)
              let bs :=
                if (st.zeroGuards.getD key []).any (fun m1 => decide (m.1 = m1.1) && m.2 != m1.2) then
                  st.boolSet.insert v
                else st.boolSet
              { st with boolSet := bs, oneGuards := st.oneGuards.insert key (m :: st.oneGuards.getD key []) }
          | none => st
        have hst1 : PreSound w st1 := by
          dsimp only [st1]
          cases hm : monicAffine affOther with
          | none => simp [hm]; exact hst
          | some pm =>
            rcases pm with ⟨km, m⟩
            simp only [hm]
            have hmden := monicAffine_denote hm w
            have horm : w v = 1 ∨ affineDenote w m = 0 := by
              rcases hor with hv1 | ho0
              · exact Or.inl hv1
              · exact Or.inr (by rw [hmden.2, ho0, mul_zero])
            refine { hst with bool := ?_, oGuard := ?_ }
            · dsimp only
              split
              · rename_i hmatch
                obtain ⟨m1, hm1mem, hm1cond⟩ := List.any_eq_true.mp hmatch
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hm1cond
                have h0 := hst.zGuard (v, varsListHash m.1) m1 hm1mem
                dsimp only at h0
                apply boolSound_insert hst.bool
                rcases horm with hv1 | hm0
                · exact Or.inr hv1
                · rcases h0 with hv0 | hm10
                  · exact Or.inl hv0
                  · exfalso
                    have hce : m.2 = m1.2 := by
                      unfold affineDenote at hm0 hm10
                      rw [hm1cond.1] at hm0
                      linear_combination hm0 - hm10
                    exact hm1cond.2 hce
              · exact hst.bool
            · intro k x hx
              dsimp only at hx
              rw [Std.HashMap.getD_insert] at hx
              by_cases hk : ((v, varsListHash m.1) == k) = true
              · rw [if_pos hk] at hx
                have hkeq : (v, varsListHash m.1) = k := beq_iff_eq.mp hk
                rw [← hkeq]
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact horm
                · exact hst.oGuard (v, varsListHash m.1) x hx'
              · rw [if_neg hk] at hx
                exact hst.oGuard k x hx
        change PreSound w (if !st1.boolSet.contains v then
          match extractCascadeAff v affOther with
          | some e => { st1 with cascades := (v, true, e) :: st1.cascades }
          | none => st1
          else st1)
        split
        · cases hcasc : extractCascadeAff v affOther with
          | none => simp [hcasc]; exact hst1
          | some e =>
            simp only [hcasc]
            refine { hst1 with casc := ?_ }
            intro c hc
            dsimp only at hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · dsimp only
              rcases hor with hv1 | ho0
              · exact Or.inl hv1
              · exact Or.inr (extractCascadeAff_sound hcasc ho0)
            · exact hst1.casc c hc'
        · exact hst1
      · rw [if_neg hr1]; exact hst

private def recordPreNonMul (st : PreState F) (e : ArithExpr F) : PreState F :=
  match affineOf e with
  | some aff => { st with linAffs := aff :: st.linAffs }
  | none => st

private theorem recordPreNonMul_sound {w : Var → F} {st : PreState F} {e : ArithExpr F}
    (hst : PreSound w st) (he : e.denote w = 0) : PreSound w (recordPreNonMul st e) := by
  unfold recordPreNonMul
  cases haff : affineOf e with
  | none => simp [haff]; exact hst
  | some aff =>
    simp only [haff]
    refine { hst with linOk := ?_ }
    intro a ha
    dsimp only at ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (affineOf_denote w haff).symm.trans he
    · exact hst.linOk a ha'

private def recordPreDirect (st : PreState F) (affA affB : List (Var × F) × F) : PreState F :=
  match recordDirectBoolOpt affA affB with
  | some a =>
      let res := insertDirectBoolPair st.directBool st.directList a
      { st with directBool := res.1, directList := res.2.1, mulAffs := (affA, affB) :: st.mulAffs }
  | none =>
      { st with mulAffs := (affA, affB) :: st.mulAffs }

private theorem recordPreDirect_sound {w : Var → F} {st : PreState F}
    {affA affB : List (Var × F) × F} (hst : PreSound w st)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    PreSound w (recordPreDirect st affA affB) := by
  have hmul : ∀ p ∈ (affA, affB) :: st.mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hprod
    · exact hst.mulOk p hp'
  unfold recordPreDirect
  cases ho : recordDirectBoolOpt affA affB with
  | none => exact { hst with mulOk := hmul }
  | some a =>
    have hdb := insertDirectBoolPair_sound hst.direct hst.directList (recordDirectBoolOpt_sound ho hprod)
    exact { hst with direct := hdb.1, directList := hdb.2, mulOk := hmul }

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

private theorem recordPreConstraint_sound {w : Var → F} {st : PreState F} {c : ArithExpr F}
    (hst : PreSound w st) (hc : c.denote w = 0) : PreSound w (recordPreConstraint st c) := by
  have hc' : (peelScale c).denote w = 0 := peelScale_of_zero w c hc
  unfold recordPreConstraint
  dsimp only
  let st0 : PreState F :=
    match univarBoolVar c with
    | some v => { st with boolSet := st.boolSet.insert v }
    | none => st
  have hst0 : PreSound w st0 := by
    dsimp only [st0]
    cases hu : univarBoolVar c with
    | none => exact hst
    | some v => exact { hst with bool := boolSound_insert hst.bool (univarBoolVar_sound hu hc) }
  change PreSound w (match peelScale c with
    | .mul lhs rhs =>
        match affineOf lhs, affineOf rhs with
        | some affA, some affB =>
            if affA.1.isEmpty then
              if affA.2 != 0 then { st0 with linAffs := affB :: st0.linAffs } else st0
            else if affB.1.isEmpty then
              if affB.2 != 0 then { st0 with linAffs := affA :: st0.linAffs } else st0
            else
              let st1 := recordPreDirect st0 affA affB
              let st2 := recordHalfGuard st1 affA affB
              recordHalfGuard st2 affB affA
        | _, _ => st0
    | _ => recordPreNonMul st0 (peelScale c))
  cases hpeel : peelScale c with
  | mul lhs rhs =>
    simp only [hpeel]
    rw [hpeel] at hc'
    simp only [Scalar.Circuit.ArithExpr.denote] at hc'
    cases haffA : affineOf lhs with
    | none => simp [haffA]; exact hst0
    | some affA =>
      cases haffB : affineOf rhs with
      | none => simp [haffA, haffB]; exact hst0
      | some affB =>
        simp only [haffA, haffB]
        have hprod : affineDenote w affA * affineDenote w affB = 0 := by
          rw [← affineOf_denote w haffA, ← affineOf_denote w haffB]; exact hc'
        split
        · rename_i heA
          split
          · rename_i hneA
            have hA0 : affA.1 = [] := List.isEmpty_iff.mp heA
            have hne : affA.2 ≠ 0 := bne_iff_ne.mp hneA
            have hAeq : affineDenote w affA = affA.2 := by simp [affineDenote, hA0]
            rw [hAeq] at hprod
            have hB0 := (mul_eq_zero.mp hprod).resolve_left hne
            refine { hst0 with linOk := ?_ }
            intro a ha; dsimp only at ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact hB0
            · exact hst0.linOk a ha'
          · exact hst0
        · split
          · rename_i heB
            split
            · rename_i hneB
              have hB0 : affB.1 = [] := List.isEmpty_iff.mp heB
              have hne : affB.2 ≠ 0 := bne_iff_ne.mp hneB
              have hBeq : affineDenote w affB = affB.2 := by simp [affineDenote, hB0]
              rw [hBeq] at hprod
              have hA0 := (mul_eq_zero.mp hprod).resolve_right hne
              refine { hst0 with linOk := ?_ }
              intro a ha; dsimp only at ha
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact hA0
              · exact hst0.linOk a ha'
            · exact hst0
          · have hst1 := recordPreDirect_sound hst0 hprod
            have hst2 := recordHalfGuard_sound hst1 hprod
            exact recordHalfGuard_sound hst2 (by rw [mul_comm]; exact hprod)
  | const _ | var _ | add _ _ | sub _ _ =>
    simp only [hpeel]
    exact recordPreNonMul_sound hst0 (hpeel ▸ hc')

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

private theorem cascadePass_sound {w : Var → F} :
    ∀ (cands rem : List (Var × Bool × (List (Var × F) × F)))
      (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F)) (changed : Bool),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ c ∈ cands, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2) →
      (∀ c ∈ rem, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2) →
      let res := cascadePass boolSet db dbl cands rem changed
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        (∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1) ∧
        ∀ c ∈ res.2.2.2.1, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  | [], rem, boolSet, db, dbl, changed, hb, hdb, hdbl, _, hrem => ⟨hb, hdb, hdbl, hrem⟩
  | (v, isOne, e) :: rest, rem, boolSet, db, dbl, changed, hb, hdb, hdbl, hcands, hrem => by
      dsimp only [cascadePass]
      have hcur := hcands (v, isOne, e) (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2 :=
        fun c hc => hcands c (List.mem_cons_of_mem _ hc)
      by_cases hk : isKnownBoolAff boolSet db e = true
      · rw [if_pos hk]
        have he01 := isKnownBoolAff_sound hb hdb hk
        dsimp only at hcur
        have hv01 : w v = 0 ∨ w v = 1 := by
          cases isOne with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcur
            rcases hcur with hv0 | hve
            · exact Or.inl hv0
            · rw [hve]; exact he01
          | true =>
            simp only [↓reduceIte] at hcur
            rcases hcur with hv1 | hve
            · exact Or.inr hv1
            · rw [hve]; exact he01
        have hder01 : affineDenote w (if isOne then affVarSub v e else affSubVar e v) = 0 ∨
            affineDenote w (if isOne then affVarSub v e else affSubVar e v) = 1 := by
          cases isOne with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcur ⊢
            rw [affSubVar_denote]
            rcases hcur with hv0 | hve
            · rw [hv0, sub_zero]; exact he01
            · rw [hve, sub_self]; exact Or.inl rfl
          | true =>
            simp only [↓reduceIte] at hcur ⊢
            rw [affVarSub_denote]
            rcases hcur with hv1 | hve
            · rw [hv1]
              rcases he01 with h0 | h1
              · rw [h0, sub_zero]; exact Or.inr rfl
              · rw [h1, sub_self]; exact Or.inl rfl
            · rw [hve, sub_self]; exact Or.inl rfl
        have hdb' := insertDirectBoolPair_sound hdb hdbl hder01
        exact cascadePass_sound rest rem (boolSet.insert v) _ _ true
          (boolSound_insert hb hv01) hdb'.1 hdb'.2 hrest hrem
      · rw [if_neg hk]
        exact cascadePass_sound rest ((v, isOne, e) :: rem) boolSet db dbl changed hb hdb hdbl hrest
          (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hcur
            · exact hrem c hc')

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

private theorem runCascades_sound {w : Var → F} :
    ∀ (fuel : Nat) (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F))
      (cands : List (Var × Bool × (List (Var × F) × F))),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ c ∈ cands, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2) →
      let res := runCascades fuel boolSet db dbl cands
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        (∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1) ∧
        ∀ c ∈ res.2.2.2, (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  | 0, _, _, _, _, hb, hdb, hdbl, hcands => ⟨hb, hdb, hdbl, hcands⟩
  | _ + 1, _, _, _, [], hb, hdb, hdbl, hcands => ⟨hb, hdb, hdbl, hcands⟩
  | fuel + 1, boolSet, db, dbl, c :: rest, hb, hdb, hdbl, hcands => by
      unfold runCascades
      have hpass := cascadePass_sound (c :: rest) [] boolSet db dbl false hb hdb hdbl hcands
        (fun _ h => by cases h)
      dsimp only at hpass ⊢
      split
      · exact runCascades_sound fuel _ _ _ _ hpass.1 hpass.2.1 hpass.2.2.1 hpass.2.2.2
      · exact ⟨hpass.1, hpass.2.1, hpass.2.2.1, hpass.2.2.2⟩

private structure PreResult (F : Type) where
  boolSet : Std.HashSet Var
  directBool : Std.HashMap UInt64 (List (List (Var × F) × F))
  directList : List (List (Var × F) × F)
  cascades : List (Var × Bool × (List (Var × F) × F))
  linAffs : List (List (Var × F) × F)
  mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))

private structure PreResultSound (w : Var → F) (r : PreResult F) : Prop where
  bool : BoolSound w r.boolSet
  direct : DirectBoolSound w r.directBool
  directList : ∀ a ∈ r.directList, affineDenote w a = 0 ∨ affineDenote w a = 1
  casc : ∀ c ∈ r.cascades,
    (if c.2.1 then w c.1 = 1 else w c.1 = 0) ∨ w c.1 = affineDenote w c.2.2
  linOk : ∀ a ∈ r.linAffs, affineDenote w a = 0
  mulOk : ∀ p ∈ r.mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0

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

private theorem collectBoolAndPre_sound {cs : List (ArithExpr F)} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w) :
    PreResultSound w (collectBoolAndPre cs) := by
  unfold collectBoolAndPre
  dsimp only
  let init : PreState F :=
    { boolSet := {}, directBool := {}, directList := [], zeroGuards := {}, oneGuards := {},
      cascades := [], linAffs := [], mulAffs := [] }
  have hfold : ∀ (ds : List (ArithExpr F)) (acc : PreState F),
      PreSound w acc → Scalar.Circuit.Satisfies ds w →
      PreSound w (ds.foldl recordPreConstraint acc) := by
    intro ds
    induction ds with
    | nil => intro acc hacc _; exact hacc
    | cons c rest ih =>
        intro acc hacc hsat
        exact ih _ (recordPreConstraint_sound hacc (hsat c (List.mem_cons_self ..)))
          (fun d hd => hsat d (List.mem_cons_of_mem _ hd))
  have hinit : PreSound w init :=
    { bool := boolSound_empty w
      direct := fun _ _ h => by simp [init] at h
      directList := fun _ h => by cases h
      zGuard := fun _ _ h => by simp [init] at h
      oGuard := fun _ _ h => by simp [init] at h
      casc := fun _ h => by cases h
      linOk := fun _ h => by cases h
      mulOk := fun _ h => by cases h }
  have hst := hfold cs init hinit sat
  have hcas := runCascades_sound (min (cs.foldl recordPreConstraint init).cascades.length 128)
    _ _ _ _ hst.bool hst.direct hst.directList hst.casc
  exact {
    bool := hcas.1
    direct := hcas.2.1
    directList := hcas.2.2.1
    casc := hcas.2.2.2
    linOk := hst.linOk
    mulOk := hst.mulOk }

/-! ### Universal Prefix-Zero Chain Theorem

Given affine forms `P₀, b₀, …, b_{k-1}` where `P_{i+1} = P_i + b_i` and `b_i · P_i = 0`,
the family `[b_{k-1}, …, b₀, P₀]` is pairwise orthogonal in any field `F` with zero
booleanity assumptions on `P₀` or any `b_i`, and sums to `P_k`. -/

private def PairwiseOrtho (w : Var → F) : List (List (Var × F) × F) → Prop
  | [] => True
  | x :: rest => (∀ y ∈ rest, affineDenote w x = 0 ∨ affineDenote w y = 0) ∧ PairwiseOrtho w rest

omit [DecidableEq F] in
private theorem sum_eq_of_mem_pairwiseOrtho {w : Var → F} :
    ∀ {xs : List (List (Var × F) × F)} {x : List (Var × F) × F},
      PairwiseOrtho w xs → x ∈ xs → affineDenote w x ≠ 0 →
      (xs.map (affineDenote w)).sum = affineDenote w x
  | [], _, _, hx, _ => by cases hx
  | a :: rest, x, ⟨ha, hrest⟩, hx, hne => by
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hrest0 : (rest.map (affineDenote w)).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact (ha z hz).resolve_left hne
        rw [hrest0, add_zero]
      · have ha0 : affineDenote w a = 0 := (ha x hx').resolve_right hne
        rw [ha0, zero_add]
        exact sum_eq_of_mem_pairwiseOrtho hrest hx' hne

private theorem pairwiseOrtho_cons {w : Var → F}
    {xs : List (List (Var × F) × F)} {P b : List (Var × F) × F}
    (ho : PairwiseOrtho w xs)
    (hsum : affineDenote w P = (xs.map (affineDenote w)).sum)
    (hor : affineDenote w P = 0 ∨ affineDenote w b = 0) :
    PairwiseOrtho w (b :: xs) ∧
      affineDenote w (addAff P b) = ((b :: xs).map (affineDenote w)).sum := by
  refine ⟨⟨?_, ho⟩, ?_⟩
  · intro y hy
    by_cases hb0 : affineDenote w b = 0
    · exact Or.inl hb0
    · have hP0 : affineDenote w P = 0 := hor.resolve_right hb0
      right
      by_contra hyne
      have hyeq := sum_eq_of_mem_pairwiseOrtho ho hy hyne
      exact hyne (hyeq.symm.trans (hsum.symm.trans hP0))
  · rw [addAff_denote, hsum, List.map_cons, List.sum_cons, add_comm]

omit [DecidableEq F] in
private theorem pairwiseOrtho_mem_eq_zero_or_sum {w : Var → F}
    {xs : List (List (Var × F) × F)} {P x : List (Var × F) × F}
    (ho : PairwiseOrtho w xs)
    (hsum : affineDenote w P = (xs.map (affineDenote w)).sum)
    (hx : x ∈ xs) :
    affineDenote w x = 0 ∨ affineDenote w x = affineDenote w P := by
  by_cases hx0 : affineDenote w x = 0
  · exact Or.inl hx0
  · exact Or.inr ((sum_eq_of_mem_pairwiseOrtho ho hx hx0).symm.trans hsum.symm)

omit [DecidableEq F] in
private theorem pairwiseOrtho_map_negAff {w : Var → F} :
    ∀ {xs : List (List (Var × F) × F)},
      PairwiseOrtho w xs → PairwiseOrtho w (xs.map negAff)
  | [], _ => trivial
  | a :: rest, ⟨ha, hrest⟩ => by
      refine ⟨?_, pairwiseOrtho_map_negAff hrest⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [negAff_denote, negAff_denote, neg_eq_zero, neg_eq_zero]
      exact ha z hz

omit [DecidableEq F] in
private theorem map_negAff_sum (w : Var → F) :
    ∀ xs : List (List (Var × F) × F),
      ((xs.map negAff).map (affineDenote w)).sum = -(xs.map (affineDenote w)).sum
  | [] => by simp
  | x :: rest => by
      simp only [List.map_cons, List.sum_cons, negAff_denote, map_negAff_sum w rest]
      ring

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

private theorem orientedEdgesOf_sound {w : Var → F} {affA affB : List (Var × F) × F}
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    ∀ e ∈ orientedEdgesOf affA affB, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 := by
  have hor : affineDenote w (canonAff affA) = 0 ∨ affineDenote w (canonAff affB) = 0 := by
    rcases mul_eq_zero.mp hprod with hl | hr
    · exact Or.inl ((canonAff_zero_iff w affA).mpr hl)
    · exact Or.inr ((canonAff_zero_iff w affB).mpr hr)
  intro e he
  unfold orientedEdgesOf at he
  have hmem := (List.mem_filter.mp he).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [negAff_denote, neg_eq_zero]
  · exact hor
  · exact hor
  · exact hor
  · exact hor
  · exact hor.symm
  · exact hor.symm
  · exact hor.symm
  · exact hor.symm

private def allOrientedEdges (mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))) :
    List ((List (Var × F) × F) × (List (Var × F) × F)) :=
  mulAffs.foldl (fun acc p => orientedEdgesOf p.1 p.2 ++ acc) []

private theorem allOrientedEdges_sound {w : Var → F}
    {mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hmul : ∀ p ∈ mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0) :
    ∀ e ∈ allOrientedEdges mulAffs, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 := by
  unfold allOrientedEdges
  suffices ∀ (ms : List ((List (Var × F) × F) × (List (Var × F) × F)))
      (acc : List ((List (Var × F) × F) × (List (Var × F) × F))),
      (∀ p ∈ ms, affineDenote w p.1 * affineDenote w p.2 = 0) →
      (∀ e ∈ acc, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) →
      ∀ e ∈ ms.foldl (fun acc p => orientedEdgesOf p.1 p.2 ++ acc) acc,
        affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 by
    exact this mulAffs [] hmul (fun _ h => by cases h)
  intro ms
  induction ms with
  | nil => intro acc _ hacc; exact hacc
  | cons p rest ih =>
      intro acc hms hacc
      apply ih (orientedEdgesOf p.1 p.2 ++ acc)
        (fun q hq => hms q (List.mem_cons_of_mem _ hq))
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · exact orientedEdgesOf_sound (hms p (List.mem_cons_self ..)) e he1
      · exact hacc e he2

private def insertPrefixEdge
    (M : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (e : (List (Var × F) × F) × (List (Var × F) × F)) :
    Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))) :=
  let h := affineHash e.1
  M.insert h (e :: M.getD h [])

private def buildPrefixEdgeMap (edges : List ((List (Var × F) × F) × (List (Var × F) × F))) :
    Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))) :=
  edges.foldl insertPrefixEdge {}

private theorem buildPrefixEdgeMap_sound {w : Var → F}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    EdgeMapSound w (buildPrefixEdgeMap edges) := by
  unfold buildPrefixEdgeMap
  suffices ∀ (es : List ((List (Var × F) × F) × (List (Var × F) × F)))
      (acc : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))),
      (∀ e ∈ es, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) →
      EdgeMapSound w acc → EdgeMapSound w (es.foldl insertPrefixEdge acc) by
    exact this edges {} hedges (fun _ _ h => by simp at h)
  intro es
  induction es with
  | nil => intro acc _ hacc; exact hacc
  | cons e rest ih =>
      intro acc hes hacc
      apply ih _ (fun x hx => hes x (List.mem_cons_of_mem _ hx))
      intro k x hx
      unfold insertPrefixEdge at hx
      dsimp only at hx
      rw [Std.HashMap.getD_insert] at hx
      by_cases hk : (affineHash e.1 == k) = true
      · rw [if_pos hk] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hes x (List.mem_cons_self ..)
        · exact hacc (affineHash e.1) x hx'
      · rw [if_neg hk] at hx
        exact hacc k x hx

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

omit [Field F] [DecidableEq F] in
private theorem chooseBestAux_mem {α : Type} (score : α → Nat) :
    ∀ (xs : List α) (best : α) (bestS : Nat),
      chooseBestAux score best bestS xs = best ∨ chooseBestAux score best bestS xs ∈ xs
  | [], _, _ => Or.inl rfl
  | x :: rest, best, bestS => by
      unfold chooseBestAux
      dsimp only
      split
      · rcases chooseBestAux_mem score rest x (score x) with h | h
        · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases chooseBestAux_mem score rest best bestS with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

private def chooseBestFrom {α : Type} (score : α → Nat) : List α → Option α
  | [] => none
  | x :: rest => some (chooseBestAux score x (score x) rest)

omit [Field F] [DecidableEq F] in
private theorem chooseBestFrom_mem {α : Type} (score : α → Nat) {xs : List α} {e : α}
    (h : chooseBestFrom score xs = some e) : e ∈ xs := by
  cases xs with
  | nil => simp [chooseBestFrom] at h
  | cons x rest =>
    simp only [chooseBestFrom, Option.some.injEq] at h
    subst h
    rcases chooseBestAux_mem score rest x (score x) with heq | hmem
    · rw [heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ hmem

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

private theorem chooseNextStep_mem
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    {P b P' : List (Var × F) × F} {localVis : Std.HashSet UInt64}
    (h : chooseNextStep edgeMap isBoolAff P localVis = some (b, P')) :
    (P, b) ∈ edgeMap.getD (affineHash P) [] ∧ P' = addAff P b := by
  unfold chooseNextStep at h
  dsimp only at h
  obtain ⟨e, hemem, hres⟩ := List.mem_filterMap.mp (chooseBestFrom_mem _ h)
  by_cases heq1 : decide (e.1 = P) = true
  · have he1 : e.1 = P := of_decide_eq_true heq1
    simp only [heq1, ↓reduceIte] at hres
    split at hres
    · cases hres
    · simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have heq : e = (P, e.2) := Prod.ext he1 rfl
      exact ⟨heq ▸ hemem, rfl⟩
  · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at hres
    cases hres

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

private theorem walkChain_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    (hedge : EdgeMapSound w edgeMap) :
    ∀ (fuel : Nat) (P : List (Var × F) × F) (xs : List (List (Var × F) × F))
      (localVis : Std.HashSet UInt64) (hs : List UInt64),
      PairwiseOrtho w xs →
      affineDenote w P = (xs.map (affineDenote w)).sum →
      let res := walkChain edgeMap isBoolAff fuel P xs localVis hs
      PairwiseOrtho w res.1 ∧ affineDenote w res.2.1 = (res.1.map (affineDenote w)).sum
  | 0, _, _, _, _, ho, hsum => ⟨ho, hsum⟩
  | fuel + 1, P, xs, localVis, hs, ho, hsum => by
      unfold walkChain
      cases hch : chooseNextStep edgeMap isBoolAff P localVis with
      | none => exact ⟨ho, hsum⟩
      | some pair =>
        rcases pair with ⟨b, P'⟩
        obtain ⟨hmem, rfl⟩ := chooseNextStep_mem hch
        have hor := hedge (affineHash P) (P, b) hmem
        have hstep := pairwiseOrtho_cons ho hsum hor
        exact walkChain_sound hedge fuel (addAff P b) (b :: xs) _ _ hstep.1 hstep.2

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

private theorem collectChainStarts_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    (hedge : EdgeMapSound w edgeMap) :
    ∀ (cands : List ((List (Var × F) × F) × (List (Var × F) × F)))
      (budget : Nat) (gVis : Std.HashSet UInt64)
      (acc : List (List (List (Var × F) × F) × (List (Var × F) × F))),
      (∀ e ∈ cands, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) →
      (∀ ch ∈ acc, PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum) →
      ∀ ch ∈ collectChainStarts edgeMap isBoolAff cands budget gVis acc,
        PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum
  | [], _, _, _, _, hacc => hacc
  | _ :: _, 0, _, _, _, hacc => hacc
  | (P0, b0) :: rest, budget + 1, gVis, acc, hcands, hacc => by
      unfold collectChainStarts
      dsimp only
      have hrest : ∀ e ∈ rest, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0 :=
        fun e he => hcands e (List.mem_cons_of_mem _ he)
      split
      · exact collectChainStarts_sound hedge rest (budget + 1) gVis acc hrest hacc
      · split
        · have hor0 := hcands (P0, b0) (List.mem_cons_self ..)
          have hbase : PairwiseOrtho w [b0, P0] := by
            simpa [PairwiseOrtho] using hor0.symm
          have hsum0 : affineDenote w (addAff P0 b0) = ([b0, P0].map (affineDenote w)).sum := by
            rw [addAff_denote]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            ring
          have hwalk := walkChain_sound (isBoolAff := isBoolAff) hedge 256 (addAff P0 b0) [b0, P0]
            ((({} : Std.HashSet UInt64).insert (affineHash P0)).insert (affineHash (addAff P0 b0)))
            [affineHash (addAff P0 b0), affineHash (negAff (addAff P0 b0))] hbase hsum0
          apply collectChainStarts_sound hedge rest budget _ _ hrest
          intro ch hch
          rcases List.mem_cons.mp hch with rfl | hch'
          · exact hwalk
          · exact hacc ch hch'
        · exact collectChainStarts_sound hedge rest (budget + 1) gVis acc hrest hacc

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

private theorem collectPrefixChains_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {isBoolAff : (List (Var × F) × F) → Bool}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hedge : EdgeMapSound w edgeMap)
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    ∀ ch ∈ collectPrefixChains edgeMap isBoolAff edges,
      PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum := by
  unfold collectPrefixChains
  apply collectChainStarts_sound hedge
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hedges e (List.mem_filter.mp h1).1
    · exact hedges e h2
  · intro _ h; cases h

private def insertBoolFromAff (boolSet : Std.HashSet Var)
    (x : List (Var × F) × F) : Std.HashSet Var × Bool :=
  match x.1 with
  | [(v, k)] =>
      if (k == 1 && x.2 == 0) || (k == -1 && x.2 == 1) then
        if boolSet.contains v then (boolSet, false)
        else (boolSet.insert v, true)
      else (boolSet, false)
  | _ => (boolSet, false)

private theorem insertBoolFromAff_sound {w : Var → F}
    {boolSet : Std.HashSet Var} {x : List (Var × F) × F}
    (hb : BoolSound w boolSet) (hx01 : affineDenote w x = 0 ∨ affineDenote w x = 1) :
    BoolSound w (insertBoolFromAff boolSet x).1 := by
  unfold insertBoolFromAff
  cases hx1 : x.1 with
  | nil => exact hb
  | cons hd tl =>
    rcases hd with ⟨v, k⟩
    cases tl with
    | cons _ _ => exact hb
    | nil =>
      dsimp only
      split
      · rename_i hc
        split
        · exact hb
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          apply boolSound_insert hb
          unfold affineDenote at hx01
          rw [hx1] at hx01
          rcases hc with ⟨rfl, hx2⟩ | ⟨rfl, hx2⟩
          · rw [hx2] at hx01
            simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] using hx01
          · rw [hx2] at hx01
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_one_mul] at hx01
            rcases hx01 with h0 | h1
            · right; linear_combination -h0
            · left; linear_combination -h1
      · exact hb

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

private theorem applyBoolAffList_sound {w : Var → F} :
    ∀ (xs : List (List (Var × F) × F)) (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F)) (changed : Bool),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ x ∈ xs, affineDenote w x = 0 ∨ affineDenote w x = 1) →
      let res := applyBoolAffList boolSet db dbl changed xs
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        ∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1
  | [], _, _, _, _, hb, hdb, hdbl, _ => ⟨hb, hdb, hdbl⟩
  | x :: rest, boolSet, db, dbl, changed, hb, hdb, hdbl, hxs => by
      unfold applyBoolAffList
      have hx01 := hxs x (List.mem_cons_self ..)
      have hdb' := insertDirectBoolPair_sound hdb hdbl hx01
      have hbs' := insertBoolFromAff_sound hb hx01
      have hrest : ∀ y ∈ rest, affineDenote w y = 0 ∨ affineDenote w y = 1 :=
        fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      exact applyBoolAffList_sound rest _ _ _ _ hbs' hdb'.1 hdb'.2 hrest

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

private theorem applyPrefixBoolChains_sound {w : Var → F} :
    ∀ (chains : List (List (List (Var × F) × F) × (List (Var × F) × F)))
      (boolSet : Std.HashSet Var)
      (db : Std.HashMap UInt64 (List (List (Var × F) × F)))
      (dbl : List (List (Var × F) × F)) (changed : Bool),
      BoolSound w boolSet → DirectBoolSound w db →
      (∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      (∀ ch ∈ chains, PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum) →
      let res := applyPrefixBoolChains chains boolSet db dbl changed
      BoolSound w res.1 ∧ DirectBoolSound w res.2.1 ∧
        ∀ a ∈ res.2.2.1, affineDenote w a = 0 ∨ affineDenote w a = 1
  | [], _, _, _, _, hb, hdb, hdbl, _ => ⟨hb, hdb, hdbl⟩
  | (xs, Pend) :: rest, boolSet, db, dbl, changed, hb, hdb, hdbl, hch => by
      unfold applyPrefixBoolChains
      have hcur := hch (xs, Pend) (List.mem_cons_self ..)
      have hrest : ∀ ch ∈ rest,
          PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum :=
        fun ch hc => hch ch (List.mem_cons_of_mem _ hc)
      by_cases h1 : isKnownBoolAff boolSet db Pend = true
      · rw [if_pos h1]
        have hP01 := isKnownBoolAff_sound hb hdb h1
        have hxs : ∀ x ∈ xs, affineDenote w x = 0 ∨ affineDenote w x = 1 := by
          intro x hx
          rcases pairwiseOrtho_mem_eq_zero_or_sum hcur.1 hcur.2 hx with h0 | heq
          · exact Or.inl h0
          · rw [heq]; exact hP01
        have hr := applyBoolAffList_sound xs boolSet db dbl changed hb hdb hdbl hxs
        exact applyPrefixBoolChains_sound rest _ _ _ _ hr.1 hr.2.1 hr.2.2 hrest
      · rw [if_neg h1]
        by_cases h2 : isKnownBoolAff boolSet db (negAff Pend) = true
        · rw [if_pos h2]
          have hP01 := isKnownBoolAff_sound hb hdb h2
          have hno := pairwiseOrtho_map_negAff hcur.1
          have hnsum : affineDenote w (negAff Pend) = ((xs.map negAff).map (affineDenote w)).sum := by
            rw [negAff_denote, map_negAff_sum, hcur.2]
          have hxs : ∀ x ∈ xs.map negAff, affineDenote w x = 0 ∨ affineDenote w x = 1 := by
            intro x hx
            rcases pairwiseOrtho_mem_eq_zero_or_sum hno hnsum hx with h0 | heq
            · exact Or.inl h0
            · rw [heq]; exact hP01
          have hr := applyBoolAffList_sound (xs.map negAff) boolSet db dbl changed hb hdb hdbl hxs
          exact applyPrefixBoolChains_sound rest _ _ _ _ hr.1 hr.2.1 hr.2.2 hrest
        · rw [if_neg h2]
          exact applyPrefixBoolChains_sound rest boolSet db dbl changed hb hdb hdbl hrest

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

private theorem refineBoolWithPrefixChains_sound {w : Var → F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))}
    (hedge : EdgeMapSound w edgeMap)
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    ∀ (fuel : Nat) (pre : PreResult F),
      PreResultSound w pre →
      PreResultSound w (refineBoolWithPrefixChains edgeMap edges fuel pre)
  | 0, _, hpre => hpre
  | fuel + 1, pre, hpre => by
      unfold refineBoolWithPrefixChains
      dsimp only
      have hchains := collectPrefixChains_sound (isBoolAff := isKnownBoolAff pre.boolSet pre.directBool)
        hedge hedges
      have hr := applyPrefixBoolChains_sound _ pre.boolSet pre.directBool pre.directList false
        hpre.bool hpre.direct hpre.directList hchains
      split
      · have hcas := runCascades_sound (min pre.cascades.length 128) _ _ _ pre.cascades
          hr.1 hr.2.1 hr.2.2 hpre.casc
        exact refineBoolWithPrefixChains_sound hedge hedges fuel _
          { bool := hcas.1, direct := hcas.2.1, directList := hcas.2.2.1,
            casc := hcas.2.2.2, linOk := hpre.linOk, mulOk := hpre.mulOk }
      · exact { hpre with bool := hr.1, direct := hr.2.1, directList := hr.2.2 }

/-- Record direct boolean affine forms from `affA · affB = 0` into `Facts`. -/
private def recordDirectBool (f : Facts F) (affA affB : List (Var × F) × F) : Facts F :=
  match recordDirectBoolOpt affA affB with
  | some a => f.addDirectBool a
  | none => f

private theorem recordDirectBool_sound {w : Var → F} {f : Facts F}
    {affA affB : List (Var × F) × F} (hf : FactsSound w f)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    FactsSound w (recordDirectBool f affA affB) := by
  unfold recordDirectBool
  cases ho : recordDirectBoolOpt affA affB with
  | none => exact hf
  | some a => exact hf.addDirectBool_sound (recordDirectBoolOpt_sound ho hprod)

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

private theorem recordLinearFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {aff : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) (hzero : affineDenote w aff = 0) :
    FactsSound w (recordLinearFacts boolSet f aff) := by
  unfold recordLinearFacts
  cases huni : uniformOf aff with
  | some pair =>
    rcases pair with ⟨vs, r⟩
    simp only [huni]
    split
    · rename_i hall
      have hbits : ∀ v ∈ vs, w v = 0 ∨ w v = 1 :=
        fun v hv => hb v ((List.all_eq_true.mp hall) v hv)
      obtain ⟨hnd, hsumEq⟩ := uniformOf_sound huni
      have hsum : (vs.map w).sum = r := hsumEq w hzero
      let f1 := if noRootFrom 1 vs.length r then f.addForcedVars vs else f
      have hf1 : FactsSound w f1 := by
        dsimp only [f1]; split
        · rename_i hno1
          apply hf.addForcedVars_sound
          intro v hv
          rcases hbits v hv with h0 | h1
          · exact h0
          · exact False.elim (sum_ne_of_one_mem hnd hbits hno1 hv h1 hsum)
        · exact hf
      change FactsSound w (if noRootFrom 2 (vs.length - 1) r then f1.addClique vs else f1)
      split
      · rename_i hno2
        apply hf1.addClique_sound
        intro x hx y hy hne ⟨hx1, hy1⟩
        exact sum_ne_of_two_mem hnd hbits hno2 hx hy hne hx1 hy1 hsum
      · exact hf1
    · exact hf
  | none =>
    simp only [huni]
    cases hsemi : semiUniformOf aff with
    | none =>
      simp only [hsemi]
      split
      · have hca0 : affineDenote w (canonAff aff) = 0 := (canonAff_zero_iff w aff).mpr hzero
        have hnca0 : affineDenote w (negAff (canonAff aff)) = 0 := by
          rw [negAff_denote, hca0, neg_zero]
        exact (hf.addDirectBool_sound (Or.inl hca0)).addDirectBool_sound (Or.inl hnca0)
      · exact hf
    | some triple =>
      rcases triple with ⟨p, C, r⟩
      simp only [hsemi]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
        obtain ⟨⟨rfl, hbp⟩, hbc⟩ := hcond
        have hwp : w p = 0 ∨ w p = 1 := hb p hbp
        have hbitsC : ∀ v ∈ C, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbc v hv)
        obtain ⟨hndC, hdiff⟩ := semiUniformOf_sound hsemi
        have hsumEq : (C.map w).sum = w p := (sub_eq_zero.mp (hdiff w hzero)).symm
        let f1 := if noRootFrom 1 C.length (0 : F) then f.addImpls C p else f
        have hf1 : FactsSound w f1 := by
          dsimp only [f1]
          split
          · rename_i hno1
            apply hf.addImpls_sound
            intro c hc hc1
            rcases hwp with hp0 | hp1
            · rw [hp0] at hsumEq
              exact False.elim (sum_ne_of_one_mem hndC hbitsC hno1 hc hc1 hsumEq)
            · exact hp1
          · exact hf
        let f2 := match C with | [q] => f1.addImpls [p] q | _ => f1
        have hf2 : FactsSound w f2 := by
          dsimp only [f2]
          cases hC : C with
          | nil => exact hf1
          | cons q rest =>
            cases rest with
            | cons _ _ => exact hf1
            | nil =>
              apply hf1.addImpls_sound
              intro c hc hc1
              simp only [List.mem_singleton] at hc; subst hc
              simp only [hC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero] at hsumEq
              exact hsumEq.trans hc1
        change FactsSound w (if C.length ≥ 2 && noRootFrom 2 (C.length - 1) (0 : F) &&
            noRootFrom 2 (C.length - 1) (1 : F) then f2.addClique C else f2)
        split
        · rename_i hclq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hclq
          obtain ⟨⟨_, hno0⟩, hno1⟩ := hclq
          apply hf2.addClique_sound
          intro x hx y hy hne ⟨hx1, hy1⟩
          rcases hwp with hp0 | hp1
          · rw [hp0] at hsumEq
            exact sum_ne_of_two_mem hndC hbitsC hno0 hx hy hne hx1 hy1 hsumEq
          · rw [hp1] at hsumEq
            exact sum_ne_of_two_mem hndC hbitsC hno1 hx hy hne hx1 hy1 hsumEq
        · exact hf2
      · exact hf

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

private theorem recordUniformProdFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {affA affB : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    FactsSound w (recordUniformProdFacts boolSet f affA affB) := by
  unfold recordUniformProdFacts
  cases huniA : uniformOf affA with
  | none => simp [huniA]; exact hf
  | some pairA =>
    cases huniB : uniformOf affB with
    | none => simp [huniA, huniB]; exact hf
    | some pairB =>
      rcases pairA with ⟨A, ra⟩
      rcases pairB with ⟨B, rb⟩
      simp only [huniA, huniB]
      by_cases hall : (A.all boolSet.contains && B.all boolSet.contains) = true
      · rw [if_pos hall]
        simp only [Bool.and_eq_true, List.all_eq_true] at hall
        have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hall.1 v hv)
        have hbitsB : ∀ v ∈ B, w v = 0 ∨ w v = 1 := fun v hv => hb v (hall.2 v hv)
        obtain ⟨hndA, hsumA⟩ := uniformOf_sound huniA
        obtain ⟨hndB, hsumB⟩ := uniformOf_sound huniB
        have hor : (A.map w).sum = ra ∨ (B.map w).sum = rb := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hsumA w hl)
          · exact Or.inr (hsumB w hr)
        let f1 :=
          if A == B && noRootFrom 1 A.length ra && noRootFrom 1 A.length rb then
            f.addForcedVars A
          else f
        have hf1 : FactsSound w f1 := by
          dsimp only [f1]; split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, hnoA⟩, hnoB⟩ := hc
            apply hf.addForcedVars_sound
            intro v hv
            rcases hbitsA v hv with h0 | h1
            · exact h0
            · rcases hor with hA | hB
              · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoA hv h1 hA)
              · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoB hv h1 hB)
          · exact hf
        let f2 :=
          if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then
            f1.addForcedVars (intersectSorted A B)
          else f1
        have hf2 : FactsSound w f2 := by
          dsimp only [f2]; split
          · rename_i hc; simp only [Bool.and_eq_true] at hc
            apply hf1.addForcedVars_sound
            intro v hv
            obtain ⟨hvA, hvB⟩ := intersectSorted_mem hv
            rcases hbitsA v hvA with h0 | h1
            · exact h0
            · rcases hor with hA | hB
              · exact False.elim (sum_ne_of_one_mem hndA hbitsA hc.1 hvA h1 hA)
              · exact False.elim (sum_ne_of_one_mem hndB hbitsB hc.2 hvB h1 hB)
          · exact hf1
        let f3 :=
          if A == B && noRootFrom 2 (A.length - 1) ra && noRootFrom 2 (A.length - 1) rb then
            f2.addClique A
          else f2
        have hf3 : FactsSound w f3 := by
          dsimp only [f3]; split
          · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, hnoA⟩, hnoB⟩ := hc
            apply hf2.addClique_sound
            intro x hx y hy hne ⟨hx1, hy1⟩
            rcases hor with hA | hB
            · exact sum_ne_of_two_mem hndA hbitsA hnoA hx hy hne hx1 hy1 hA
            · exact sum_ne_of_two_mem hndA hbitsA hnoB hx hy hne hx1 hy1 hB
          · exact hf2
        let f4 := match B with
          | [b] => if noRootFrom 1 A.length ra && rb == 1 then f3.addImpls A b else f3
          | _ => f3
        have hf4 : FactsSound w f4 := by
          dsimp only [f4]
          cases hB : B with
          | nil => simp [hB]; exact hf3
          | cons b brest =>
            cases brest with
            | cons _ _ => simp [hB]; exact hf3
            | nil =>
              simp only [hB]
              split
              · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                apply hf3.addImpls_sound
                intro a ha ha1
                rcases hor with hA | hBeq
                · exact False.elim (sum_ne_of_one_mem hndA hbitsA hc.1 ha ha1 hA)
                · simp only [hB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    add_zero, hc.2] at hBeq
                  exact hBeq
              · exact hf3
        let f5 := match A with
          | [a] => if noRootFrom 1 B.length rb && ra == 1 then f4.addImpls B a else f4
          | _ => f4
        have hf5 : FactsSound w f5 := by
          dsimp only [f5]
          cases hA : A with
          | nil => simp [hA]; exact hf4
          | cons a arest =>
            cases arest with
            | cons _ _ => simp [hA]; exact hf4
            | nil =>
              simp only [hA]
              split
              · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
                apply hf4.addImpls_sound
                intro b hb hb1
                rcases hor with hAeq | hB
                · simp only [hA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    add_zero, hc.2] at hAeq
                  exact hAeq
                · exact False.elim (sum_ne_of_one_mem hndB hbitsB hc.1 hb hb1 hB)
              · exact hf4
        change FactsSound w (if A.length * B.length ≤ 4096 || A.length == 1 || B.length == 1 then
          let f6 := if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then f5.addExclPairs A B else f5
          let f7 := if noRootFrom 1 A.length ra && noRootFrom 2 (B.length - 1) rb && isSubsetSorted A B then
            f6.addExclPairs A B else f6
          if noRootFrom 1 B.length rb && noRootFrom 2 (A.length - 1) ra && isSubsetSorted B A then
            f7.addExclPairs B A else f7
          else f5)
        by_cases hsz : (A.length * B.length ≤ 4096 || A.length == 1 || B.length == 1) = true
        · rw [if_pos hsz]
          let f6 :=
            if noRootFrom 1 A.length ra && noRootFrom 1 B.length rb then
              f5.addExclPairs A B
            else f5
          have hf6 : FactsSound w f6 := by
            dsimp only [f6]; split
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              apply hf5.addExclPairs_sound
              intro x hx y hy _ ⟨hx1, hy1⟩
              rcases hor with hA | hB
              · exact sum_ne_of_one_mem hndA hbitsA hc.1 hx hx1 hA
              · exact sum_ne_of_one_mem hndB hbitsB hc.2 hy hy1 hB
            · exact hf5
          let f7 :=
            if noRootFrom 1 A.length ra && noRootFrom 2 (B.length - 1) rb && isSubsetSorted A B then
              f6.addExclPairs A B
            else f6
          have hf7 : FactsSound w f7 := by
            dsimp only [f7]; split
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨hnoA, hnoB⟩, hsub⟩ := hc
              apply hf6.addExclPairs_sound
              intro x hx y hy hne ⟨hx1, hy1⟩
              rcases hor with hA | hB
              · exact sum_ne_of_one_mem hndA hbitsA hnoA hx hx1 hA
              · exact sum_ne_of_two_mem hndB hbitsB hnoB (isSubsetSorted_sound hsub x hx) hy hne hx1 hy1 hB
            · exact hf6
          change FactsSound w (if noRootFrom 1 B.length rb && noRootFrom 2 (A.length - 1) ra &&
              isSubsetSorted B A then f7.addExclPairs B A else f7)
          split
          · rename_i hc; simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨hnoB, hnoA⟩, hsub⟩ := hc
            apply hf7.addExclPairs_sound
            intro x hx y hy hne ⟨hx1, hy1⟩
            rcases hor with hA | hB
            · exact sum_ne_of_two_mem hndA hbitsA hnoA (isSubsetSorted_sound hsub x hx) hy hne hx1 hy1 hA
            · exact sum_ne_of_one_mem hndB hbitsB hnoB hx hx1 hB
          · exact hf7
        · rw [if_neg hsz]; exact hf5
      · rw [if_neg hall]; exact hf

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

private theorem recordSemiUniPair_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {p : Var} {C B : List Var} {rc rb : F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hndC : C.Nodup) (hndB : B.Nodup)
    (hor : w p - (C.map w).sum = rc ∨ (B.map w).sum = rb) :
    FactsSound w (recordSemiUniPair boolSet f p C rc B rb) := by
  unfold recordSemiUniPair
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hbp⟩, hbc⟩, hbb⟩ := hc
    have hwp : w p = 0 ∨ w p = 1 := hb p hbp
    have hbitsC : ∀ v ∈ C, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbc v hv)
    have hbitsB : ∀ v ∈ B, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbb v hv)
    let f1 :=
      if noRootFrom 1 C.length (0 : F) && noRootFrom 1 B.length (0 : F) then
        f.addImpls (intersectSorted C B) p
      else f
    have hf1 : FactsSound w f1 := by
      dsimp only [f1]; split
      · rename_i hno; simp only [Bool.and_eq_true] at hno
        apply hf.addImpls_sound
        intro v hv hv1
        obtain ⟨hvC, hvB⟩ := intersectSorted_mem hv
        rcases hwp with hp0 | hp1
        · rcases hor with hC | hB
          · rw [hp0, zero_sub, neg_eq_zero] at hC
            exact False.elim (sum_ne_of_one_mem hndC hbitsC hno.1 hvC hv1 hC)
          · exact False.elim (sum_ne_of_one_mem hndB hbitsB hno.2 hvB hv1 hB)
        · exact hp1
      · exact hf
    change FactsSound w (if C == B && C.length ≥ 2 &&
        noRootFrom 2 (C.length - 1) (0 : F) && noRootFrom 2 (C.length - 1) (1 : F) then
      f1.addClique C else f1)
    split
    · rename_i hclq; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hclq
      obtain ⟨⟨⟨rfl, _⟩, hno0⟩, hno1⟩ := hclq
      apply hf1.addClique_sound
      intro x hx y hy hne ⟨hx1, hy1⟩
      rcases hor with hC | hB
      · have hsum : (C.map w).sum = w p := (sub_eq_zero.mp hC).symm
        rcases hwp with hp0 | hp1
        · rw [hp0] at hsum; exact sum_ne_of_two_mem hndC hbitsC hno0 hx hy hne hx1 hy1 hsum
        · rw [hp1] at hsum; exact sum_ne_of_two_mem hndC hbitsC hno1 hx hy hne hx1 hy1 hsum
      · exact sum_ne_of_two_mem hndC hbitsC hno0 hx hy hne hx1 hy1 hB
    · exact hf1
  · exact hf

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

private theorem recordSemiUniformProdFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {affA affB : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hprod : affineDenote w affA * affineDenote w affB = 0) :
    FactsSound w (recordSemiUniformProdFacts boolSet f affA affB) := by
  unfold recordSemiUniformProdFacts
  cases hsA : semiUniformOf affA with
  | some tA =>
    rcases tA with ⟨pa, A, ra⟩
    cases hsB : semiUniformOf affB with
    | some tB =>
      rcases tB with ⟨pb, B, rb⟩
      simp only [hsA, hsB]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
        obtain ⟨⟨⟨rfl, rfl⟩, hbpa⟩, hbA⟩ := hcond
        have hwpa : w pa = 0 ∨ w pa = 1 := hb pa hbpa
        have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
        obtain ⟨hndA, hdiffA⟩ := semiUniformOf_sound hsA
        obtain ⟨_, hdiffB⟩ := semiUniformOf_sound hsB
        have hor : w pa - (A.map w).sum = ra ∨ w pa - (A.map w).sum = rb := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hdiffA w hl)
          · exact Or.inr (hdiffB w hr)
        split
        · rename_i hr01
          have hor01 : w pa - (A.map w).sum = 0 ∨ w pa - (A.map w).sum = 1 := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr01
            rcases hr01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hor
            · exact hor.symm
          let f1 :=
            if noRootFrom 1 A.length (0 : F) && noRootFrom 1 A.length (-1 : F) then
              f.addImpls A pa
            else f
          have hf1 : FactsSound w f1 := by
            dsimp only [f1]; split
            · rename_i hno; simp only [Bool.and_eq_true] at hno
              apply hf.addImpls_sound
              intro c hc hc1
              rcases hwpa with hp0 | hp1
              · rcases hor01 with h0 | h1
                · rw [hp0, zero_sub, neg_eq_zero] at h0
                  exact False.elim (sum_ne_of_one_mem hndA hbitsA hno.1 hc hc1 h0)
                · have hneg : (A.map w).sum = -1 := by linear_combination hp0 - h1
                  exact False.elim (sum_ne_of_one_mem hndA hbitsA hno.2 hc hc1 hneg)
              · exact hp1
            · exact hf
          change FactsSound w (if A.length ≥ 2 && noRootFrom 2 (A.length - 1) (0 : F) &&
              noRootFrom 2 (A.length - 1) (1 : F) && noRootFrom 2 (A.length - 1) (-1 : F) then
            f1.addClique A else f1)
          split
          · rename_i hclq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hclq
            obtain ⟨⟨⟨_, hno0⟩, hno1⟩, hnom1⟩ := hclq
            apply hf1.addClique_sound
            intro x hx y hy hne ⟨hx1, hy1⟩
            rcases hwpa with hp0 | hp1
            · rcases hor01 with h0 | h1
              · rw [hp0, zero_sub, neg_eq_zero] at h0
                exact sum_ne_of_two_mem hndA hbitsA hno0 hx hy hne hx1 hy1 h0
              · have hneg : (A.map w).sum = -1 := by linear_combination hp0 - h1
                exact sum_ne_of_two_mem hndA hbitsA hnom1 hx hy hne hx1 hy1 hneg
            · rcases hor01 with h0 | h1
              · have h1' : (A.map w).sum = 1 := by linear_combination hp1 - h0
                exact sum_ne_of_two_mem hndA hbitsA hno1 hx hy hne hx1 hy1 h1'
              · have h0' : (A.map w).sum = 0 := by linear_combination hp1 - h1
                exact sum_ne_of_two_mem hndA hbitsA hno0 hx hy hne hx1 hy1 h0'
          · exact hf1
        · split
          · rename_i hrm1
            have horm1 : w pa - (A.map w).sum = 0 ∨ w pa - (A.map w).sum = -1 := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrm1
              rcases hrm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hor
              · exact hor.symm
            cases hA : A with
            | nil => simp [hA]; exact hf
            | cons q arest =>
              cases arest with
              | cons _ _ => simp [hA]; exact hf
              | nil =>
                simp only [hA]
                split
                · rename_i hno
                  apply hf.addImpls_sound
                  intro c hc hc1
                  simp only [List.mem_singleton] at hc; subst hc
                  have hwq : w q = 0 ∨ w q = 1 := hbitsA q (by simp [hA])
                  rcases hwq with hq0 | hq1
                  · simp only [hA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      add_zero, hc1, hq0, sub_zero] at horm1
                    rcases horm1 with h10 | h1m1
                    · exact False.elim (one_ne_zero h10)
                    · have hne := noRootFrom_spec hno (Nat.le_refl 1) (by omega)
                      simp only [Nat.cast_one] at hne
                      exact False.elim (hne h1m1)
                  · exact hq1
                · exact hf
          · exact hf
      · exact hf
    | none =>
      simp only [hsA, hsB]
      cases huniB : uniformOf affB with
      | none => simp [huniB]; exact hf
      | some pB =>
        rcases pB with ⟨B, rb⟩
        simp only [huniB]
        obtain ⟨hndA, hdiffA⟩ := semiUniformOf_sound hsA
        obtain ⟨hndB, hsumB⟩ := uniformOf_sound huniB
        have hor : w pa - (A.map w).sum = ra ∨ (B.map w).sum = rb := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hdiffA w hl)
          · exact Or.inr (hsumB w hr)
        exact recordSemiUniPair_sound hb hf hndA hndB hor
  | none =>
    cases hsB : semiUniformOf affB with
    | none => simp [hsA, hsB]; exact hf
    | some tB =>
      rcases tB with ⟨pb, B, rb⟩
      simp only [hsA, hsB]
      cases huniA : uniformOf affA with
      | none => simp [huniA]; exact hf
      | some pA =>
        rcases pA with ⟨A, ra⟩
        simp only [huniA]
        obtain ⟨hndB, hdiffB⟩ := semiUniformOf_sound hsB
        obtain ⟨hndA, hsumA⟩ := uniformOf_sound huniA
        have hor : w pb - (B.map w).sum = rb ∨ (A.map w).sum = ra := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inr (hsumA w hl)
          · exact Or.inl (hdiffB w hr)
        exact recordSemiUniPair_sound hb hf hndB hndA hor

private def recordNonMul (boolSet : Std.HashSet Var) (f : Facts F) (e : ArithExpr F) : Facts F :=
  match affineOf e with
  | some aff => recordLinearFacts boolSet f aff
  | none => f

private theorem recordNonMul_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {e : ArithExpr F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) (he : e.denote w = 0) :
    FactsSound w (recordNonMul boolSet f e) := by
  unfold recordNonMul
  cases haff : affineOf e with
  | none => simp [haff]; exact hf
  | some aff => simp only [haff]; exact recordLinearFacts_sound hb hf ((affineOf_denote w haff).symm.trans he)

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

theorem recordConstraintFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {c : ArithExpr F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) (hc : c.denote w = 0) :
    FactsSound w (recordConstraintFacts boolSet f c) := by
  have hc' : (peelScale c).denote w = 0 := peelScale_of_zero w c hc
  unfold recordConstraintFacts
  dsimp only
  cases hpeel : peelScale c with
  | mul lhs rhs =>
    simp only [hpeel]
    rw [hpeel] at hc'
    simp only [Scalar.Circuit.ArithExpr.denote] at hc'
    cases haffA : affineOf lhs with
    | none => simp [haffA]; exact hf
    | some affA =>
      cases haffB : affineOf rhs with
      | none => simp [haffA, haffB]; exact hf
      | some affB =>
        simp only [haffA, haffB]
        have hprod : affineDenote w affA * affineDenote w affB = 0 := by
          rw [← affineOf_denote w haffA, ← affineOf_denote w haffB]; exact hc'
        split
        · rename_i heA
          split
          · rename_i hneA
            have hA0 : affA.1 = [] := List.isEmpty_iff.mp heA
            have hne : affA.2 ≠ 0 := bne_iff_ne.mp hneA
            have hAeq : affineDenote w affA = affA.2 := by simp [affineDenote, hA0]
            rw [hAeq] at hprod
            exact recordLinearFacts_sound hb hf ((mul_eq_zero.mp hprod).resolve_left hne)
          · exact hf
        · split
          · rename_i heB
            split
            · rename_i hneB
              have hB0 : affB.1 = [] := List.isEmpty_iff.mp heB
              have hne : affB.2 ≠ 0 := bne_iff_ne.mp hneB
              have hBeq : affineDenote w affB = affB.2 := by simp [affineDenote, hB0]
              rw [hBeq] at hprod
              exact recordLinearFacts_sound hb hf ((mul_eq_zero.mp hprod).resolve_right hne)
            · exact hf
          · have hf1 := recordDirectBool_sound hf hprod
            have hf2 := recordUniformProdFacts_sound hb hf1 hprod
            exact recordSemiUniformProdFacts_sound hb hf2 hprod
  | const _ | var _ | add _ _ | sub _ _ =>
    simp only [hpeel]
    exact recordNonMul_sound hb hf (hpeel ▸ hc')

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

private theorem collectFactsFromPre_sound {boolSet : Std.HashSet Var}
    {db : Std.HashMap UInt64 (List (List (Var × F) × F))}
    {dbl : List (List (Var × F) × F)}
    {linAffs : List (List (Var × F) × F)}
    {mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))} {w : Var → F}
    (hb : BoolSound w boolSet) (hdb : DirectBoolSound w db)
    (hdbl : ∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1)
    (hlin : ∀ a ∈ linAffs, affineDenote w a = 0)
    (hmul : ∀ p ∈ mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0) :
    FactsSound w (collectFactsFromPre boolSet db dbl linAffs mulAffs) := by
  unfold collectFactsFromPre
  have hfoldLin : ∀ (ls : List (List (Var × F) × F)) (acc : Facts F),
      FactsSound w acc → (∀ a ∈ ls, affineDenote w a = 0) →
      FactsSound w (ls.foldl (recordLinearFacts boolSet) acc) := by
    intro ls
    induction ls with
    | nil => intro acc hacc _; exact hacc
    | cons a rest ih =>
        intro acc hacc ha
        exact ih _ (recordLinearFacts_sound hb hacc (ha a (List.mem_cons_self ..)))
          (fun x hx => ha x (List.mem_cons_of_mem _ hx))
  have hfoldMul : ∀ (ms : List ((List (Var × F) × F) × (List (Var × F) × F))) (acc : Facts F),
      FactsSound w acc → (∀ p ∈ ms, affineDenote w p.1 * affineDenote w p.2 = 0) →
      FactsSound w (ms.foldl (fun f (affA, affB) =>
        let f' := recordUniformProdFacts boolSet f affA affB
        recordSemiUniformProdFacts boolSet f' affA affB) acc) := by
    intro ms
    induction ms with
    | nil => intro acc hacc _; exact hacc
    | cons p rest ih =>
        intro acc hacc hp
        rcases p with ⟨affA, affB⟩
        have hprod := hp (affA, affB) (List.mem_cons_self ..)
        have h1 := recordUniformProdFacts_sound hb hacc hprod
        have h2 := recordSemiUniformProdFacts_sound hb h1 hprod
        exact ih _ h2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
  exact hfoldMul mulAffs _ (hfoldLin linAffs _ (factsSound_ofDirectBool hdb hdbl) hlin) hmul

/-- Pass 2: collect forced zeros, exclusions, cliques, implications, and direct boolean forms. -/
def collectFacts (boolSet : Std.HashSet Var) (cs : List (ArithExpr F)) : Facts F :=
  cs.foldl (recordConstraintFacts boolSet) Facts.empty

theorem collectFacts_sound {boolSet : Std.HashSet Var} {cs : List (ArithExpr F)} {w : Var → F}
    (hb : BoolSound w boolSet) (sat : Scalar.Circuit.Satisfies cs w) :
    FactsSound w (collectFacts boolSet cs) := by
  unfold collectFacts
  suffices ∀ (ds : List (ArithExpr F)) (acc : Facts F),
      FactsSound w acc → Scalar.Circuit.Satisfies ds w →
      FactsSound w (ds.foldl (recordConstraintFacts boolSet) acc) by
    exact this cs Facts.empty (factsSound_empty w) sat
  intro ds
  induction ds with
  | nil => intro acc hacc _; exact hacc
  | cons c rest ih =>
      intro acc hacc hsat
      exact ih _ (recordConstraintFacts_sound hb hacc (hsat c (List.mem_cons_self ..)))
        (fun d hd => hsat d (List.mem_cons_of_mem _ hd))

/-- `O(n)` duplicate-free check via `Std.HashSet Var`. -/
def fastNodupAux (seen : Std.HashSet Var) : List Var → Bool
  | [] => true
  | v :: rest =>
      if seen.contains v then false
      else fastNodupAux (seen.insert v) rest

def fastNodup (vs : List Var) : Bool := fastNodupAux {} vs

omit [Field F] [DecidableEq F] in
theorem fastNodupAux_sound : ∀ (vs : List Var) (seen : Std.HashSet Var),
    fastNodupAux seen vs = true → vs.Nodup ∧ ∀ v ∈ vs, seen.contains v = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | v :: rest, seen, h => by
      unfold fastNodupAux at h
      cases hc : seen.contains v with
      | true => simp [hc] at h
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hnd, hseen⟩ := fastNodupAux_sound rest (seen.insert v) h
        have hv_notin : v ∉ rest := by
          intro hv
          have := hseen v hv
          simp [Std.HashSet.contains_insert] at this
        refine ⟨List.nodup_cons.mpr ⟨hv_notin, hnd⟩, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hc
        · have hiu := hseen u hu'
          rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at hiu
          exact hiu.2

omit [Field F] [DecidableEq F] in
theorem fastNodup_sound {vs : List Var} (h : fastNodup vs = true) : vs.Nodup :=
  (fastNodupAux_sound vs {} h).1

/-- Check an explicit implication chain `x → ... → target` in `implSet`. -/
def checkChain (implSet : Std.HashSet (Var × Var)) : Var → List Var → Option Var → Bool
  | _, _, none => true
  | x, [], some target => x == target
  | x, next :: rest, some target =>
      implSet.contains (x, next) && checkChain implSet next rest (some target)

omit [DecidableEq F] in
theorem checkChain_sound {w : Var → F} {implSet : Std.HashSet (Var × Var)}
    (hi : ImplSound w implSet) :
    ∀ {x : Var} {path : List Var} {root : Option Var},
      checkChain implSet x path root = true → w x = 1 →
      ∀ r, root = some r → w r = 1
  | _, _, none, _, _, _, hr => by cases hr
  | x, [], some target, h, hx, r, hr => by
      simp only [Option.some.injEq] at hr; subst hr
      simp only [checkChain, beq_iff_eq] at h
      exact h ▸ hx
  | x, next :: rest, some target, h, hx, r, hr => by
      simp only [Option.some.injEq] at hr; subst hr
      simp only [checkChain, Bool.and_eq_true] at h
      exact checkChain_sound hi h.2 (hi x next h.1 hx) target rfl

/-- Check mutual exclusion of `(x, y)` via either `exclPairs` or a shared clique id. -/
def pairExcl (exclPairs : Std.HashSet (Var × Var))
    (cliqueOf : Std.HashMap Var (List Nat)) (x y : Var) : Bool :=
  exclPairs.contains (x, y) ||
    (x != y && (cliqueOf.getD x []).any fun cid => (cliqueOf.getD y []).any (· == cid))

omit [DecidableEq F] in
theorem pairExcl_sound {w : Var → F} {exclPairs : Std.HashSet (Var × Var)}
    {cliqueOf : Std.HashMap Var (List Nat)}
    (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf)
    {x y : Var} (h : pairExcl exclPairs cliqueOf x y = true) :
    ¬ (w x = 1 ∧ w y = 1) := by
  unfold pairExcl at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
  rcases h with hpair | ⟨hne, cid, hx, cid', hy, hceq⟩
  · exact he x y hpair
  · rw [hceq] at hy
    exact hc x y cid hne hx hy

/-- Check that every ordered pair in `vs` is mutually exclusive via `pairExcl`. -/
def allPairsExclFlex (exclPairs : Std.HashSet (Var × Var))
    (cliqueOf : Std.HashMap Var (List Nat)) : List Var → Bool
  | [] => true
  | x :: rest =>
      rest.all (fun y => pairExcl exclPairs cliqueOf x y) &&
        allPairsExclFlex exclPairs cliqueOf rest

omit [DecidableEq F] in
theorem sum_bool_of_allPairsExclFlex {exclPairs : Std.HashSet (Var × Var)}
    {cliqueOf : Std.HashMap Var (List Nat)} {w : Var → F}
    (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf) :
    ∀ {vs : List Var},
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      allPairsExclFlex exclPairs cliqueOf vs = true →
      (vs.map w).sum = 0 ∨ (vs.map w).sum = 1
  | [], _, _ => Or.inl rfl
  | x :: rest, hbits, hp => by
      simp only [allPairsExclFlex, Bool.and_eq_true, List.all_eq_true] at hp
      have hrest := sum_bool_of_allPairsExclFlex he hc
        (fun v hv => hbits v (List.mem_cons_of_mem _ hv)) hp.2
      simp only [List.map_cons, List.sum_cons]
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · rw [hx0, zero_add]; exact hrest
      · have hzeros : ∀ v ∈ rest, w v = 0 := by
          intro v hv
          rcases hbits v (List.mem_cons_of_mem _ hv) with hv0 | hv1
          · exact hv0
          · exact False.elim (pairExcl_sound he hc (hp.1 v hv) ⟨hx1, hv1⟩)
        have hsum0 : (rest.map w).sum = 0 := by
          clear hx1 hp hrest hbits
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        rw [hx1, hsum0, add_zero]
        exact Or.inr rfl

omit [DecidableEq F] in
private theorem exists_ne_zero_of_sum_ne_zero {w : Var → F} :
    ∀ {vs : List Var}, (vs.map w).sum ≠ 0 → ∃ v ∈ vs, w v ≠ 0
  | [], h => False.elim (h rfl)
  | x :: rest, h => by
      by_cases hx : w x = 0
      · simp only [List.map_cons, List.sum_cons, hx, zero_add] at h
        obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero h
        exact ⟨v, List.mem_cons_of_mem _ hv, hne⟩
      · exact ⟨x, List.mem_cons_self .., hx⟩

omit [DecidableEq F] in
private theorem sum_bool_of_pairwiseExcl {w : Var → F} :
    ∀ {vs : List Var},
      vs.Nodup →
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      (∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) →
      (vs.map w).sum = 0 ∨ (vs.map w).sum = 1
  | [], _, _, _ => Or.inl rfl
  | x :: rest, hnd, hbits, hexcl => by
      have hnd' := List.nodup_cons.mp hnd
      have hrest := sum_bool_of_pairwiseExcl hnd'.2
        (fun v hv => hbits v (List.mem_cons_of_mem _ hv))
        (fun a ha b hb => hexcl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, List.sum_cons]
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · rw [hx0, zero_add]; exact hrest
      · have hzeros : ∀ v ∈ rest, w v = 0 := by
          intro v hv
          have hne : x ≠ v := fun heq => hnd'.1 (heq ▸ hv)
          rcases hbits v (List.mem_cons_of_mem _ hv) with hv0 | hv1
          · exact hv0
          · exact False.elim (hexcl x (List.mem_cons_self ..) v (List.mem_cons_of_mem _ hv) hne ⟨hx1, hv1⟩)
        have hsum0 : (rest.map w).sum = 0 := by
          clear hx1 hrest hbits hexcl hnd hnd'
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        rw [hx1, hsum0, add_zero]
        exact Or.inr rfl

omit [DecidableEq F] in
private theorem all_zero_of_sum_zero_of_excl {w : Var → F} :
    ∀ {vs : List Var},
      vs.Nodup →
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      (∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → ¬ (w x = 1 ∧ w y = 1)) →
      (vs.map w).sum = 0 →
      ∀ v ∈ vs, w v = 0
  | [], _, _, _, _, _, hv => by cases hv
  | x :: rest, hnd, hbits, hexcl, hsum, v, hv => by
      have hnd' := List.nodup_cons.mp hnd
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · simp only [List.map_cons, List.sum_cons, hx0, zero_add] at hsum
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx0
        · exact all_zero_of_sum_zero_of_excl hnd'.2
            (fun u hu => hbits u (List.mem_cons_of_mem _ hu))
            (fun a ha b hb => hexcl a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
            hsum v hv'
      · exfalso
        have hzeros : ∀ u ∈ rest, w u = 0 := by
          intro u hu
          have hne : x ≠ u := fun heq => hnd'.1 (heq ▸ hu)
          rcases hbits u (List.mem_cons_of_mem _ hu) with hu0 | hu1
          · exact hu0
          · exact False.elim (hexcl x (List.mem_cons_self ..) u (List.mem_cons_of_mem _ hu) hne ⟨hx1, hu1⟩)
        have hrest0 : (rest.map w).sum = 0 := by
          clear hx1 hsum hbits hexcl hnd hnd' hv
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        simp only [List.map_cons, List.sum_cons, hx1, hrest0, add_zero] at hsum
        exact one_ne_zero hsum

omit [DecidableEq F] in
private theorem all_zero_of_sum_zero_of_allPairsExclFlex {exclPairs : Std.HashSet (Var × Var)}
    {cliqueOf : Std.HashMap Var (List Nat)} {w : Var → F}
    (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf) :
    ∀ {vs : List Var},
      (∀ v ∈ vs, w v = 0 ∨ w v = 1) →
      allPairsExclFlex exclPairs cliqueOf vs = true →
      (vs.map w).sum = 0 →
      ∀ v ∈ vs, w v = 0
  | [], _, _, _, _, hv => by cases hv
  | x :: rest, hbits, hp, hsum, v, hv => by
      simp only [allPairsExclFlex, Bool.and_eq_true, List.all_eq_true] at hp
      rcases hbits x (List.mem_cons_self ..) with hx0 | hx1
      · simp only [List.map_cons, List.sum_cons, hx0, zero_add] at hsum
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx0
        · exact all_zero_of_sum_zero_of_allPairsExclFlex he hc
            (fun u hu => hbits u (List.mem_cons_of_mem _ hu)) hp.2 hsum v hv'
      · exfalso
        have hzeros : ∀ u ∈ rest, w u = 0 := by
          intro u hu
          rcases hbits u (List.mem_cons_of_mem _ hu) with hu0 | hu1
          · exact hu0
          · exact False.elim (pairExcl_sound he hc (hp.1 u hu) ⟨hx1, hu1⟩)
        have hrest0 : (rest.map w).sum = 0 := by
          clear hx1 hsum hbits hp hv
          induction rest with
          | nil => rfl
          | cons y tl ih =>
              simp [hzeros y (List.mem_cons_self ..),
                ih (fun z hz => hzeros z (List.mem_cons_of_mem _ hz))]
        simp only [List.map_cons, List.sum_cons, hx1, hrest0, add_zero] at hsum
        exact one_ne_zero hsum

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

omit [DecidableEq F] in
mutual
  theorem checkRootProof_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) {root : RootCond} :
      ∀ {v : Var} {rp : RootProof},
        checkRootProof boolSet f root v rp = true → w v = 1 → root.holds w
    | _, .none, h, _ => by
        cases root with
        | none => trivial
        | var _ => simp [checkRootProof] at h
        | sum _ => simp [checkRootProof] at h
    | v, .chain path, h, hv => by
        cases root with
        | none => trivial
        | var r =>
          simp only [checkRootProof] at h
          exact checkChain_sound hf.impl h hv r rfl
        | sum rs =>
          simp only [checkRootProof, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
          obtain ⟨⟨r, hr, hru⟩, hch⟩ := h
          have hu1 : w (path.getLastD v) = 1 := checkChain_sound hf.impl hch hv _ rfl
          refine ⟨r, hr, ?_⟩
          rw [hru, hu1]
          exact one_ne_zero
    | v, .multi path via subs, h, hv => by
        simp only [checkRootProof, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
          List.all_eq_true] at h
        obtain ⟨⟨⟨hch, ⟨P, hPmem, hPeq⟩⟩, hviaBool⟩, hsubs⟩ := h
        have hu1 : w (path.getLastD v) = 1 := checkChain_sound hf.impl hch hv _ rfl
        have hP1 : (P.map w).sum = 1 := hf.multiImpl _ P hPmem hu1
        have hPne : (P.map w).sum ≠ 0 := by rw [hP1]; exact one_ne_zero
        obtain ⟨p, hpP, hwp⟩ := exists_ne_zero_of_sum_ne_zero hPne
        rw [hPeq] at hpP
        have hp1 : w p = 1 := (hb p (hviaBool p hpP)).resolve_left hwp
        exact checkRootProofList_sound hb hf hsubs p hpP hp1

  theorem checkRootProofList_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) {root : RootCond} :
      ∀ {vs : List Var} {rps : RootProofList},
        checkRootProofList boolSet f root vs rps = true →
        ∀ v ∈ vs, w v = 1 → root.holds w
    | [], .nil, _, _, hv, _ => by cases hv
    | [], .cons _ _, h, _, _, _ => by simp [checkRootProofList] at h
    | _ :: _, .nil, h, _, _, _ => by simp [checkRootProofList] at h
    | x :: vs, .cons p ps, h, v, hv, hv1 => by
        simp only [checkRootProofList, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact checkRootProof_sound hb hf h.1 hv1
        · exact checkRootProofList_sound hb hf h.2 v hv' hv1
end

private def checkMultiImplChainList (implSet : Std.HashSet (Var × Var)) (r : Var) :
    List Var → List (List Var) → Bool
  | [], [] => true
  | p :: ps, path :: paths =>
      checkChain implSet p path (some r) && checkMultiImplChainList implSet r ps paths
  | _, _ => false

omit [DecidableEq F] in
private theorem checkMultiImplChainList_sound {w : Var → F} {implSet : Std.HashSet (Var × Var)}
    (hi : ImplSound w implSet) {r : Var} :
    ∀ {ps : List Var} {paths : List (List Var)},
      checkMultiImplChainList implSet r ps paths = true →
      ∀ p ∈ ps, w p = 1 → w r = 1
  | [], [], _, _, hp, _ => by cases hp
  | [], _ :: _, h, _, _, _ => by simp [checkMultiImplChainList] at h
  | _ :: _, [], h, _, _, _ => by simp [checkMultiImplChainList] at h
  | x :: ps, path :: paths, h, p, hp, hp1 => by
      simp only [checkMultiImplChainList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact checkChain_sound hi h.1 hp1 r rfl
      · exact checkMultiImplChainList_sound hi h.2 p hp' hp1

private def checkMultiImplCollapse (boolSet : Std.HashSet Var) (f : Facts F)
    (c : Var) (P : List Var) (r : Var) (paths : List (List Var)) : Bool :=
  (f.multiImpl.getD c []).any (fun Q => decide (Q = P)) &&
    P.all boolSet.contains &&
    checkMultiImplChainList f.implSet r P paths

omit [DecidableEq F] in
private theorem checkMultiImplCollapse_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    {c r : Var} {P : List Var} {paths : List (List Var)}
    (h : checkMultiImplCollapse boolSet f c P r paths = true) (hc1 : w c = 1) :
    w r = 1 := by
  simp only [checkMultiImplCollapse, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨Q, hQmem, hQeq⟩, hPbool⟩, hchains⟩ := h
  have hQ1 : (Q.map w).sum = 1 := hf.multiImpl c Q hQmem hc1
  have hQne : (Q.map w).sum ≠ 0 := by rw [hQ1]; exact one_ne_zero
  obtain ⟨p, hpQ, hwp⟩ := exists_ne_zero_of_sum_ne_zero hQne
  rw [hQeq] at hpQ
  have hp1 : w p = 1 := (hb p (hPbool p hpQ)).resolve_left hwp
  exact checkMultiImplChainList_sound hf.impl hchains p hpQ hp1

private def applyMultiImplCollapses (boolSet : Std.HashSet Var)
    (props : List (Var × List Var × Var × List (List Var))) (f : Facts F) : Facts F :=
  props.foldl (fun acc item =>
    if checkMultiImplCollapse boolSet acc item.1 item.2.1 item.2.2.1 item.2.2.2 then
      acc.addImpls [item.1] item.2.2.1
    else acc) f

omit [DecidableEq F] in
private theorem applyMultiImplCollapses_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (props : List (Var × List Var × Var × List (List Var))) (f : Facts F),
      FactsSound w f → FactsSound w (applyMultiImplCollapses boolSet props f)
  | [], _, hf => hf
  | (c, P, r, paths) :: rest, f, hf => by
      unfold applyMultiImplCollapses
      simp only [List.foldl_cons]
      apply applyMultiImplCollapses_sound hb rest
      split
      · rename_i hchk
        refine FactsSound.addImpls_sound hf fun u hu hu1 => ?_
        simp only [List.mem_singleton] at hu
        subst hu
        exact checkMultiImplCollapse_sound hb hf hchk hu1
      · exact hf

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

omit [DecidableEq F] in
theorem closeMultiImplToParents_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (n : Nat) (f : Facts F), FactsSound w f →
      FactsSound w (closeMultiImplToParents boolSet n f)
  | 0, _, hf => hf
  | n + 1, f, hf => by
      unfold closeMultiImplToParents
      dsimp only
      split
      · exact hf
      · have hf' := applyMultiImplCollapses_sound hb (proposeMultiImplCollapses boolSet f) f hf
        split
        · exact hf'
        · exact closeMultiImplToParents_sound hb n _ hf'

private def guardValid (boolSet : Std.HashSet Var) (f : Facts F) (u : Var) (P : List Var) : Bool :=
  decide (P = [u]) ||
    (match P with | [p] => f.implSet.contains (u, p) | _ => false) ||
    ((f.multiImpl.getD u []).any (fun R => decide (R = P)) && P.all boolSet.contains)

omit [DecidableEq F] in
private theorem guardValid_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) {u : Var} {P : List Var}
    (h : guardValid boolSet f u P = true) (hu1 : w u = 1) :
    ∃ p ∈ P, w p = 1 := by
  simp only [guardValid, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    List.any_eq_true, List.all_eq_true] at h
  rcases h with (rfl | himpl) | ⟨⟨R, hRmem, hReq⟩, hPbool⟩
  · exact ⟨u, List.mem_cons_self .., hu1⟩
  · cases P with
    | nil => simp at himpl
    | cons p rest =>
      cases rest with
      | nil => exact ⟨p, List.mem_cons_self .., hf.impl u p himpl hu1⟩
      | cons _ _ => simp at himpl
  · have hR1 : (R.map w).sum = 1 := hf.multiImpl u R hRmem hu1
    have hRne : (R.map w).sum ≠ 0 := by rw [hR1]; exact one_ne_zero
    obtain ⟨p, hpR, hwp⟩ := exists_ne_zero_of_sum_ne_zero hRne
    rw [hReq] at hpR
    exact ⟨p, hpR, (hb p (hPbool p hpR)).resolve_left hwp⟩

private def checkExclLift (boolSet : Std.HashSet Var) (f : Facts F)
    (u v : Var) (P Q : List Var) : Bool :=
  u != v &&
    guardValid boolSet f u P &&
    guardValid boolSet f v Q &&
    P.all fun p => Q.all fun q => pairExcl f.exclPairs f.cliqueOf p q

omit [DecidableEq F] in
private theorem checkExclLift_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    {u v : Var} {P Q : List Var}
    (h : checkExclLift boolSet f u v P Q = true) :
    ¬ (w u = 1 ∧ w v = 1) := by
  simp only [checkExclLift, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hP⟩, hQ⟩, hexcl⟩ := h
  intro ⟨hu1, hv1⟩
  obtain ⟨p, hpP, hp1⟩ := guardValid_sound hb hf hP hu1
  obtain ⟨q, hqQ, hq1⟩ := guardValid_sound hb hf hQ hv1
  exact pairExcl_sound hf.excl hf.clique (hexcl p hpP q hqQ) ⟨hp1, hq1⟩

private def applyExclLifts (boolSet : Std.HashSet Var)
    (props : List (Var × Var × List Var × List Var)) (f : Facts F) : Facts F :=
  props.foldl (fun acc item =>
    if checkExclLift boolSet acc item.1 item.2.1 item.2.2.1 item.2.2.2 then
      acc.addExclPairs [item.1] [item.2.1]
    else acc) f

omit [DecidableEq F] in
private theorem applyExclLifts_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (props : List (Var × Var × List Var × List Var)) (f : Facts F),
      FactsSound w f → FactsSound w (applyExclLifts boolSet props f)
  | [], _, hf => hf
  | (u, v, P, Q) :: rest, f, hf => by
      unfold applyExclLifts
      simp only [List.foldl_cons]
      apply applyExclLifts_sound hb rest
      split
      · rename_i hchk
        refine FactsSound.addExclPairs_sound hf fun x hx y hy _ => ?_
        simp only [List.mem_singleton] at hx hy
        subst hx; subst hy
        exact checkExclLift_sound hb hf hchk
      · exact hf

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

omit [DecidableEq F] in
theorem closeMultiImplExcl_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) (focusVars : List Var) :
    ∀ (n : Nat) (f : Facts F), FactsSound w f →
      FactsSound w (closeMultiImplExcl boolSet focusVars n f)
  | 0, _, hf => hf
  | n + 1, f, hf => by
      unfold closeMultiImplExcl
      dsimp only
      split
      · exact hf
      · have hf' := applyExclLifts_sound hb (proposeExclLifts boolSet f focusVars) f hf
        split
        · exact hf'
        · exact closeMultiImplExcl_sound hb focusVars n _ hf'

private def checkForcedZero (boolSet : Std.HashSet Var) (f : Facts F)
    (u : Var) (P : List Var) : Bool :=
  boolSet.contains u &&
    ((match P with | [p] => f.implSet.contains (u, p) | _ => false) ||
      (f.multiImpl.getD u []).any (fun Q => decide (Q = P))) &&
    P.all f.forced.contains

omit [DecidableEq F] in
private theorem checkForcedZero_sound {w : Var → F} {boolSet : Std.HashSet Var} {f : Facts F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) {u : Var} {P : List Var}
    (h : checkForcedZero boolSet f u P = true) : w u = 0 := by
  simp only [checkForcedZero, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨huBool, hguard⟩, hPforced⟩ := h
  rcases hb u huBool with hu0 | hu1
  · exact hu0
  · exfalso
    rcases hguard with himpl | ⟨Q, hQmem, hQeq⟩
    · cases P with
      | nil => simp at himpl
      | cons p rest =>
        cases rest with
        | nil =>
          have hp1 : w p = 1 := hf.impl u p himpl hu1
          have hp0 : w p = 0 := hf.forced p (hPforced p (List.mem_cons_self ..))
          exact one_ne_zero (hp1.symm.trans hp0)
        | cons _ _ => simp at himpl
    · have hQ1 : (Q.map w).sum = 1 := hf.multiImpl u Q hQmem hu1
      have hQ0 : (Q.map w).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        rw [hQeq] at hp
        exact hf.forced p (hPforced p hp)
      exact one_ne_zero (hQ1.symm.trans hQ0)

private def applyForcedZeros (boolSet : Std.HashSet Var)
    (props : List (Var × List Var)) (f : Facts F) : Facts F :=
  props.foldl (fun acc item =>
    if checkForcedZero boolSet acc item.1 item.2 then acc.addForcedVars [item.1] else acc) f

omit [DecidableEq F] in
private theorem applyForcedZeros_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (props : List (Var × List Var)) (f : Facts F),
      FactsSound w f → FactsSound w (applyForcedZeros boolSet props f)
  | [], _, hf => hf
  | (u, P) :: rest, f, hf => by
      unfold applyForcedZeros
      simp only [List.foldl_cons]
      apply applyForcedZeros_sound hb rest
      split
      · rename_i hchk
        refine FactsSound.addForcedVars_sound hf fun x hx => ?_
        simp only [List.mem_singleton] at hx
        subst hx
        exact checkForcedZero_sound hb hf hchk
      · exact hf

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

omit [DecidableEq F] in
theorem closeForcedZeros_sound {w : Var → F} {boolSet : Std.HashSet Var}
    (hb : BoolSound w boolSet) :
    ∀ (n : Nat) (f : Facts F), FactsSound w f →
      FactsSound w (closeForcedZeros boolSet n f)
  | 0, _, hf => hf
  | n + 1, f, hf => by
      unfold closeForcedZeros
      dsimp only
      split
      · exact hf
      · have hf' := applyForcedZeros_sound hb (proposeForcedZeros boolSet f) f hf
        split
        · exact hf'
        · exact closeForcedZeros_sound hb n _ hf'

def addSignedVars (sign : F) : List Var → List (Var × F) → List (Var × F)
  | [], acc => acc
  | r :: rs, acc => addSignedVars sign rs ((r, sign) :: acc)

omit [DecidableEq F] in
theorem addSignedVars_sum (w : Var → F) (sign : F) :
    ∀ (rs : List Var) (acc : List (Var × F)),
      ((addSignedVars sign rs acc).map fun t => t.2 * w t.1).sum =
        sign * (rs.map w).sum + (acc.map fun t => t.2 * w t.1).sum
  | [], acc => by simp [addSignedVars]
  | r :: rs, acc => by
      simp only [addSignedVars, List.map_cons, List.sum_cons]
      rw [addSignedVars_sum w sign rs ((r, sign) :: acc)]
      simp only [List.map_cons, List.sum_cons]
      ring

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

omit [DecidableEq F] in
mutual
  theorem certCollect_sum (w : Var → F) (sign : F) :
      ∀ (cert : SignedCert) (acc : List (Var × F)),
        ((certCollect sign cert acc).map fun t => t.2 * w t.1).sum =
          sign * SignedCert.denote w cert + (acc.map fun t => t.2 * w t.1).sum
    | .zero, acc => by simp [certCollect, SignedCert.denote]
    | .var v _, acc => by simp [certCollect, SignedCert.denote]
    | .diff v _ sub, acc => by
        simp only [certCollect, SignedCert.denote]
        rw [certCollect_sum w (-sign) sub ((v, sign) :: acc)]
        simp only [List.map_cons, List.sum_cons]
        ring
    | .sumDiff rs _ _ sub, acc => by
        simp only [certCollect, SignedCert.denote]
        rw [certCollect_sum w (-sign) sub (addSignedVars sign rs acc),
            addSignedVars_sum w sign rs acc]
        ring
    | .clique _ branches, acc => by
        simp only [certCollect, SignedCert.denote]
        exact certCollectBranches_sum w sign branches acc
    | .pairs branches, acc => by
        simp only [certCollect, SignedCert.denote]
        exact certCollectBranches_sum w sign branches acc
    | .groupClique _ groups, acc => by
        simp only [certCollect, SignedCert.denote]
        exact certCollectGroups_sum w sign groups acc

  theorem certCollectBranches_sum (w : Var → F) (sign : F) :
      ∀ (branches : SignedBranches) (acc : List (Var × F)),
        ((certCollectBranches sign branches acc).map fun t => t.2 * w t.1).sum =
          sign * SignedBranches.denote w branches + (acc.map fun t => t.2 * w t.1).sum
    | .nil, acc => by simp [certCollectBranches, SignedBranches.denote]
    | .cons _ _ sub rest, acc => by
        simp only [certCollectBranches, SignedBranches.denote]
        rw [certCollectBranches_sum w sign rest (certCollect sign sub acc),
            certCollect_sum w sign sub acc]
        ring

  theorem certCollectGroups_sum (w : Var → F) (sign : F) :
      ∀ (groups : SignedGroups) (acc : List (Var × F)),
        ((certCollectGroups sign groups acc).map fun t => t.2 * w t.1).sum =
          sign * SignedGroups.denote w groups + (acc.map fun t => t.2 * w t.1).sum
    | .nil, acc => by simp [certCollectGroups, SignedGroups.denote]
    | .cons _ _ sub rest, acc => by
        simp only [certCollectGroups, SignedGroups.denote]
        rw [certCollectGroups_sum w sign rest (certCollect sign sub acc),
            certCollect_sum w sign sub acc]
        ring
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

omit [DecidableEq F] in
mutual
  theorem checkSignedCert_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (cert : SignedCert),
        checkSignedCert boolSet f root cert = true →
        (SignedCert.denote w cert = 0 ∨ SignedCert.denote w cert = 1) ∧
          (SignedCert.denote w cert = 1 → root.holds w)
    | _, .zero, _ => ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h)⟩
    | root, .var v rp, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        exact ⟨hb v h.1, fun hv1 => checkRootProof_sound hb hf h.2 hv1⟩
    | root, .diff v rp sub, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        obtain ⟨⟨hbv, hch⟩, hsub⟩ := h
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.var v) sub hsub
        simp only [SignedCert.denote]
        rcases hb v hbv with hv0 | hv1
        · have hs0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · have hv1' : w v = 1 := hsim h1
              exact False.elim (one_ne_zero (hv0 ▸ hv1').symm)
          rw [hv0, hs0, sub_zero]
          exact ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h)⟩
        · rw [hv1]
          refine ⟨?_, fun _ => checkRootProof_sound hb hf hch hv1⟩
          rcases hsbool with h0 | h1
          · rw [h0, sub_zero]; exact Or.inr rfl
          · rw [h1, sub_self]; exact Or.inl rfl
    | root, .sumDiff rs cid? rps sub, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hndb, hboolb⟩, hexclb⟩, hrootb⟩, hsub⟩ := h
        have hnd : rs.Nodup := fastNodup_sound hndb
        have hbits : ∀ r ∈ rs, w r = 0 ∨ w r = 1 :=
          fun r hr => hb r ((List.all_eq_true.mp hboolb) r hr)
        have hsum01 : ((rs.map w).sum = 0 ∨ (rs.map w).sum = 1) ∧
            ((rs.map w).sum = 0 → ∀ r ∈ rs, w r = 0) := by
          cases cid? with
          | none =>
            exact ⟨sum_bool_of_allPairsExclFlex hf.excl hf.clique hbits hexclb,
              fun hz => all_zero_of_sum_zero_of_allPairsExclFlex hf.excl hf.clique hbits hexclb hz⟩
          | some cid =>
            have hcidAll : ∀ r ∈ rs, cid ∈ f.cliqueOf.getD r [] := by
              intro r hr
              obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hexclb) r hr)
              exact beq_iff_eq.mp hceq ▸ hmem
            have hex : ∀ x ∈ rs, ∀ y ∈ rs, x ≠ y → ¬ (w x = 1 ∧ w y = 1) :=
              fun x hx y hy hne => hf.clique x y cid hne (hcidAll x hx) (hcidAll y hy)
            exact ⟨sum_bool_of_pairwiseExcl hnd hbits hex,
              fun hz => all_zero_of_sum_zero_of_excl hnd hbits hex hz⟩
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.sum rs) sub hsub
        simp only [SignedCert.denote]
        rcases hsum01.1 with hr0 | hr1
        · have hall0 := hsum01.2 hr0
          have hs0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · obtain ⟨r, hr, hne⟩ := hsim h1
              exact False.elim (hne (hall0 r hr))
          rw [hr0, hs0, sub_zero]
          exact ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h)⟩
        · have hne0 : (rs.map w).sum ≠ 0 := by rw [hr1]; exact one_ne_zero
          obtain ⟨r, hr, hrne⟩ := exists_ne_zero_of_sum_ne_zero hne0
          have hr_eq1 : w r = 1 := (hbits r hr).resolve_left hrne
          rw [hr1]
          refine ⟨?_, fun _ => checkRootProofList_sound hb hf hrootb r hr hr_eq1⟩
          rcases hsbool with h0 | h1
          · rw [h0, sub_zero]; exact Or.inr rfl
          · rw [h1, sub_self]; exact Or.inl rfl
    | root, .clique cid branches, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        simp only [SignedCert.denote]
        have hnd := fastNodup_sound h.1
        have hres := checkCliqueBranches_sound hb hf root cid branches hnd h.2
        exact ⟨hres.1, hres.2.1⟩
    | root, .pairs branches, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        simp only [SignedCert.denote]
        have hres := checkPairBranches_sound hb hf root branches h.1 h.2
        exact ⟨hres.1, hres.2.1⟩
    | root, .groupClique cid groups, h => by
        simp only [checkSignedCert, Bool.and_eq_true] at h
        simp only [SignedCert.denote]
        have hnd := fastNodup_sound h.1
        have hres := checkGroupBranches_sound hb hf root cid groups hnd h.2
        exact ⟨hres.1, hres.2.1⟩

  theorem checkCliqueBranches_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (cid : Nat) (branches : SignedBranches),
        branches.vars.Nodup →
        checkCliqueBranches boolSet f root cid branches = true →
        (SignedBranches.denote w branches = 0 ∨ SignedBranches.denote w branches = 1) ∧
          (SignedBranches.denote w branches = 1 → root.holds w) ∧
          (∀ u, u ∉ branches.vars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedBranches.denote w branches = 0)
    | _, _, .nil, _, _ =>
        ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h), fun _ _ _ _ => rfl⟩
    | root, cid, .cons b rp sub rest, hnd, h => by
        simp only [checkCliqueBranches, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨cid', hbcid, hceq⟩, hbch⟩, hsub⟩, hrest⟩ := h
        rw [hceq] at hbcid
        simp only [SignedBranches.vars, List.nodup_cons] at hnd
        obtain ⟨hb_notin, hnd_rest⟩ := hnd
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.var b) sub hsub
        obtain ⟨hrbool, hrim, hrzero⟩ := checkCliqueBranches_sound hb hf root cid rest hnd_rest hrest
        simp only [SignedBranches.denote, SignedBranches.vars]
        have hzeroAll : ∀ u, u ∉ b :: rest.vars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedCert.denote w sub + SignedBranches.denote w rest = 0 := by
          intro u hu_not hu_cid hu1
          have hub : u ≠ b := fun heq => hu_not (heq ▸ List.mem_cons_self ..)
          have hu_rest : u ∉ rest.vars := fun hmem => hu_not (List.mem_cons_of_mem _ hmem)
          have hsub0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · exact False.elim (hf.clique u b cid hub hu_cid hbcid ⟨hu1, hsim h1⟩)
          rw [hsub0, hrzero u hu_rest hu_cid hu1, add_zero]
        rcases hsbool with h0 | h1
        · rw [h0, zero_add]
          exact ⟨hrbool, hrim, fun u hu => by simpa [h0, zero_add] using hzeroAll u hu⟩
        · have hb1 : w b = 1 := hsim h1
          have hr0 : SignedBranches.denote w rest = 0 := hrzero b hb_notin hbcid hb1
          rw [h1, hr0, add_zero]
          refine ⟨Or.inr rfl, fun _ => checkRootProof_sound hb hf hbch hb1, ?_⟩
          intro u hu_not hu_cid hu1
          have hub : u ≠ b := fun heq => hu_not (heq ▸ List.mem_cons_self ..)
          exact False.elim (hf.clique u b cid hub hu_cid hbcid ⟨hu1, hb1⟩)

  theorem checkPairBranches_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (branches : SignedBranches),
        allPairsExclFlex f.exclPairs f.cliqueOf branches.vars = true →
        checkPairBranches boolSet f root branches = true →
        (SignedBranches.denote w branches = 0 ∨ SignedBranches.denote w branches = 1) ∧
          (SignedBranches.denote w branches = 1 → root.holds w) ∧
          (∀ u, (∀ b ∈ branches.vars, pairExcl f.exclPairs f.cliqueOf u b = true) →
            w u = 1 → SignedBranches.denote w branches = 0)
    | _, .nil, _, _ =>
        ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h), fun _ _ _ => rfl⟩
    | root, .cons b rp sub rest, hpairs, h => by
        simp only [SignedBranches.vars, allPairsExclFlex, Bool.and_eq_true, List.all_eq_true] at hpairs
        obtain ⟨hb_excl, hp_rest⟩ := hpairs
        simp only [checkPairBranches, Bool.and_eq_true] at h
        obtain ⟨⟨hbch, hsub⟩, hrest⟩ := h
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.var b) sub hsub
        obtain ⟨hrbool, hrim, hrzero⟩ := checkPairBranches_sound hb hf root rest hp_rest hrest
        simp only [SignedBranches.denote, SignedBranches.vars]
        have hzeroAll : ∀ u, (∀ x ∈ b :: rest.vars, pairExcl f.exclPairs f.cliqueOf u x = true) →
            w u = 1 → SignedCert.denote w sub + SignedBranches.denote w rest = 0 := by
          intro u hu_all hu1
          have hsub0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · exact False.elim (pairExcl_sound hf.excl hf.clique
                (hu_all b (List.mem_cons_self ..)) ⟨hu1, hsim h1⟩)
          rw [hsub0, hrzero u (fun x hx => hu_all x (List.mem_cons_of_mem _ hx)) hu1, add_zero]
        rcases hsbool with h0 | h1
        · rw [h0, zero_add]
          exact ⟨hrbool, hrim, fun u hu => by simpa [h0, zero_add] using hzeroAll u hu⟩
        · have hb1 : w b = 1 := hsim h1
          have hr0 : SignedBranches.denote w rest = 0 := hrzero b hb_excl hb1
          rw [h1, hr0, add_zero]
          refine ⟨Or.inr rfl, fun _ => checkRootProof_sound hb hf hbch hb1, ?_⟩
          intro u hu_all hu1
          exact False.elim (pairExcl_sound hf.excl hf.clique
            (hu_all b (List.mem_cons_self ..)) ⟨hu1, hb1⟩)

  theorem checkGroupBranches_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
      (hb : BoolSound w boolSet) (hf : FactsSound w f) :
      ∀ (root : RootCond) (cid : Nat) (groups : SignedGroups),
        groups.allVars.Nodup →
        checkGroupBranches boolSet f root cid groups = true →
        (SignedGroups.denote w groups = 0 ∨ SignedGroups.denote w groups = 1) ∧
          (SignedGroups.denote w groups = 1 → root.holds w) ∧
          (∀ u, u ∉ groups.allVars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedGroups.denote w groups = 0)
    | _, _, .nil, _, _ =>
        ⟨Or.inl rfl, fun h => False.elim (zero_ne_one h), fun _ _ _ _ => rfl⟩
    | root, cid, .cons bs rps sub rest, hnd, h => by
        simp only [checkGroupBranches, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hbsBool, hbsCid⟩, hbRoot⟩, hsub⟩, hrest⟩ := h
        have hbits : ∀ b ∈ bs, w b = 0 ∨ w b = 1 :=
          fun b hbm => hb b ((List.all_eq_true.mp hbsBool) b hbm)
        have hcids : ∀ b ∈ bs, cid ∈ f.cliqueOf.getD b [] := by
          intro b hbm
          obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hbsCid) b hbm)
          exact beq_iff_eq.mp hceq ▸ hmem
        simp only [SignedGroups.allVars] at hnd
        have hndApp := List.nodup_append.mp hnd
        have hnd_rest : rest.allVars.Nodup := hndApp.2.1
        have hdisj : ∀ b ∈ bs, b ∉ rest.allVars := fun b hb hm => hndApp.2.2 b hb b hm rfl
        obtain ⟨hsbool, hsim⟩ := checkSignedCert_sound hb hf (.sum bs) sub hsub
        obtain ⟨hrbool, hrim, hrzero⟩ := checkGroupBranches_sound hb hf root cid rest hnd_rest hrest
        simp only [SignedGroups.denote, SignedGroups.allVars]
        have hzeroAll : ∀ u, u ∉ bs ++ rest.allVars → cid ∈ f.cliqueOf.getD u [] → w u = 1 →
            SignedCert.denote w sub + SignedGroups.denote w rest = 0 := by
          intro u hu_not hu_cid hu1
          have hu_bs : u ∉ bs := fun hm => hu_not (List.mem_append_left _ hm)
          have hu_rest : u ∉ rest.allVars := fun hm => hu_not (List.mem_append_right _ hm)
          have hsub0 : SignedCert.denote w sub = 0 := by
            rcases hsbool with h0 | h1
            · exact h0
            · obtain ⟨b, hbm, hbne⟩ := hsim h1
              have hb1 : w b = 1 := (hbits b hbm).resolve_left hbne
              have hub : u ≠ b := fun heq => hu_bs (heq ▸ hbm)
              exact False.elim (hf.clique u b cid hub hu_cid (hcids b hbm) ⟨hu1, hb1⟩)
          rw [hsub0, hrzero u hu_rest hu_cid hu1, add_zero]
        rcases hsbool with h0 | h1
        · rw [h0, zero_add]
          exact ⟨hrbool, hrim, fun u hu => by simpa [h0, zero_add] using hzeroAll u hu⟩
        · obtain ⟨b, hbm, hbne⟩ := hsim h1
          have hb1 : w b = 1 := (hbits b hbm).resolve_left hbne
          have hr0 : SignedGroups.denote w rest = 0 := hrzero b (hdisj b hbm) (hcids b hbm) hb1
          rw [h1, hr0, add_zero]
          refine ⟨Or.inr rfl, fun _ => checkRootProofList_sound hb hf hbRoot b hbm hb1, ?_⟩
          intro u hu_not hu_cid hu1
          have hu_bs : u ∉ bs := fun hm => hu_not (List.mem_append_left _ hm)
          have hub : u ≠ b := fun heq => hu_bs (heq ▸ hbm)
          exact False.elim (hf.clique u b cid hub hu_cid (hcids b hbm) ⟨hu1, hb1⟩)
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

theorem checkDirectBool_sound {w : Var → F} {f : Facts F} {a : List (Var × F) × F}
    (hf : FactsSound w f) (h : checkDirectBool f a = true) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 :=
  checkDirectBoolMap_sound hf.direct h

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

private theorem pmAffineOf_sound {a : List (Var × F) × F} {pos neg : List Var} {r : F}
    (h : pmAffineOf a = some (pos, neg, r)) :
    pos.Nodup ∧ neg.Nodup ∧ ∀ w : Var → F, affineDenote w a = 0 → (pos.map w).sum - (neg.map w).sum = r := by
  unfold pmAffineOf at h
  cases ha : a.1 with
  | nil => simp [ha] at h
  | cons hd rest =>
    rcases hd with ⟨v0, k0⟩
    simp only [ha] at h
    split at h
    · cases h
    · rename_i hne0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne0
      obtain ⟨hk0, hneq⟩ := hne0
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        obtain ⟨hall, hasc⟩ := hcond
        have hndAll : (a.1.map Prod.fst).Nodup := ha ▸ isStrictAsc_nodup hasc
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hsubP : (((v0, k0) :: rest).filter (fun t => t.2 == k0) |>.map Prod.fst).Sublist (a.1.map Prod.fst) := by
            rw [ha]; exact List.Sublist.map Prod.fst List.filter_sublist
          have hsubN : (((v0, k0) :: rest).filter (fun t => t.2 == -k0) |>.map Prod.fst).Sublist (a.1.map Prod.fst) := by
            rw [ha]; exact List.Sublist.map Prod.fst List.filter_sublist
          refine ⟨hndAll.sublist hsubP, hndAll.sublist hsubN, fun w hzero => ?_⟩
          unfold affineDenote at hzero
          rw [ha, sum_partition_pm hneq w ((v0, k0) :: rest) hall] at hzero
          have hmul : k0 * ((((v0, k0) :: rest).filter (fun t => t.2 == k0) |>.map Prod.fst |>.map w).sum -
              (((v0, k0) :: rest).filter (fun t => t.2 == -k0) |>.map Prod.fst |>.map w).sum) = -a.2 := by
            linear_combination hzero
          have hres := congrArg (· * k0⁻¹) hmul
          rw [mul_comm k0, mul_assoc, mul_inv_cancel₀ hk0, mul_one] at hres
          exact hres
        · cases h
      · cases h

omit [DecidableEq F] in
private theorem sum_ones_eq (w : Var → F) :
    ∀ vs : List Var, ((vs.map fun v => (v, (1 : F))).map fun t => t.2 * w t.1).sum = (vs.map w).sum
  | [] => rfl
  | _ :: rest => by simp only [List.map_cons, List.sum_cons, one_mul, sum_ones_eq w rest]

omit [DecidableEq F] in
private theorem sum_neg_ones_eq (w : Var → F) :
    ∀ vs : List Var, ((vs.map fun v => (v, (-1 : F))).map fun t => t.2 * w t.1).sum = -(vs.map w).sum
  | [] => by simp
  | _ :: rest => by simp only [List.map_cons, List.sum_cons, neg_one_mul, sum_neg_ones_eq w rest]; ring

omit [DecidableEq F] in
private theorem sum_all_coeff_eq (w : Var → F) (c : F) :
    ∀ (ts : List (Var × F)), (∀ t ∈ ts, t.2 = c) →
      (ts.map fun t => t.2 * w t.1).sum = c * ((ts.map Prod.fst).map w).sum
  | [], _ => by simp
  | t :: rest, hall => by
      have ht := hall t (List.mem_cons_self ..)
      have hrest := sum_all_coeff_eq w c rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, ht, hrest]
      ring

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

private theorem isKnownBoolSum_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {P : List Var} {w : Var → F}
    (hnd : P.Nodup) (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : isKnownBoolSum boolSet f P = true) :
    (P.map w).sum = 0 ∨ (P.map w).sum = 1 := by
  unfold isKnownBoolSum at h
  cases hP : P with
  | nil => exact Or.inl rfl
  | cons p0 rest =>
    cases hrest : rest with
    | nil =>
      simp only [hP, hrest] at h
      simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hb p0 h
    | cons p1 rest' =>
      simp only [hP, hrest] at h
      split at h
      · rename_i hdir
        have hd := checkDirectBool_sound hf hdir
        unfold affineDenote at hd
        dsimp only at hd
        rw [sum_ones_eq w (p0 :: p1 :: rest'), add_zero] at hd
        exact hd
      · split at h
        · rename_i hall
          have hbits : ∀ v ∈ p0 :: p1 :: rest', w v = 0 ∨ w v = 1 :=
            fun v hv => hb v ((List.all_eq_true.mp hall) v hv)
          split at h
          · rename_i hclq
            obtain ⟨cid, hcid0, hcidRest⟩ := List.any_eq_true.mp hclq
            have hcidAll : ∀ v ∈ p0 :: p1 :: rest', cid ∈ f.cliqueOf.getD v [] := by
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hcid0
              · obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hcidRest) v hv')
                rw [beq_iff_eq.mp hceq] at hmem
                exact hmem
            have hnd' : (p0 :: p1 :: rest').Nodup := by rw [← hrest, ← hP]; exact hnd
            exact sum_bool_of_pairwiseExcl hnd' hbits fun x hx y hy hne =>
              hf.clique x y cid hne (hcidAll x hx) (hcidAll y hy)
          · simp only [Bool.and_eq_true] at h
            exact sum_bool_of_allPairsExclFlex hf.excl hf.clique hbits h.2
        · cases h

private def addParentImpls (f : Facts F) (A P : List Var) (cond : Bool) : Facts F :=
  if !cond then f
  else match P with
    | [] => f
    | [p] => f.addImpls A p
    | _ => f.addMultiImpls A P

omit [DecidableEq F] in
private theorem addParentImpls_sound {f : Facts F} {A P : List Var} {cond : Bool} {w : Var → F}
    (hf : FactsSound w f)
    (h : cond = true → ∀ a ∈ A, w a = 1 → (P.map w).sum = 1) :
    FactsSound w (addParentImpls f A P cond) := by
  unfold addParentImpls
  cases cond with
  | false => exact hf
  | true =>
    cases P with
    | nil => exact hf
    | cons p rest =>
      cases rest with
      | nil =>
        apply hf.addImpls_sound
        intro a ha ha1
        have h1 := h rfl a ha ha1
        simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h1
      | cons _ _ =>
        exact hf.addMultiImpls_sound (h rfl)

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

private theorem recordMixedFormA_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {A P N : List Var} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hndA : A.Nodup) (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hnoA : noRootFrom 1 A.length (0 : F) = true)
    (hor : (A.map w).sum = 0 ∨ (P.map w).sum = 1 + (N.map w).sum) :
    FactsSound w (recordMixedFormA boolSet f A P N) := by
  unfold recordMixedFormA
  by_cases hcond : (isKnownBoolSum boolSet f P &&
      noRootFrom 1 N.length (0 : F) && noRootFrom 1 N.length (-1 : F)) = true
  · rw [if_pos hcond]
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨hPbool, hnoN0⟩, hnoNm1⟩ := hcond
    have hP01 := isKnownBoolSum_sound hndP hb hf hPbool
    let f1 :=
      if A.length * N.length ≤ 4096 || A.length ≤ 4 || N.length ≤ 4 then
        f.addExclPairs A N
      else f
    have hf1 : FactsSound w f1 := by
      dsimp only [f1]; split
      · apply hf.addExclPairs_sound
        intro a ha n hn _ ⟨ha1, hn1⟩
        rcases hor with hA0 | hPN
        · exact sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0
        · rcases hP01 with hP0 | hP1
          · have hNm1 : (N.map w).sum = -1 := by linear_combination hP0 - hPN
            exact sum_ne_of_one_mem hndN hbitsN hnoNm1 hn hn1 hNm1
          · have hN0 : (N.map w).sum = 0 := by linear_combination hP1 - hPN
            exact sum_ne_of_one_mem hndN hbitsN hnoN0 hn hn1 hN0
      · exact hf
    apply addParentImpls_sound hf1
    intro hno0 a ha ha1
    rcases hor with hA0 | hPN
    · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0)
    · rcases hP01 with hP0 | hP1
      · have hNm1 : (N.map w).sum = -1 := by linear_combination hP0 - hPN
        obtain ⟨hsum, hle⟩ := sum_eq_card_bits hndN hbitsN
        rw [hsum] at hNm1
        exact False.elim (noRootFrom_spec hno0 (Nat.zero_le _) (by omega) hNm1)
      · exact hP1
  · rw [if_neg hcond]; exact hf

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

private theorem recordMixedFormB_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {A P N : List Var} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hndA : A.Nodup) (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hnoA : noRootFrom 1 A.length (0 : F) = true)
    (hor : (A.map w).sum = 0 ∨ (P.map w).sum = (N.map w).sum) :
    FactsSound w (recordMixedFormB boolSet f A P N) := by
  unfold recordMixedFormB
  by_cases hcond : (isSubsetSorted A N && isKnownBoolSum boolSet f P &&
      noRootFrom 2 (N.length - 1) (0 : F) && noRootFrom 2 (N.length - 1) (1 : F)) = true
  · rw [if_pos hcond]
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨hsub, hPbool⟩, hnoN0⟩, hnoN1⟩ := hcond
    have hP01 := isKnownBoolSum_sound hndP hb hf hPbool
    have hAN : ∀ v ∈ A, v ∈ N := isSubsetSorted_sound hsub
    have hpair : ∀ a ∈ A, ∀ n ∈ N, a ≠ n → ¬ (w a = 1 ∧ w n = 1) := by
      intro a ha n hn hne ⟨ha1, hn1⟩
      rcases hor with hA0 | hPN
      · exact sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0
      · rcases hP01 with hP0 | hP1
        · exact sum_ne_of_two_mem hndN hbitsN hnoN0 (hAN a ha) hn hne ha1 hn1 (hPN.symm.trans hP0)
        · exact sum_ne_of_two_mem hndN hbitsN hnoN1 (hAN a ha) hn hne ha1 hn1 (hPN.symm.trans hP1)
    let f1 := f.addClique A
    have hf1 : FactsSound w f1 := hf.addClique_sound fun x hx y hy hne => hpair x hx y (hAN y hy) hne
    let f2 :=
      if A.length * N.length ≤ 4096 || A.length ≤ 4 || N.length ≤ 4 then
        f1.addExclPairs A N
      else f1
    have hf2 : FactsSound w f2 := by
      dsimp only [f2]; split
      · exact hf1.addExclPairs_sound hpair
      · exact hf1
    apply addParentImpls_sound hf2
    intro hno1 a ha ha1
    rcases hor with hA0 | hPN
    · exact False.elim (sum_ne_of_one_mem hndA hbitsA hnoA ha ha1 hA0)
    · rcases hP01 with hP0 | hP1
      · exact False.elim (sum_ne_of_one_mem hndN hbitsN hno1 (hAN a ha) ha1 (hPN.symm.trans hP0))
      · exact hP1
  · rw [if_neg hcond]; exact hf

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

private theorem recordMixedPair_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {affU affPM : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hprod : affineDenote w affU * affineDenote w affPM = 0) :
    FactsSound w (recordMixedPair boolSet f affU affPM) := by
  unfold recordMixedPair
  cases hu : uniformOf affU with
  | none => simp [hu]; exact hf
  | some pU =>
    rcases pU with ⟨A, ra⟩
    cases hp : pmAffineOf affPM with
    | none => simp [hu, hp]; exact hf
    | some tPM =>
      rcases tPM with ⟨pos, neg, r⟩
      simp only [hu, hp]
      by_cases hcond : (ra == 0 && A.all boolSet.contains && pos.all boolSet.contains &&
          neg.all boolSet.contains && noRootFrom 1 A.length (0 : F)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
        obtain ⟨⟨⟨⟨rfl, hbA⟩, hbPos⟩, hbNeg⟩, hnoA⟩ := hcond
        obtain ⟨hndA, hsumA⟩ := uniformOf_sound hu
        obtain ⟨hndPos, hndNeg, hdiff⟩ := pmAffineOf_sound hp
        have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
        have hbitsPos : ∀ v ∈ pos, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbPos v hv)
        have hbitsNeg : ∀ v ∈ neg, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbNeg v hv)
        have hor : (A.map w).sum = 0 ∨ (pos.map w).sum - (neg.map w).sum = r := by
          rcases mul_eq_zero.mp hprod with hl | hr
          · exact Or.inl (hsumA w hl)
          · exact Or.inr (hdiff w hr)
        split
        · rename_i hrm1
          have hreq : r = -1 := beq_iff_eq.mp hrm1
          exact recordMixedFormA_sound hb hf hndA hndNeg hndPos hbitsA hbitsPos hnoA
            (hor.imp_right fun hd => by rw [hreq] at hd; linear_combination -hd)
        · split
          · rename_i hr1
            have hreq : r = 1 := beq_iff_eq.mp hr1
            exact recordMixedFormA_sound hb hf hndA hndPos hndNeg hbitsA hbitsNeg hnoA
              (hor.imp_right fun hd => by rw [hreq] at hd; linear_combination hd)
          · split
            · rename_i hr0
              have hreq : r = 0 := beq_iff_eq.mp hr0
              have hor1 : (A.map w).sum = 0 ∨ (pos.map w).sum = (neg.map w).sum :=
                hor.imp_right fun hd => by rw [hreq] at hd; exact sub_eq_zero.mp hd
              have hf1 := recordMixedFormB_sound hb hf hndA hndPos hndNeg hbitsA hbitsNeg hnoA hor1
              exact recordMixedFormB_sound hb hf1 hndA hndNeg hndPos hbitsA hbitsPos hnoA
                (hor1.imp_right Eq.symm)
            · exact hf
      · rw [if_neg hcond]; exact hf

/-- Pass 2b: extract mixed-sign sibling-block exclusions over pre-parsed products
using the cliques and `directBool` forms collected in Pass 1 and Pass 2a. -/
private def collectMixedFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))) : Facts F :=
  mulAffs.foldl (fun acc (affA, affB) =>
    let acc1 := recordMixedPair boolSet acc affA affB
    recordMixedPair boolSet acc1 affB affA) f

private theorem collectMixedFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hmul : ∀ p ∈ mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0) :
    FactsSound w (collectMixedFacts boolSet f mulAffs) := by
  unfold collectMixedFacts
  induction mulAffs generalizing f with
  | nil => exact hf
  | cons p rest ih =>
      rcases p with ⟨affA, affB⟩
      have hprod := hmul (affA, affB) (List.mem_cons_self ..)
      have h1 := recordMixedPair_sound hb hf hprod
      have h2 := recordMixedPair_sound hb h1 (by rw [mul_comm]; exact hprod)
      exact ih h2 (fun x hx => hmul x (List.mem_cons_of_mem _ hx))

/-! ### Pass 2b: Prefix-Zero Chain Cliques, DirectBool, and Parent Implications -/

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

private theorem isKnownBoolAffWithFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {a : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : isKnownBoolAffWithFacts boolSet f a = true) :
    affineDenote w a = 0 ∨ affineDenote w a = 1 := by
  unfold isKnownBoolAffWithFacts at h
  split at h
  · rename_i h1
    exact isKnownBoolAff_sound hb hf.direct h1
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc h
      obtain ⟨⟨ha2, _⟩, hall⟩ := hc
      have hsum := isKnownBoolSum_sound (fastNodup_sound h.1) hb hf h.2
      unfold affineDenote
      rw [sum_all_coeff_eq w 1 a.1 hall, one_mul, ha2, add_zero]
      exact hsum
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc h
        obtain ⟨⟨ha2, _⟩, hall⟩ := hc
        have hsum := isKnownBoolSum_sound (fastNodup_sound h.1) hb hf h.2
        unfold affineDenote
        rw [sum_all_coeff_eq w (-1) a.1 hall, neg_one_mul, ha2]
        rcases hsum with h0 | h1
        · right; rw [h0]; ring
        · left; rw [h1]; ring
      · cases h

private def parentSumOf (boolSet : Std.HashSet Var) (f : Facts F)
    (a : List (Var × F) × F) : Option (List Var) :=
  if a.2 == 0 && !a.1.isEmpty &&
      (a.1.all (fun t => t.2 == 1) || a.1.all (fun t => t.2 == -1)) then
    let P := a.1.map Prod.fst
    if fastNodup P && isKnownBoolSum boolSet f P then some P else none
  else none

private theorem parentSumOf_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {a : List (Var × F) × F} {P : List Var} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : parentSumOf boolSet f a = some P) (hne : affineDenote w a ≠ 0) :
    (P.map w).sum = 1 := by
  unfold parentSumOf at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨ha2, _⟩, hsign⟩ := hc
    dsimp only at h
    split at h
    · rename_i hok
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hok
      have h01 := isKnownBoolSum_sound (fastNodup_sound hok.1) hb hf hok.2
      unfold affineDenote at hne
      rw [ha2, add_zero] at hne
      have hPne : ((a.1.map Prod.fst).map w).sum ≠ 0 := by
        rcases hsign with hall1 | hallm1
        · rw [sum_all_coeff_eq w 1 a.1 hall1, one_mul] at hne
          exact hne
        · rw [sum_all_coeff_eq w (-1) a.1 hallm1, neg_one_mul] at hne
          intro h0; exact hne (by rw [h0, neg_zero])
      exact h01.resolve_left hPne
    · cases h
  · cases h

private def addDirectBoolList (f : Facts F) : List (List (Var × F) × F) → Facts F
  | [] => f
  | x :: rest => addDirectBoolList (f.addDirectBool x) rest

private theorem addDirectBoolList_sound {w : Var → F} :
    ∀ (xs : List (List (Var × F) × F)) (f : Facts F),
      FactsSound w f →
      (∀ x ∈ xs, affineDenote w x = 0 ∨ affineDenote w x = 1) →
      FactsSound w (addDirectBoolList f xs)
  | [], _, hf, _ => hf
  | x :: rest, f, hf, hxs =>
      addDirectBoolList_sound rest (f.addDirectBool x)
        (hf.addDirectBool_sound (hxs x (List.mem_cons_self ..)))
        (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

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

private theorem extractChainCliqueVars_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) :
    ∀ {xs : List (List (Var × F) × F)},
      PairwiseOrtho w xs →
      (∀ u ∈ extractChainCliqueVars boolSet f xs, ∀ v ∈ extractChainCliqueVars boolSet f xs,
        u ≠ v → ¬ (w u = 1 ∧ w v = 1)) ∧
      (∀ u ∈ extractChainCliqueVars boolSet f xs, w u = 1 → ∃ x ∈ xs, affineDenote w x ≠ 0)
  | [], _ =>
      ⟨fun _ h => by simp [extractChainCliqueVars] at h,
       fun _ h => by simp [extractChainCliqueVars] at h⟩
  | x :: rest, ⟨hxOrtho, hrestOrtho⟩ => by
      have ih := extractChainCliqueVars_sound hb hf hrestOrtho
      unfold extractChainCliqueVars
      dsimp only
      cases hu : uniformOf x with
      | none =>
        refine ⟨ih.1, fun u hu hu1 => ?_⟩
        obtain ⟨y, hy, hyne⟩ := ih.2 u hu hu1
        exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
      | some pair =>
        rcases pair with ⟨A, r⟩
        dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.all_eq_true] at hc
          obtain ⟨⟨⟨rfl, hbA⟩, hno1⟩, hclqA⟩ := hc
          obtain ⟨hndA, hsumA⟩ := uniformOf_sound hu
          have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
          have hAxne : ∀ u ∈ A, w u = 1 → affineDenote w x ≠ 0 := by
            intro u huA hu1 hx0
            exact sum_ne_of_one_mem hndA hbitsA hno1 huA hu1 (hsumA w hx0)
          have hAclq : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ (w u = 1 ∧ w v = 1) := by
            intro u huA v hvA hne ⟨hu1, hv1⟩
            rcases hclqA with hlen | ⟨⟨hboolA, hno20⟩, hno21⟩
            · cases A with
              | nil => cases huA
              | cons a tl =>
                cases tl with
                | nil =>
                  simp only [List.mem_singleton] at huA hvA
                  exact hne (huA.trans hvA.symm)
                | cons _ _ => simp at hlen
            · rcases isKnownBoolSum_sound hndA hb hf hboolA with h0 | h1
              · exact sum_ne_of_two_mem hndA hbitsA hno20 huA hvA hne hu1 hv1 h0
              · exact sum_ne_of_two_mem hndA hbitsA hno21 huA hvA hne hu1 hv1 h1
          refine ⟨?_, ?_⟩
          · intro u huM v hvM hne ⟨hu1, hv1⟩
            rcases List.mem_append.mp huM with huA | huR <;>
              rcases List.mem_append.mp hvM with hvA | hvR
            · exact hAclq u huA v hvA hne ⟨hu1, hv1⟩
            · have hxne := hAxne u huA hu1
              obtain ⟨y, hy, hyne⟩ := ih.2 v hvR hv1
              exact (hxOrtho y hy).elim hxne hyne
            · have hxne := hAxne v hvA hv1
              obtain ⟨y, hy, hyne⟩ := ih.2 u huR hu1
              exact (hxOrtho y hy).elim hxne hyne
            · exact ih.1 u huR v hvR hne ⟨hu1, hv1⟩
          · intro u huM hu1
            rcases List.mem_append.mp huM with huA | huR
            · exact ⟨x, List.mem_cons_self .., hAxne u huA hu1⟩
            · obtain ⟨y, hy, hyne⟩ := ih.2 u huR hu1
              exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
        · refine ⟨ih.1, fun u hu hu1 => ?_⟩
          obtain ⟨y, hy, hyne⟩ := ih.2 u hu hu1
          exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩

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

private theorem extractChainUniformVars_sound {boolSet : Std.HashSet Var} {w : Var → F}
    (hb : BoolSound w boolSet) :
    ∀ {xs : List (List (Var × F) × F)} {u : Var},
      u ∈ extractChainUniformVars boolSet xs → w u = 1 →
      ∃ x ∈ xs, affineDenote w x ≠ 0
  | [], _, hu, _ => by cases hu
  | x :: rest, u, hu, hu1 => by
      unfold extractChainUniformVars at hu
      dsimp only at hu
      cases huni : uniformOf x with
      | none =>
        rw [huni] at hu
        obtain ⟨y, hy, hyne⟩ := extractChainUniformVars_sound hb hu hu1
        exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
      | some pair =>
        rcases pair with ⟨A, r⟩
        rw [huni] at hu
        dsimp only at hu
        split at hu
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
          obtain ⟨⟨rfl, hbA⟩, hno1⟩ := hc
          rcases List.mem_append.mp hu with huA | huR
          · obtain ⟨hndA, hsumA⟩ := uniformOf_sound huni
            have hbitsA : ∀ v ∈ A, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbA v hv)
            exact ⟨x, List.mem_cons_self .., fun hx0 =>
              sum_ne_of_one_mem hndA hbitsA hno1 huA hu1 (hsumA w hx0)⟩
          · obtain ⟨y, hy, hyne⟩ := extractChainUniformVars_sound hb huR hu1
            exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩
        · obtain ⟨y, hy, hyne⟩ := extractChainUniformVars_sound hb hu hu1
          exact ⟨y, List.mem_cons_of_mem _ hy, hyne⟩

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

private theorem applyOneChainFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {xs : List (List (Var × F) × F)} {Pend : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (ho : PairwiseOrtho w xs) (hsum : affineDenote w Pend = (xs.map (affineDenote w)).sum) :
    FactsSound w (applyOneChainFacts boolSet f xs Pend) := by
  unfold applyOneChainFacts
  dsimp only
  let f1 :=
    if isKnownBoolAffWithFacts boolSet f Pend then
      addDirectBoolList f xs
    else if isKnownBoolAffWithFacts boolSet f (negAff Pend) then
      addDirectBoolList f (xs.map negAff)
    else f
  have hf1 : FactsSound w f1 := by
    dsimp only [f1]
    by_cases h1 : isKnownBoolAffWithFacts boolSet f Pend = true
    · rw [if_pos h1]
      have hP01 := isKnownBoolAffWithFacts_sound hb hf h1
      apply addDirectBoolList_sound xs f hf
      intro x hx
      rcases pairwiseOrtho_mem_eq_zero_or_sum ho hsum hx with h0 | heq
      · exact Or.inl h0
      · rw [heq]; exact hP01
    · rw [if_neg h1]
      by_cases h2 : isKnownBoolAffWithFacts boolSet f (negAff Pend) = true
      · rw [if_pos h2]
        have hP01 := isKnownBoolAffWithFacts_sound hb hf h2
        have hno := pairwiseOrtho_map_negAff ho
        have hnsum : affineDenote w (negAff Pend) = ((xs.map negAff).map (affineDenote w)).sum := by
          rw [negAff_denote, map_negAff_sum, hsum]
        apply addDirectBoolList_sound (xs.map negAff) f hf
        intro x hx
        rcases pairwiseOrtho_mem_eq_zero_or_sum hno hnsum hx with h0 | heq
        · exact Or.inl h0
        · rw [heq]; exact hP01
      · rw [if_neg h2]; exact hf
  let cVars := extractChainCliqueVars boolSet f1 xs
  let f2 := if hasCommonClique f1 cVars then f1 else f1.addClique cVars
  have hf2 : FactsSound w f2 := by
    dsimp only [f2]
    split
    · exact hf1
    · exact hf1.addClique_sound (extractChainCliqueVars_sound hb hf1 ho).1
  cases hp : parentSumOf boolSet f2 Pend with
  | none => exact hf2
  | some P =>
    apply addParentImpls_sound hf2
    intro _ a ha ha1
    obtain ⟨x, hx, hxne⟩ := extractChainUniformVars_sound hb ha ha1
    have hPendNe : affineDenote w Pend ≠ 0 := by
      rcases pairwiseOrtho_mem_eq_zero_or_sum ho hsum hx with h0 | heq
      · exact False.elim (hxne h0)
      · rw [← heq]; exact hxne
    exact parentSumOf_sound hb hf2 hp hPendNe

private def collectPrefixChainFacts (boolSet : Std.HashSet Var) (f : Facts F)
    (edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F))))
    (edges : List ((List (Var × F) × F) × (List (Var × F) × F))) : Facts F :=
  let chains := collectPrefixChains edgeMap (isKnownBoolAffWithFacts boolSet f) edges
  chains.foldl (fun acc ch => applyOneChainFacts boolSet acc ch.1 ch.2) f

private theorem collectPrefixChainFacts_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {edgeMap : Std.HashMap UInt64 (List ((List (Var × F) × F) × (List (Var × F) × F)))}
    {edges : List ((List (Var × F) × F) × (List (Var × F) × F))} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hedge : EdgeMapSound w edgeMap)
    (hedges : ∀ e ∈ edges, affineDenote w e.1 = 0 ∨ affineDenote w e.2 = 0) :
    FactsSound w (collectPrefixChainFacts boolSet f edgeMap edges) := by
  unfold collectPrefixChainFacts
  have hchains := collectPrefixChains_sound (isBoolAff := isKnownBoolAffWithFacts boolSet f)
    hedge hedges
  suffices ∀ (chs : List (List (List (Var × F) × F) × (List (Var × F) × F))) (acc : Facts F),
      FactsSound w acc →
      (∀ ch ∈ chs, PairwiseOrtho w ch.1 ∧ affineDenote w ch.2 = (ch.1.map (affineDenote w)).sum) →
      FactsSound w (chs.foldl (fun acc ch => applyOneChainFacts boolSet acc ch.1 ch.2) acc) by
    exact this _ f hf hchains
  intro chs
  induction chs with
  | nil => intro acc hacc _; exact hacc
  | cons ch rest ih =>
      intro acc hacc hcs
      have hc := hcs ch (List.mem_cons_self ..)
      exact ih _ (applyOneChainFacts_sound hb hacc hc.1 hc.2)
        (fun x hx => hcs x (List.mem_cons_of_mem _ hx))

/-! ### Pass 2d: DirectBool Cliques, Clique Substitution, and Multi-Parent Implications -/

private def diffBoolOf (a : List (Var × F) × F) : Option (List Var × List Var) :=
  if (a.2 == 0 || a.2 == 1) && ((1 : F) != (-1 : F)) &&
      a.1.all (fun t => t.2 == 1 || t.2 == -1) then
    let pos := (a.1.filter fun t => t.2 == 1).map Prod.fst
    let neg := (a.1.filter fun t => t.2 == -1).map Prod.fst
    if fastNodup pos && fastNodup neg then
      if a.2 == 0 then some (pos, neg) else some (neg, pos)
    else none
  else none

private theorem diffBoolOf_sound {a : List (Var × F) × F} {P N : List Var} {w : Var → F}
    (h : diffBoolOf a = some (P, N))
    (ha01 : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    P.Nodup ∧ N.Nodup ∧ ((P.map w).sum - (N.map w).sum = 0 ∨ (P.map w).sum - (N.map w).sum = 1) := by
  unfold diffBoolOf at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at hc
    obtain ⟨⟨hc01, hneq1⟩, hall⟩ := hc
    have hpart := sum_partition_pm hneq1 w a.1 hall
    simp only [one_mul] at hpart
    dsimp only at h
    split at h
    · rename_i hnd
      simp only [Bool.and_eq_true] at hnd
      have hndPos := fastNodup_sound hnd.1
      have hndNeg := fastNodup_sound hnd.2
      split at h
      · rename_i ha0
        have ha0' : a.2 = 0 := beq_iff_eq.mp ha0
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hndPos, hndNeg, ?_⟩
        unfold affineDenote at ha01
        rw [hpart, ha0', add_zero] at ha01
        exact ha01
      · rename_i haNot0
        have ha1 : a.2 = 1 := hc01.resolve_left (fun hz => haNot0 (beq_iff_eq.mpr hz))
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hndNeg, hndPos, ?_⟩
        unfold affineDenote at ha01
        rw [hpart, ha1] at ha01
        rcases ha01 with h0 | h1
        · right; linear_combination -h0
        · left; linear_combination -h1
    · cases h
  · cases h

omit [Field F] [DecidableEq F] in
private theorem cliqueOf_mono_addClique (f : Facts F) (vs : List Var) (v : Var) (cid : Nat)
    (h : cid ∈ f.cliqueOf.getD v []) : cid ∈ (f.addClique vs).cliqueOf.getD v [] := by
  unfold Facts.addClique
  split
  · exact h
  · exact mem_insertCliqueVars_old f.nextClique vs f.cliqueOf v cid h

private def applyCliqueSubstForCid (f : Facts F) (P N : List Var) (cid : Nat) : Facts F :=
  let C := f.cliqueMembers.getD cid []
  let pSet := Std.HashSet.ofList P
  let restC := C.filter fun v => !pSet.contains v
  let merged := N ++ restC
  if restC.isEmpty || hasCommonClique f merged then f
  else f.addClique merged

private theorem applyCliqueSubstForCid_sound {f : Facts F} {P N : List Var} {cid : Nat} {w : Var → F}
    (hf : FactsSound w f)
    (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hPcid : ∀ p ∈ P, cid ∈ f.cliqueOf.getD p [])
    (hdiff : (P.map w).sum - (N.map w).sum = 0 ∨ (P.map w).sum - (N.map w).sum = 1)
    (hnoN10 : noRootFrom 1 N.length (0 : F) = true)
    (hnoN1m1 : noRootFrom 1 N.length (-1 : F) = true)
    (hnoN20 : noRootFrom 2 (N.length - 1) (0 : F) = true)
    (hnoN2m1 : noRootFrom 2 (N.length - 1) (-1 : F) = true)
    (hnoN21 : noRootFrom 2 (N.length - 1) (1 : F) = true) :
    FactsSound w (applyCliqueSubstForCid f P N cid) := by
  unfold applyCliqueSubstForCid
  dsimp only
  split
  · exact hf
  · have hP01 : (P.map w).sum = 0 ∨ (P.map w).sum = 1 :=
      sum_bool_of_pairwiseExcl hndP hbitsP fun x hx y hy hne =>
        hf.clique x y cid hne (hPcid x hx) (hPcid y hy)
    have hNclq : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ¬ (w x = 1 ∧ w y = 1) := by
      intro x hx y hy hne ⟨hx1, hy1⟩
      rcases hP01 with hP0 | hP1 <;> rcases hdiff with hd0 | hd1
      · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP0 - hd0)
      · exact sum_ne_of_two_mem hndN hbitsN hnoN2m1 hx hy hne hx1 hy1 (by linear_combination hP0 - hd1)
      · exact sum_ne_of_two_mem hndN hbitsN hnoN21 hx hy hne hx1 hy1 (by linear_combination hP1 - hd0)
      · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP1 - hd1)
    let pSet := Std.HashSet.ofList P
    let restC := (f.cliqueMembers.getD cid []).filter fun v => !pSet.contains v
    have hrestCid : ∀ c ∈ restC, cid ∈ f.cliqueOf.getD c [] ∧ c ∉ P := by
      intro c hc
      obtain ⟨hcmem, hnotp⟩ := List.mem_filter.mp hc
      refine ⟨hf.cliqueMem cid c hcmem, fun hcP => ?_⟩
      simp only [Bool.not_eq_true'] at hnotp
      dsimp only [pSet] at hnotp
      rw [Std.HashSet.contains_ofList] at hnotp
      have := List.contains_iff_mem.mpr hcP
      rw [this] at hnotp
      cases hnotp
    have hNrest : ∀ n ∈ N, ∀ c ∈ restC, ¬ (w n = 1 ∧ w c = 1) := by
      intro n hn c hc ⟨hn1, hc1⟩
      obtain ⟨hccid, hcnotP⟩ := hrestCid c hc
      have hPzeros : ∀ p ∈ P, w p = 0 := by
        intro p hp
        have hpc : p ≠ c := fun heq => hcnotP (heq ▸ hp)
        rcases hbitsP p hp with hp0 | hp1
        · exact hp0
        · exact False.elim (hf.clique p c cid hpc (hPcid p hp) hccid ⟨hp1, hc1⟩)
      have hPsum0 : (P.map w).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact hPzeros p hp
      rcases hdiff with hd0 | hd1
      · exact sum_ne_of_one_mem hndN hbitsN hnoN10 hn hn1 (by linear_combination hPsum0 - hd0)
      · exact sum_ne_of_one_mem hndN hbitsN hnoN1m1 hn hn1 (by linear_combination hPsum0 - hd1)
    apply hf.addClique_sound
    intro x hx y hy hne ⟨hx1, hy1⟩
    rcases List.mem_append.mp hx with hxN | hxR <;>
      rcases List.mem_append.mp hy with hyN | hyR
    · exact hNclq x hxN y hyN hne ⟨hx1, hy1⟩
    · exact hNrest x hxN y hyR ⟨hx1, hy1⟩
    · exact hNrest y hyN x hxR ⟨hy1, hx1⟩
    · exact hf.clique x y cid hne (hrestCid x hxR).1 (hrestCid y hyR).1 ⟨hx1, hy1⟩

private def applyCliqueSubstList (f : Facts F) (P N : List Var) : List Nat → Facts F
  | [] => f
  | cid :: rest => applyCliqueSubstList (applyCliqueSubstForCid f P N cid) P N rest

private theorem applyCliqueSubstList_sound {P N : List Var} {w : Var → F}
    (hndP : P.Nodup) (hndN : N.Nodup)
    (hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1) (hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1)
    (hdiff : (P.map w).sum - (N.map w).sum = 0 ∨ (P.map w).sum - (N.map w).sum = 1)
    (hnoN10 : noRootFrom 1 N.length (0 : F) = true)
    (hnoN1m1 : noRootFrom 1 N.length (-1 : F) = true)
    (hnoN20 : noRootFrom 2 (N.length - 1) (0 : F) = true)
    (hnoN2m1 : noRootFrom 2 (N.length - 1) (-1 : F) = true)
    (hnoN21 : noRootFrom 2 (N.length - 1) (1 : F) = true) :
    ∀ (cids : List Nat) (f : Facts F),
      FactsSound w f →
      (∀ cid ∈ cids, ∀ p ∈ P, cid ∈ f.cliqueOf.getD p []) →
      FactsSound w (applyCliqueSubstList f P N cids)
  | [], _, hf, _ => hf
  | cid :: rest, f, hf, hcids => by
      have hf1 := applyCliqueSubstForCid_sound hf hndP hndN hbitsP hbitsN
        (hcids cid (List.mem_cons_self ..)) hdiff hnoN10 hnoN1m1 hnoN20 hnoN2m1 hnoN21
      apply applyCliqueSubstList_sound hndP hndN hbitsP hbitsN hdiff
        hnoN10 hnoN1m1 hnoN20 hnoN2m1 hnoN21 rest _ hf1
      intro c hc p hp
      have hprev := hcids c (List.mem_cons_of_mem _ hc) p hp
      unfold applyCliqueSubstForCid
      dsimp only
      split
      · exact hprev
      · exact cliqueOf_mono_addClique f _ p c hprev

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

private theorem applyOneDirectSubst_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {a : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (ha01 : affineDenote w a = 0 ∨ affineDenote w a = 1) :
    FactsSound w (applyOneDirectSubst boolSet f a) := by
  unfold applyOneDirectSubst
  cases hd : diffBoolOf a with
  | none => exact hf
  | some pair =>
    rcases pair with ⟨P, N⟩
    obtain ⟨hndP, hndN, hdiff⟩ := diffBoolOf_sound hd ha01
    dsimp only
    by_cases hNe : N.isEmpty = true
    · rw [if_pos hNe]
      have hNnil : N = [] := List.isEmpty_iff.mp hNe
      rw [hNnil] at hdiff
      simp only [List.map_nil, List.sum_nil, sub_zero] at hdiff
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨⟨_, hbP⟩, hno0⟩, hno1⟩, _⟩ := hc
        have hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbP v hv)
        apply hf.addClique_sound
        intro x hx y hy hne ⟨hx1, hy1⟩
        rcases hdiff with h0 | h1
        · exact sum_ne_of_two_mem hndP hbitsP hno0 hx hy hne hx1 hy1 h0
        · exact sum_ne_of_two_mem hndP hbitsP hno1 hx hy hne hx1 hy1 h1
      · exact hf
    · rw [if_neg hNe]
      by_cases hPe : P.isEmpty = true
      · rw [if_pos hPe]; exact hf
      · rw [if_neg hPe]
        by_cases hcond : (P.all boolSet.contains && N.all boolSet.contains &&
            noRootFrom 1 N.length (0 : F) && noRootFrom 1 N.length (-1 : F)) = true
        · rw [if_pos hcond]
          simp only [Bool.and_eq_true, List.all_eq_true] at hcond
          obtain ⟨⟨⟨hbP, hbN⟩, hnoN10⟩, hnoN1m1⟩ := hcond
          have hbitsP : ∀ v ∈ P, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbP v hv)
          have hbitsN : ∀ v ∈ N, w v = 0 ∨ w v = 1 := fun v hv => hb v (hbN v hv)
          let f1 :=
            if isKnownBoolSum boolSet f P then
              let fa := addParentImpls f N P true
              if N.length ≥ 2 && noRootFrom 2 (N.length - 1) (0 : F) &&
                  noRootFrom 2 (N.length - 1) (-1 : F) && noRootFrom 2 (N.length - 1) (1 : F) &&
                  !hasCommonClique fa N then
                fa.addClique N
              else fa
            else f
          have hf1 : FactsSound w f1 := by
            dsimp only [f1]
            by_cases hPbool : isKnownBoolSum boolSet f P = true
            · rw [if_pos hPbool]
              have hP01 := isKnownBoolSum_sound hndP hb hf hPbool
              let fa := addParentImpls f N P true
              have hfa : FactsSound w fa := by
                apply addParentImpls_sound hf
                intro _ n hn hn1
                rcases hP01 with hP0 | hP1
                · rcases hdiff with hd0 | hd1
                  · exact False.elim (sum_ne_of_one_mem hndN hbitsN hnoN10 hn hn1 (by linear_combination hP0 - hd0))
                  · exact False.elim (sum_ne_of_one_mem hndN hbitsN hnoN1m1 hn hn1 (by linear_combination hP0 - hd1))
                · exact hP1
              split
              · rename_i hcN
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcN
                obtain ⟨⟨⟨⟨_, hnoN20⟩, hnoN2m1⟩, hnoN21⟩, _⟩ := hcN
                apply hfa.addClique_sound
                intro x hx y hy hne ⟨hx1, hy1⟩
                rcases hP01 with hP0 | hP1 <;> rcases hdiff with hd0 | hd1
                · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP0 - hd0)
                · exact sum_ne_of_two_mem hndN hbitsN hnoN2m1 hx hy hne hx1 hy1 (by linear_combination hP0 - hd1)
                · exact sum_ne_of_two_mem hndN hbitsN hnoN21 hx hy hne hx1 hy1 (by linear_combination hP1 - hd0)
                · exact sum_ne_of_two_mem hndN hbitsN hnoN20 hx hy hne hx1 hy1 (by linear_combination hP1 - hd1)
              · exact hfa
            · rw [if_neg hPbool]; exact hf
          by_cases hsub : (f1.nextClique < 1024 && noRootFrom 2 (N.length - 1) (0 : F) &&
              noRootFrom 2 (N.length - 1) (-1 : F) && noRootFrom 2 (N.length - 1) (1 : F)) = true
          · rw [if_pos hsub]
            simp only [Bool.and_eq_true] at hsub
            obtain ⟨⟨⟨_, hnoN20⟩, hnoN2m1⟩, hnoN21⟩ := hsub
            cases P with
            | nil => exact hf1
            | cons p0 restP =>
              apply applyCliqueSubstList_sound hndP hndN hbitsP hbitsN hdiff
                hnoN10 hnoN1m1 hnoN20 hnoN2m1 hnoN21 _ f1 hf1
              intro cid hcid p hp
              have hfilt := List.mem_filter.mp (List.mem_reverse.mp (List.mem_of_mem_take hcid))
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hfilt.1
              · obtain ⟨cid', hmem, hceq⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hfilt.2) p hp')
                exact beq_iff_eq.mp hceq ▸ hmem
          · rw [if_neg hsub]; exact hf1
        · rw [if_neg hcond]; exact hf

private def collectDirectSubstFacts (boolSet : Std.HashSet Var) : Nat → Facts F → Facts F
  | 0, f => f
  | fuel + 1, f =>
      let f' := f.directList.foldl (applyOneDirectSubst boolSet) f
      if f'.nextClique > f.nextClique then
        collectDirectSubstFacts boolSet fuel f'
      else f'

private theorem collectDirectSubstFacts_sound {boolSet : Std.HashSet Var} {w : Var → F}
    (hb : BoolSound w boolSet) :
    ∀ (fuel : Nat) (f : Facts F),
      FactsSound w f → FactsSound w (collectDirectSubstFacts boolSet fuel f)
  | 0, _, hf => hf
  | fuel + 1, f, hf => by
      unfold collectDirectSubstFacts
      have hfold : ∀ (ds : List (List (Var × F) × F)) (acc : Facts F),
          FactsSound w acc →
          (∀ a ∈ ds, affineDenote w a = 0 ∨ affineDenote w a = 1) →
          FactsSound w (ds.foldl (applyOneDirectSubst boolSet) acc) := by
        intro ds
        induction ds with
        | nil => intro acc hacc _; exact hacc
        | cons a rest ih =>
            intro acc hacc hds
            exact ih _ (applyOneDirectSubst_sound hb hacc (hds a (List.mem_cons_self ..)))
              (fun x hx => hds x (List.mem_cons_of_mem _ hx))
      have hf' := hfold f.directList f hf hf.directList
      dsimp only
      split
      · exact collectDirectSubstFacts_sound hb fuel _ hf'
      · exact hf'

omit [DecidableEq F] in
theorem affine_filter_forced {forcedSet : Std.HashSet Var} {w : Var → F}
    (hf : ForcedSound w forcedSet) :
    ∀ ts : List (Var × F),
      ((ts.filter fun t => !forcedSet.contains t.1).map fun t => t.2 * w t.1).sum =
        (ts.map fun t => t.2 * w t.1).sum
  | [] => rfl
  | (v, k) :: rest => by
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hfv : forcedSet.contains v with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, affine_filter_forced hf rest,
          hf v hfv, mul_zero, zero_add]
      | false =>
        simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons,
          affine_filter_forced hf rest]

private def checkBuiltSignedCert (boolSet : Std.HashSet Var) (f : Facts F)
    (target : List (Var × F)) : Bool :=
  match buildSignedCert boolSet f (target.map fun t => (t.1, t.2 == 1)) with
  | some cert =>
      checkSignedCert boolSet f .none cert &&
        decide (normalizeTerms (certCollect (1 : F) cert []) = target)
  | none => false

private theorem checkBuiltSignedCert_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {target : List (Var × F)} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : checkBuiltSignedCert boolSet f target = true) :
    (target.map fun t => t.2 * w t.1).sum = 0 ∨ (target.map fun t => t.2 * w t.1).sum = 1 := by
  unfold checkBuiltSignedCert at h
  cases hbuild : buildSignedCert boolSet f (target.map fun t => (t.1, t.2 == 1)) with
  | none => simp [hbuild] at h
  | some cert =>
    simp only [hbuild, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hchk, hnorm⟩ := h
    have hcden := (checkSignedCert_sound hb hf .none cert hchk).1
    have hsumEq : (target.map fun t => t.2 * w t.1).sum = SignedCert.denote w cert := by
      rw [← hnorm, normalizeTerms_sum, certCollect_sum]
      simp
    rw [hsumEq]; exact hcden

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

private theorem boolAffineCheckRaw_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {aff : List (Var × F) × F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hok : boolAffineCheckRaw boolSet f aff = true) :
    affineDenote w aff = 0 ∨ affineDenote w aff = 1 := by
  rcases aff with ⟨terms, c⟩
  unfold boolAffineCheckRaw at hok
  dsimp only at hok
  split at hok
  · rename_i hdir
    exact checkDirectBool_sound hf hdir
  · have hdenLive : affineDenote w (terms, c) =
        affineDenote w (terms.filter (fun t => !f.forced.contains t.1), c) := by
      unfold affineDenote; rw [affine_filter_forced hf.forced terms]
    set live := terms.filter fun t => !f.forced.contains t.1
    split at hok
    · rename_i hempty
      have hnil : live = [] := List.isEmpty_iff.mp hempty
      rw [hdenLive, hnil]
      simp only [affineDenote, List.map_nil, List.sum_nil, zero_add]
      simp only [Bool.or_eq_true, beq_iff_eq] at hok
      exact hok
    · split at hok
      · rename_i hdirLive
        rw [hdenLive]; exact checkDirectBool_sound hf hdirLive
      · split at hok
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hcond
          obtain ⟨hc01, hlive⟩ := hcond
          set target := if c == 0 then live else negTerms live
          have htargetBits : ∀ v ∈ target.map Prod.fst, w v = 0 ∨ w v = 1 := by
            intro v hv
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
            dsimp only [target] at ht
            split at ht
            · exact hb t.1 (hlive t ht).2
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
              exact hb u.1 (hlive u hu).2
          have htargetVal :
              ((target.map fun t => t.2 * w t.1).sum = 0 ∨
                (target.map fun t => t.2 * w t.1).sum = 1) →
              affineDenote w (terms, c) = 0 ∨ affineDenote w (terms, c) = 1 := by
            intro ht01
            rw [hdenLive]; unfold affineDenote
            rcases hc01 with rfl | rfl
            · simp only [target, beq_self_eq_true, ↓reduceIte] at ht01
              simpa [add_zero] using ht01
            · have hne : ((1 : F) == 0) = false := by
                cases h : ((1 : F) == 0) with
                | false => rfl
                | true => exact False.elim (one_ne_zero (beq_iff_eq.mp h))
              simp only [target, hne, Bool.false_eq_true, ↓reduceIte, negTerms_sum] at ht01
              rcases ht01 with h0 | h1
              · right; linear_combination -h0
              · left; linear_combination -h1
          apply htargetVal
          split at hok
          · rename_i hcert
            exact checkBuiltSignedCert_sound hb hf hcert
          · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
            obtain ⟨hall1, hpairs⟩ := hok
            have hsum := sum_bool_of_allPairsExclFlex hf.excl hf.clique htargetBits hpairs
            have hrewAux : ∀ ls : List (Var × F), (∀ t ∈ ls, t.2 = 1) →
                (ls.map fun t => t.2 * w t.1).sum = ((ls.map Prod.fst).map w).sum := by
              intro ls
              induction ls with
              | nil => intro _; rfl
              | cons t tl ih =>
                  intro hls
                  have ht1 : t.2 = 1 := hls t (List.mem_cons_self ..)
                  simp [ht1, ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))]
            rw [hrewAux target hall1]
            exact hsum
        · cases hok

/-- Fast affine check: checks `directBool`, forced-zero elimination, linear-time
hierarchical `SignedCert` (arbitrary-depth nested/propagated choice trees),
and bounded pairwise-exclusion fallback. -/
def boolAffineCheck (boolSet : Std.HashSet Var) (f : Facts F) (e : ArithExpr F) : Bool :=
  match affineOf e with
  | none => false
  | some aff => boolAffineCheckRaw boolSet f aff

theorem boolAffineCheck_sound {boolSet : Std.HashSet Var} {f : Facts F}
    {e : ArithExpr F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hok : boolAffineCheck boolSet f e = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold boolAffineCheck at hok
  cases haff : affineOf e with
  | none => simp [haff] at hok
  | some aff =>
    simp only [haff] at hok
    rw [affineOf_denote w haff]
    exact boolAffineCheckRaw_sound hb hf hok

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

theorem dfsSteps_sound {e : ArithExpr F} {forced : Std.HashSet Var}
    {exclPairs : Std.HashSet (Var × Var)} {cliqueOf : Std.HashMap Var (List Nat)} {w : Var → F}
    (hf : ForcedSound w forced) (he : ExclSound w exclPairs) (hc : CliqueSound w cliqueOf) :
    ∀ (steps : List (Var × List (ArithExpr F))) (fixed assigned : List Var) (fuel : Nat),
      (dfsSteps e forced exclPairs cliqueOf assigned fuel steps).1 = true →
      (∀ u ∈ assigned, u ∈ fixed) →
      (∀ u ∈ fixed, w u = indicator assigned u) →
      (∀ v ∈ steps.map Prod.fst, w v = 0 ∨ w v = 1) →
      (∀ v ∈ steps.map Prod.fst, v ∉ fixed) →
      (steps.map Prod.fst).Nodup →
      (∀ i : Fin steps.length, ∀ c ∈ steps[i].2,
        c.denote w = 0 ∧
          ∀ u ∈ varsOf c, u ∈ (steps.take (i.1 + 1)).map Prod.fst ++ fixed) →
      (∀ u ∈ varsOf e, u ∈ steps.map Prod.fst ++ fixed) →
      e.denote w = 0 ∨ e.denote w = 1
  | [], fixed, assigned, fuel, hok, _, hagree, _, _, _, _, hevars => by
      simp only [dfsSteps, Bool.or_eq_true, decide_eq_true_eq] at hok
      have hcongr : e.denote w = e.denote (indicator assigned) :=
        denote_congr_vars e fun u hu => hagree u (by simpa using hevars u hu)
      rw [hcongr]
      exact hok
  | (v, ready) :: rest, fixed, assigned, fuel, hok, hassSub, hagree, hbits, hdisj, hnd, hready, hevars => by
      cases fuel with
      | zero => simp [dfsSteps] at hok
      | succ fuel' =>
        have hv_bits : w v = 0 ∨ w v = 1 := hbits v (List.mem_cons_self ..)
        have hv_nfixed : v ∉ fixed := hdisj v (List.mem_cons_self ..)
        have hv_nass : v ∉ assigned := fun h => hv_nfixed (hassSub v h)
        have hnd' := List.nodup_cons.mp hnd
        have hready0 : ∀ c ∈ ready, c.denote w = 0 ∧ ∀ u ∈ varsOf c, u ∈ v :: fixed := by
          intro c hc
          have h0 := hready ⟨0, by simp⟩ c hc
          simpa using h0
        have hreadyRest : ∀ i : Fin rest.length, ∀ c ∈ rest[i].2,
            c.denote w = 0 ∧ ∀ u ∈ varsOf c, u ∈ (rest.take (i.1 + 1)).map Prod.fst ++ (v :: fixed) := by
          intro i c hc
          have hi := hready ⟨i.1 + 1, by simp⟩ c hc
          refine ⟨hi.1, fun u hu => ?_⟩
          have hm := hi.2 u hu
          simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.mem_cons,
            List.mem_append] at hm ⊢
          rcases hm with rfl | hm' | hm'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hm'
          · exact Or.inr (Or.inr hm')
        have hevars' : ∀ u ∈ varsOf e, u ∈ rest.map Prod.fst ++ (v :: fixed) := by
          intro u hu
          have hm := hevars u hu
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hm ⊢
          rcases hm with rfl | hm' | hm'
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hm'
          · exact Or.inr (Or.inr hm')
        have hdisj' : ∀ u ∈ rest.map Prod.fst, u ∉ v :: fixed := by
          intro u hu hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hnd'.1 hu
          · exact hdisj u (List.mem_cons_of_mem _ hu) hmem'
        have hbits' : ∀ u ∈ rest.map Prod.fst, w u = 0 ∨ w u = 1 :=
          fun u hu => hbits u (List.mem_cons_of_mem _ hu)
        unfold dfsSteps at hok
        dsimp only at hok
        rcases hv_bits with hv0 | hv1
        · have hagree0 : ∀ u ∈ v :: fixed, w u = indicator assigned u := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simp [indicator, hv_nass, hv0]
            · exact hagree u hu'
          have hreadyTrue : (ready.all fun c => decide (c.denote (indicator assigned) = 0)) = true := by
            apply List.all_eq_true.mpr
            intro c hc
            have hce : c.denote w = c.denote (indicator assigned) :=
              denote_congr_vars c fun u hu => hagree0 u ((hready0 c hc).2 u hu)
            rw [decide_eq_true_eq, ← hce]
            exact (hready0 c hc).1
          simp only [hreadyTrue, ↓reduceIte] at hok
          cases hrec : dfsSteps e forced exclPairs cliqueOf assigned fuel' rest with
          | mk ok0 f1 =>
            simp only [hrec] at hok
            cases ok0 with
            | false => simp at hok
            | true =>
              exact dfsSteps_sound hf he hc rest (v :: fixed) assigned fuel'
                (by simp [hrec]) (fun u hu => List.mem_cons_of_mem _ (hassSub u hu))
                hagree0 hbits' hdisj' hnd'.2 hreadyRest hevars'
        · have hagree1 : ∀ u ∈ v :: fixed, w u = indicator (v :: assigned) u := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · simp [indicator, hv1]
            · have huv : u ≠ v := fun heq => hv_nfixed (heq ▸ hu')
              have : (indicator (v :: assigned) u : F) = indicator assigned u := by
                simp [indicator, huv]
              rw [this]
              exact hagree u hu'
          have hreadyTrue1 : (ready.all fun c => decide (c.denote (indicator (v :: assigned)) = 0)) = true := by
            apply List.all_eq_true.mpr
            intro c hc
            have hce : c.denote w = c.denote (indicator (v :: assigned)) :=
              denote_congr_vars c fun u hu => hagree1 u ((hready0 c hc).2 u hu)
            rw [decide_eq_true_eq, ← hce]
            exact (hready0 c hc).1
          have hnotForced : forced.contains v = false := by
            cases hfc : forced.contains v with
            | false => rfl
            | true =>
              have : (1 : F) = 0 := hv1 ▸ hf v hfc
              exact False.elim (one_ne_zero this)
          have hnotExcl : assigned.any (fun u => pairExcl exclPairs cliqueOf u v) = false := by
            cases hxe : assigned.any (fun u => pairExcl exclPairs cliqueOf u v) with
            | false => rfl
            | true =>
              obtain ⟨u, hu, hex⟩ := List.any_eq_true.mp hxe
              have hu1 : w u = 1 := by
                rw [hagree u (hassSub u hu)]
                simp [indicator, hu]
              exact False.elim (pairExcl_sound he hc hex ⟨hu1, hv1⟩)
          cases hbranch0 : (if ready.all fun c => decide (c.denote (indicator assigned) = 0)
              then dfsSteps e forced exclPairs cliqueOf assigned fuel' rest else (true, fuel')) with
          | mk ok0 f1 =>
            simp only [hbranch0] at hok
            cases ok0 with
            | false => simp at hok
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotForced, hnotExcl,
                Bool.or_false, hreadyTrue1] at hok
              exact dfsSteps_sound hf he hc rest (v :: fixed) (v :: assigned) f1
                hok (fun u hu => by
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (hassSub u hu'))
                hagree1 hbits' hdisj' hnd'.2 hreadyRest hevars'

/-- Bucket `localCs` along `cols`, placing each constraint at the first step
where all its variables are in `v :: fixed`. -/
def bucketStepsAux (fixed : List Var) :
    List Var → List (ArithExpr F) → List (Var × List (ArithExpr F))
  | [], _ => []
  | v :: vs, remCs =>
      let fixed' := v :: fixed
      let (ready, later) := remCs.partition fun c => (varsOf c).all (· ∈ fixed')
      (v, ready) :: bucketStepsAux fixed' vs later

omit [Field F] [DecidableEq F] in
theorem bucketStepsAux_map_fst (fixed : List Var) :
    ∀ (cols : List Var) (remCs : List (ArithExpr F)),
      (bucketStepsAux fixed cols remCs).map Prod.fst = cols
  | [], _ => rfl
  | v :: vs, remCs => by
      simp [bucketStepsAux, bucketStepsAux_map_fst (v :: fixed) vs]

omit [DecidableEq F] in
theorem bucketStepsAux_ready {w : Var → F} :
    ∀ (cols : List Var) (fixed : List Var) (remCs : List (ArithExpr F)),
      (∀ c ∈ remCs, c.denote w = 0) →
      ∀ i : Fin (bucketStepsAux fixed cols remCs).length,
        ∀ c ∈ (bucketStepsAux fixed cols remCs)[i].2,
          c.denote w = 0 ∧
            ∀ u ∈ varsOf c,
              u ∈ ((bucketStepsAux fixed cols remCs).take (i.1 + 1)).map Prod.fst ++ fixed
  | [], _, _, _, i, _, _ => Fin.elim0 i
  | v :: vs, fixed, remCs, hrem, ⟨0, _⟩, c, hc => by
      simp only [bucketStepsAux, List.partition_eq_filter_filter, Fin.getElem_fin,
        List.getElem_cons_zero, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hc
      refine ⟨hrem c hc.1, fun u hu => ?_⟩
      simpa [bucketStepsAux] using hc.2 u hu
  | v :: vs, fixed, remCs, hrem, ⟨k + 1, hk⟩, c, hc => by
      simp only [bucketStepsAux, List.partition_eq_filter_filter, Fin.getElem_fin,
        List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] at hk hc ⊢
      have hlater : ∀ d ∈ remCs.filter (not ∘ fun c => (varsOf c).all (· ∈ v :: fixed)), d.denote w = 0 :=
        fun d hd => hrem d (List.mem_filter.mp hd).1
      have ih := bucketStepsAux_ready vs (v :: fixed) _ hlater ⟨k, hk⟩ c hc
      refine ⟨ih.1, fun u hu => ?_⟩
      have hm := ih.2 u hu
      simp only [List.take_succ_cons, List.map_cons, List.cons_append, List.mem_cons,
        List.mem_append] at hm ⊢
      rcases hm with hm' | rfl | hm'
      · exact Or.inr (Or.inl hm')
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hm')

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

theorem runVerifiedDfs_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {e : ArithExpr F} {cols : List Var} {cIdxs : List Nat} {fuel : Nat} {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (hok : runVerifiedDfs cs.toArray boolSet f e cols cIdxs fuel = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold runVerifiedDfs at hok
  dsimp only at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true, List.all_eq_true] at hcond
    obtain ⟨⟨hnd, hbool⟩, hesub⟩ := hcond
    set localCs := cIdxs.filterMap fun idx => cs.toArray[idx]?
    have hlocalSat : ∀ c ∈ localCs, c.denote w = 0 := by
      intro c hc
      obtain ⟨idx, _, hget⟩ := List.mem_filterMap.mp hc
      have hmem : c ∈ cs := by
        cases hlt : decide (idx < cs.toArray.size) with
        | false =>
          have hge : ¬ idx < cs.toArray.size := by simpa using hlt
          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        | true =>
          have hlt' : idx < cs.toArray.size := of_decide_eq_true hlt
          rw [Array.getElem?_eq_getElem hlt', Option.some.injEq] at hget
          subst hget
          exact Array.getElem_mem_toList hlt'
      exact sat c hmem
    set steps := bucketStepsAux [] cols localCs
    have hfst : steps.map Prod.fst = cols := bucketStepsAux_map_fst [] cols localCs
    exact dfsSteps_sound hf.forced hf.excl hf.clique steps [] [] fuel hok
      (fun _ hu => by cases hu)
      (fun _ hu => by cases hu)
      (fun v hv => hb v (hbool v (hfst ▸ hv)))
      (fun _ _ hu => by cases hu)
      (hfst ▸ fastNodup_sound hnd)
      (bucketStepsAux_ready cols [] localCs hlocalSat)
      (fun u hu => by
        have h1 := hesub u hu
        rw [Std.HashSet.contains_ofList] at h1
        simp [hfst, List.contains_iff_mem.mp h1])
  · cases hok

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

theorem checkExprDfs_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {boolZeros : Array (Nat × List Var)} {varToZeros : Std.HashMap Var (List Nat)}
    {w : Var → F} {e : ArithExpr F} {expand : Bool} {fuel : Nat}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : checkExprDfs cs.toArray boolSet f boolZeros varToZeros e expand fuel = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  simp only [checkExprDfs] at h
  split at h
  · cases h
  · exact runVerifiedDfs_sound sat hb hf h

private def isConstOne : ArithExpr F → Bool
  | .const k => k == 1
  | _ => false

private theorem isConstOne_sound {e : ArithExpr F} (h : isConstOne e = true) (w : Var → F) :
    e.denote w = 1 := by
  cases e with
  | const k =>
    simp only [isConstOne, beq_iff_eq] at h
    simp [Scalar.Circuit.ArithExpr.denote, h]
  | var _ | add _ _ | sub _ _ | mul _ _ => simp [isConstOne] at h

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

theorem checkExprNoDfs_sound {boolSet : Std.HashSet Var} {f : Facts F} {w : Var → F}
    (hb : BoolSound w boolSet) (hf : FactsSound w f) :
    ∀ {e : ArithExpr F}, checkExprNoDfs boolSet f e = true → e.denote w = 0 ∨ e.denote w = 1
  | .const k, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true, beq_iff_eq] at h
      simpa [Scalar.Circuit.ArithExpr.denote] using h
  | .var v, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true] at h
      simp only [Scalar.Circuit.ArithExpr.denote]
      rcases h with hforced | hbool
      · exact Or.inl (hf.forced v hforced)
      · exact hb v hbool
  | .mul x y, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | haff
      · have bx := checkExprNoDfs_sound hb hf hx
        have byy := checkExprNoDfs_sound hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote]
        rcases bx with bx | bx <;> rcases byy with byy | byy <;> simp [bx, byy]
      · exact boolAffineCheck_sound hb hf haff
  | .sub x y, h => by
      simp only [checkExprNoDfs, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | haff
      · have one := isConstOne_sound hx w
        have byy := checkExprNoDfs_sound hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote, one]
        rcases byy with byy | byy <;> simp [byy]
      · exact boolAffineCheck_sound hb hf haff
  | .add x y, h => boolAffineCheck_sound hb hf h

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

theorem checkExprFallback_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {boolZeros : Array (Nat × List Var)} {varToZeros : Std.HashMap Var (List Nat)}
    {w : Var → F} {e : ArithExpr F}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f)
    (h : checkExprFallback cs cs.toArray boolSet f boolZeros varToZeros e = true) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold checkExprFallback at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((haff | h1) | h2) | hdir
  · exact boolAffineCheck_sound hb hf haff
  · exact checkExprDfs_sound sat hb hf h1
  · exact checkExprDfs_sound sat hb hf h2
  · exact boolDirect_sound hdir sat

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

theorem checkExprFast_sound {cs : List (ArithExpr F)}
    {boolSet : Std.HashSet Var} {f : Facts F}
    {boolZeros : Array (Nat × List Var)} {varToZeros : Std.HashMap Var (List Nat)}
    {w : Var → F}
    (sat : Scalar.Circuit.Satisfies cs w)
    (hb : BoolSound w boolSet) (hf : FactsSound w f) :
    ∀ {e : ArithExpr F},
      checkExprFast cs cs.toArray boolSet f boolZeros varToZeros e = true →
      e.denote w = 0 ∨ e.denote w = 1
  | .const k, h => by
      simp only [checkExprFast, Bool.or_eq_true, beq_iff_eq] at h
      simpa [Scalar.Circuit.ArithExpr.denote] using h
  | .var v, h => by
      simp only [checkExprFast, Bool.or_eq_true] at h
      simp only [Scalar.Circuit.ArithExpr.denote]
      rcases h with hforced | hbool
      · exact Or.inl (hf.forced v hforced)
      · exact hb v hbool
  | .mul x y, h => by
      simp only [checkExprFast, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | hfb
      · have bx := checkExprFast_sound sat hb hf hx
        have byy := checkExprFast_sound sat hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote]
        rcases bx with bx | bx <;> rcases byy with byy | byy <;> simp [bx, byy]
      · exact checkExprFallback_sound sat hb hf hfb
  | .sub x y, h => by
      simp only [checkExprFast, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hx, hy⟩ | hfb
      · have one : x.denote w = 1 := by
          rcases hx with h1 | hpoly
          · exact isConstOne_sound h1 w
          · have hp := Poly.Identical.denote w hpoly
            rw [Poly.denote_ofExpr] at hp
            simp only [Poly.denote, Poly.const, Mono.eval, List.map_cons, List.map_nil,
              List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero] at hp
            exact hp
        have byy := checkExprFast_sound sat hb hf hy
        simp only [Scalar.Circuit.ArithExpr.denote, one]
        rcases byy with byy | byy <;> simp [byy]
      · exact checkExprFallback_sound sat hb hf hfb
  | .add x y, h => checkExprFallback_sound sat hb hf h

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

omit [Field F] in
private theorem mem_fastDedupExprAux :
    ∀ (xs : List (ArithExpr F)) (seen : Std.HashMap UInt64 (List (ArithExpr F)))
      (acc : List (ArithExpr F)),
      (∀ k y, y ∈ seen.getD k [] → y ∈ acc) →
      ∀ z, (z ∈ acc ∨ z ∈ xs) → z ∈ fastDedupExprAux seen acc xs
  | [], _, _, _, _, hz => hz.elim id (fun h => by cases h)
  | x :: rest, seen, acc, hinv, z, hz => by
      unfold fastDedupExprAux
      dsimp only
      by_cases hcont : ((seen.getD (exprHash x) []).any (fun y => decide (y = x))) = true
      · rw [if_pos hcont]
        obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hcont
        have hxacc : x ∈ acc := (of_decide_eq_true hxy) ▸ hinv (exprHash x) y hy
        apply mem_fastDedupExprAux rest seen acc hinv z
        rcases hz with hza | hzx
        · exact Or.inl hza
        · rcases List.mem_cons.mp hzx with rfl | hzr
          · exact Or.inl hxacc
          · exact Or.inr hzr
      · rw [if_neg hcont]
        have hinv' : ∀ k y,
            y ∈ (seen.insert (exprHash x) (x :: seen.getD (exprHash x) [])).getD k [] →
            y ∈ x :: acc := by
          intro k y hy
          rw [Std.HashMap.getD_insert] at hy
          by_cases hk : (exprHash x == k) = true
          · rw [if_pos hk] at hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hinv (exprHash x) y hy')
          · rw [if_neg hk] at hy
            exact List.mem_cons_of_mem _ (hinv k y hy)
        apply mem_fastDedupExprAux rest _ (x :: acc) hinv' z
        rcases hz with hza | hzx
        · exact Or.inl (List.mem_cons_of_mem _ hza)
        · rcases List.mem_cons.mp hzx with rfl | hzr
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hzr

omit [Field F] in
private theorem mem_fastDedupExpr {xs : List (ArithExpr F)} {z : ArithExpr F}
    (hz : z ∈ xs) : z ∈ fastDedupExpr xs :=
  mem_fastDedupExprAux xs {} [] (fun _ _ h => by simp at h) z (Or.inr hz)

/-! ### Virtual-variable lifting for composite affine booleans

When upstream propagation eliminates a boolean match-arm selector `s := A`
(where `A` is a multi-variable affine expression containing non-boolean
variables), `A · (A - 1) = 0` lands in `pre.directList` while `A` appears inside
clique constraints and enables. Introducing a fresh virtual variable `vid` with
`w' vid := affineDenote w A` turns `A` back into a single boolean variable in
`boolSet`, letting the existing prefix-chain / clique / `SignedCert` machinery
discharge the enable in linear time without DFS. -/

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

private theorem substCompositeAff_denote (w' : Var → F) (vid piv : Var) (pivCoeff : F)
    (A aff : List (Var × F) × F) (hvid : w' vid = affineDenote w' A) :
    affineDenote w' (substCompositeAff vid piv pivCoeff A aff) = affineDenote w' aff := by
  unfold substCompositeAff
  cases findCoeff piv aff.1 with
  | none => rfl
  | some b =>
    dsimp only
    rw [addAff_denote, addAff_denote, scaleAffine_denote]
    have hterm : affineDenote w' ([(vid, b * pivCoeff⁻¹)], (0 : F)) =
        (b * pivCoeff⁻¹) * affineDenote w' A := by
      simp [affineDenote, hvid]
    rw [hterm]
    ring

private def affFresh (vid : Var) (a : List (Var × F) × F) : Bool :=
  a.1.all fun t => t.1 != vid

private theorem affineDenote_update_ne (w : Var → F) (vid : Var) (val : F) :
    ∀ (a : List (Var × F) × F), affFresh vid a = true →
      affineDenote (fun v => if v = vid then val else w v) a = affineDenote w a := by
  intro ⟨ts, c⟩ h
  unfold affineDenote
  unfold affFresh at h
  dsimp only at h ⊢
  congr 1
  induction ts with
  | nil => rfl
  | cons hd rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    simp only [List.map_cons, List.sum_cons]
    rw [if_neg h.1, ih h.2]

private theorem boolSound_update_insert {w : Var → F} {S : Std.HashSet Var} {vid : Var} {val : F}
    (hb : BoolSound w S) (hval : val = 0 ∨ val = 1) :
    BoolSound (fun v => if v = vid then val else w v) (S.insert vid) := by
  intro u hu
  by_cases huv : u = vid
  · subst huv; simp [hval]
  · dsimp only
    rw [if_neg huv]
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
    rcases hu with hEq | hIn
    · subst hEq; exact absurd rfl huv
    · exact hb u hIn

private def buildDirectBoolMap (dbl : List (List (Var × F) × F)) :
    Std.HashMap UInt64 (List (List (Var × F) × F)) :=
  dbl.foldl insertDirectBoolMap {}

private theorem buildDirectBoolMap_sound {w : Var → F} {dbl : List (List (Var × F) × F)}
    (hdbl : ∀ a ∈ dbl, affineDenote w a = 0 ∨ affineDenote w a = 1) :
    DirectBoolSound w (buildDirectBoolMap dbl) := by
  unfold buildDirectBoolMap
  suffices ∀ (ds : List (List (Var × F) × F)) (acc : Std.HashMap UInt64 (List (List (Var × F) × F))),
      DirectBoolSound w acc → (∀ a ∈ ds, affineDenote w a = 0 ∨ affineDenote w a = 1) →
      DirectBoolSound w (ds.foldl insertDirectBoolMap acc) by
    exact this dbl {} (fun _ _ h => by simp at h) hdbl
  intro ds
  induction ds with
  | nil => intro acc hacc _; exact hacc
  | cons a rest ih =>
    intro acc hacc ha
    exact ih _ (directBoolSound_insert hacc (ha a (List.mem_cons_self ..)))
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))

private structure VirtState (F : Type) where
  boolSet : Std.HashSet Var
  dbl : List (List (Var × F) × F)
  linAffs : List (List (Var × F) × F)
  mulAffs : List ((List (Var × F) × F) × (List (Var × F) × F))
  remItems : List (ArithExpr F × Option (List (Var × F) × F))

private structure VirtStateSound (wOrig w : Var → F) (st : VirtState F) : Prop where
  bool : BoolSound w st.boolSet
  dblOk : ∀ a ∈ st.dbl, affineDenote w a = 0 ∨ affineDenote w a = 1
  linOk : ∀ a ∈ st.linAffs, affineDenote w a = 0
  mulOk : ∀ p ∈ st.mulAffs, affineDenote w p.1 * affineDenote w p.2 = 0
  remOk : ∀ e a, (e, some a) ∈ st.remItems → e.denote wOrig = affineDenote w a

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

private theorem selectCompositeAux_mem (boolSet : Std.HashSet Var) :
    ∀ (dbl : List (List (Var × F) × F)) (best : Option ((List (Var × F) × F) × Var × F × Nat))
      {res : (List (Var × F) × F) × Var × F × Nat},
      selectCompositeAux boolSet dbl best = some res →
      (best = some res ∨ res.1 ∈ dbl) := by
  intro dbl
  induction dbl with
  | nil => intro best res h; exact Or.inl h
  | cons a rest ih =>
    intro best res h
    unfold selectCompositeAux at h
    rcases ih _ h with hbest' | hrest
    · cases hp : findNonBoolPivot boolSet a.1 with
      | none =>
        simp only [hp] at hbest'
        exact Or.inl hbest'
      | some p =>
        rcases p with ⟨piv, pivCoeff⟩
        simp only [hp] at hbest'
        cases best with
        | none =>
          simp only [Option.some.injEq] at hbest'
          subst hbest'
          exact Or.inr (List.mem_cons_self ..)
        | some b =>
          dsimp only at hbest'
          by_cases hsc : a.1.length * 2 + (if a.2 == 0 then 0 else 1) < b.2.2.2
          · simp only [hsc, ↓reduceIte, Option.some.injEq] at hbest'
            subst hbest'
            exact Or.inr (List.mem_cons_self ..)
          · simp only [hsc, ↓reduceIte] at hbest'
            exact Or.inl hbest'
    · exact Or.inr (List.mem_cons_of_mem _ hrest)

private theorem selectComposite_mem {boolSet : Std.HashSet Var} {dbl : List (List (Var × F) × F)}
    {a : List (Var × F) × F} {piv : Var} {k : F}
    (h : selectComposite boolSet dbl = some (a, piv, k)) : a ∈ dbl := by
  unfold selectComposite at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨a', piv', k', _⟩, haux, heq⟩
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, _, _⟩ := heq
  rcases selectCompositeAux_mem boolSet dbl none haux with hnone | hmem
  · cases hnone
  · exact hmem

private def applyCompositeLift (vid piv : Var) (pivCoeff : F)
    (A : List (Var × F) × F) (st : VirtState F) : VirtState F :=
  let sub := substCompositeAff vid piv pivCoeff A
  { boolSet := st.boolSet.insert vid
    dbl := st.dbl.map sub
    linAffs := st.linAffs.map sub
    mulAffs := st.mulAffs.map fun p => (sub p.1, sub p.2)
    remItems := st.remItems.map fun p => (p.1, p.2.map sub) }

private theorem applyCompositeLift_sound {wOrig w : Var → F} {st : VirtState F}
    {vid piv : Var} {pivCoeff : F} {A : List (Var × F) × F}
    (hst : VirtStateSound wOrig w st) (hA : A ∈ st.dbl)
    (hFreshA : affFresh vid A = true) (hFreshSt : virtStateFresh vid st = true) :
    ∃ w', VirtStateSound wOrig w' (applyCompositeLift vid piv pivCoeff A st) := by
  let w' : Var → F := fun v => if v = vid then affineDenote w A else w v
  have hA01 : affineDenote w A = 0 ∨ affineDenote w A = 1 := hst.dblOk A hA
  have hvid : w' vid = affineDenote w' A := by
    change (if vid = vid then affineDenote w A else w vid) = affineDenote w' A
    rw [if_pos rfl, affineDenote_update_ne w vid (affineDenote w A) A hFreshA]
  unfold virtStateFresh at hFreshSt
  simp only [Bool.and_eq_true, List.all_eq_true] at hFreshSt
  obtain ⟨⟨⟨hfDbl, hfLin⟩, hfMul⟩, hfRem⟩ := hFreshSt
  refine ⟨w', ?_⟩
  refine {
    bool := boolSound_update_insert hst.bool hA01
    dblOk := ?_
    linOk := ?_
    mulOk := ?_
    remOk := ?_
  }
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rw [substCompositeAff_denote w' vid piv pivCoeff A a hvid,
      affineDenote_update_ne w vid (affineDenote w A) a (hfDbl a ha)]
    exact hst.dblOk a ha
  · intro a' ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    rw [substCompositeAff_denote w' vid piv pivCoeff A a hvid,
      affineDenote_update_ne w vid (affineDenote w A) a (hfLin a ha)]
    exact hst.linOk a ha
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hfp := hfMul p hp
    rw [substCompositeAff_denote w' vid piv pivCoeff A p.1 hvid,
      substCompositeAff_denote w' vid piv pivCoeff A p.2 hvid,
      affineDenote_update_ne w vid (affineDenote w A) p.1 hfp.1,
      affineDenote_update_ne w vid (affineDenote w A) p.2 hfp.2]
    exact hst.mulOk p hp
  · intro e a' ha'
    obtain ⟨⟨e0, oa⟩, hp, heq⟩ := List.mem_map.mp ha'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, hmap⟩ := heq
    cases oa with
    | none => simp at hmap
    | some a =>
      simp only [Option.map_some, Option.some.injEq] at hmap
      subst hmap
      have hfa : affFresh vid a = true := by simpa using hfRem (e0, some a) hp
      rw [substCompositeAff_denote w' vid piv pivCoeff A a hvid,
        affineDenote_update_ne w vid (affineDenote w A) a hfa]
      exact hst.remOk e0 a hp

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

private theorem liftComposites_sound {wOrig : Var → F} :
    ∀ (fuel : Nat) (st : VirtState F) {w : Var → F},
      VirtStateSound wOrig w st →
      ∃ w', VirtStateSound wOrig w' (liftComposites fuel st)
  | 0, _, w, hst => ⟨w, hst⟩
  | fuel + 1, st, w, hst => by
    unfold liftComposites
    cases hsel : selectComposite st.boolSet st.dbl with
    | none => exact ⟨w, hst⟩
    | some triple =>
      rcases triple with ⟨A, piv, pivCoeff⟩
      simp only
      split
      · rename_i hfr
        simp only [Bool.and_eq_true] at hfr
        obtain ⟨w', hst'⟩ := applyCompositeLift_sound hst (selectComposite_mem hsel) hfr.1 hfr.2
        exact liftComposites_sound fuel _ hst'
      · exact ⟨w, hst⟩

private theorem liftComposites_remItems_fst :
    ∀ (fuel : Nat) (st : VirtState F),
      (liftComposites fuel st).remItems.map Prod.fst = st.remItems.map Prod.fst
  | 0, _ => rfl
  | fuel + 1, st => by
    unfold liftComposites
    cases selectComposite st.boolSet st.dbl with
    | none => rfl
    | some triple =>
      rcases triple with ⟨A, piv, pivCoeff⟩
      simp only
      split
      · rw [liftComposites_remItems_fst fuel]
        simp [applyCompositeLift, List.map_map, Function.comp_def]
      · rfl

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

private theorem checkVirtualComposite_sound {pre : PreResult F} {remaining : List (ArithExpr F)}
    {w : Var → F} (hpre : PreResultSound w pre)
    {e : ArithExpr F} (he : e ∈ remaining) (hnot : e ∉ checkVirtualComposite pre remaining) :
    e.denote w = 0 ∨ e.denote w = 1 := by
  unfold checkVirtualComposite at hnot
  cases hsel : selectComposite pre.boolSet pre.directList with
  | none =>
    simp only [hsel] at hnot
    exact absurd he hnot
  | some _ =>
    simp only [hsel] at hnot
    let st0 : VirtState F :=
      { boolSet := pre.boolSet
        dbl := pre.directList
        linAffs := pre.linAffs
        mulAffs := pre.mulAffs
        remItems := remaining.map fun x => (x, affineOf x) }
    have hst0 : VirtStateSound w w st0 := {
      bool := hpre.bool
      dblOk := hpre.directList
      linOk := hpre.linOk
      mulOk := hpre.mulOk
      remOk := fun x a hx => by
        obtain ⟨y, _, hy⟩ := List.mem_map.mp hx
        simp only [Prod.mk.injEq] at hy
        obtain ⟨rfl, haff⟩ := hy
        exact affineOf_denote w haff
    }
    obtain ⟨w', hstFin⟩ := liftComposites_sound 16 st0 hst0
    set stFin := liftComposites 16 st0
    have hmemFst : e ∈ stFin.remItems.map Prod.fst := by
      rw [liftComposites_remItems_fst 16 st0]
      simpa [st0] using he
    obtain ⟨⟨e0, oa⟩, hp, rfl⟩ := List.mem_map.mp hmemFst
    let dbV := buildDirectBoolMap stFin.dbl
    let preV : PreResult F :=
      { boolSet := stFin.boolSet
        directBool := dbV
        directList := stFin.dbl
        cascades := []
        linAffs := stFin.linAffs
        mulAffs := stFin.mulAffs }
    have hpreV : PreResultSound w' preV := {
      bool := hstFin.bool
      direct := buildDirectBoolMap_sound hstFin.dblOk
      directList := hstFin.dblOk
      casc := fun _ hc => by cases hc
      linOk := hstFin.linOk
      mulOk := hstFin.mulOk
    }
    let edgesV := allOrientedEdges preV.mulAffs
    let edgeMapV := buildPrefixEdgeMap edgesV
    have hedgesV := allOrientedEdges_sound hpreV.mulOk
    have hedgeMapV := buildPrefixEdgeMap_sound hedgesV
    have hpreV2 := refineBoolWithPrefixChains_sound hedgeMapV hedgesV 3 preV hpreV
    let preV2 := refineBoolWithPrefixChains edgeMapV edgesV 3 preV
    have hbV : BoolSound w' preV2.boolSet := hpreV2.bool
    have hf1a := collectFactsFromPre_sound hbV hpreV2.direct hpreV2.directList hpreV2.linOk hpreV2.mulOk
    have hf1b := collectDirectSubstFacts_sound hbV 2 _ hf1a
    have hf2 := collectPrefixChainFacts_sound hbV hf1b hedgeMapV hedgesV
    have hf3 := collectMixedFacts_sound hbV hf2 hpreV2.mulOk
    have hfV := closeForcedZeros_sound hbV 32 _
      (closeMultiImplToParents_sound hbV 32 _ (collectDirectSubstFacts_sound hbV 12 _ hf3))
    let factsV := closeForcedZeros preV2.boolSet 32
      (closeMultiImplToParents preV2.boolSet 32
        (collectDirectSubstFacts preV2.boolSet 12
          (collectMixedFacts preV2.boolSet
            (collectPrefixChainFacts preV2.boolSet
              (collectDirectSubstFacts preV2.boolSet 2
                (collectFactsFromPre preV2.boolSet preV2.directBool preV2.directList preV2.linAffs preV2.mulAffs))
              edgeMapV edgesV)
            preV2.mulAffs)))
    cases oa with
    | none =>
      exfalso
      apply hnot
      exact List.mem_filterMap.mpr ⟨(e0, none), hp, rfl⟩
    | some aff' =>
      cases hchk : boolAffineCheckRaw preV2.boolSet factsV aff' with
      | false =>
        exfalso
        apply hnot
        have hfm : (match (e0, some aff').2 with
            | some a => if boolAffineCheckRaw preV2.boolSet factsV a then none else some (e0, some aff').1
            | none => some (e0, some aff').1) = some e0 := by
          dsimp only
          rw [hchk]
          rfl
        exact List.mem_filterMap.mpr ⟨(e0, some aff'), hp, hfm⟩
      | true =>
        rw [hstFin.remOk e0 aff' hp]
        exact boolAffineCheckRaw_sound hbV hfV hchk

/-- Fast, complete, terminating boolean-enable certificate for an unactivated
chip `c`. Checks every unique send and memory enable of `c` against `c.constraints`
(discharging `Boolean c w` for `Activation.compile c` via `boolean_of_checkChipEnables`).
Builds `buildBoolZeroIndex` lazily only when an enable is not resolved by Phase-1
structural, `directBool`, `SignedCert`, or virtual-composite checks. -/
def checkChipEnables (c : Chip F) : Bool :=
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
def diagnoseChipEnables (encode : F → Nat) (c : Chip F) : String := Id.run do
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

theorem checkChipEnables_unactivated_sound {c : Chip F}
    (ok : checkChipEnables c = true) {w : Var → F}
    (sat : Scalar.Circuit.Satisfies c.constraints w) :
    (∀ s ∈ c.sends, s.enable.denote w = 0 ∨ s.enable.denote w = 1) ∧
      ∀ m ∈ c.memory, m.enable.denote w = 0 ∨ m.enable.denote w = 1 := by
  simp only [checkChipEnables] at ok
  set enables := fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))
  have hmemS : ∀ s ∈ c.sends, s.enable ∈ enables := fun s hs =>
    mem_fastDedupExpr (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
  have hmemM : ∀ m ∈ c.memory, m.enable ∈ enables := fun m hm =>
    mem_fastDedupExpr (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  split at ok
  · rename_i hempty
    have hnil : enables = [] := List.isEmpty_iff.mp hempty
    refine ⟨fun s hs => by have := hmemS s hs; simp [hnil] at this,
      fun m hm => by have := hmemM m hm; simp [hnil] at this⟩
  · have hpre0 := collectBoolAndPre_sound sat
    set pre0 := collectBoolAndPre c.constraints
    have hb0 : BoolSound w pre0.boolSet := hpre0.bool
    have hf0 := collectFactsFromPre_sound hb0 hpre0.direct hpre0.directList hpre0.linOk hpre0.mulOk
    set facts0 := collectFactsFromPre pre0.boolSet pre0.directBool pre0.directList pre0.linAffs pre0.mulAffs
    set rem0 := enables.filter fun e => !checkExprNoDfs pre0.boolSet facts0 e
    have lift0 : (∀ e ∈ rem0, e.denote w = 0 ∨ e.denote w = 1) →
        (∀ s ∈ c.sends, s.enable.denote w = 0 ∨ s.enable.denote w = 1) ∧
          ∀ m ∈ c.memory, m.enable.denote w = 0 ∨ m.enable.denote w = 1 := by
      intro hrem0
      have hcert : ∀ e ∈ enables, e.denote w = 0 ∨ e.denote w = 1 := by
        intro e he
        cases hno : checkExprNoDfs pre0.boolSet facts0 e with
        | true => exact checkExprNoDfs_sound hb0 hf0 hno
        | false => exact hrem0 e (List.mem_filter.mpr ⟨he, by simp [hno]⟩)
      exact ⟨fun s hs => hcert s.enable (hmemS s hs), fun m hm => hcert m.enable (hmemM m hm)⟩
    split at ok
    · rename_i hrem0Empty
      have hnil : rem0 = [] := List.isEmpty_iff.mp hrem0Empty
      exact lift0 (fun e he => by simp [hnil] at he)
    · have hf0b := collectDirectSubstFacts_sound hb0 2 _
        (collectMixedFacts_sound hb0 hf0 hpre0.mulOk)
      set facts0b := collectDirectSubstFacts pre0.boolSet 2
        (collectMixedFacts pre0.boolSet facts0 pre0.mulAffs)
      set rem0b := rem0.filter fun e => !checkExprNoDfs pre0.boolSet facts0b e
      have lift0b : (∀ e ∈ rem0b, e.denote w = 0 ∨ e.denote w = 1) →
          ∀ e ∈ rem0, e.denote w = 0 ∨ e.denote w = 1 := by
        intro hrem0b e he
        cases hno : checkExprNoDfs pre0.boolSet facts0b e with
        | true => exact checkExprNoDfs_sound hb0 hf0b hno
        | false => exact hrem0b e (List.mem_filter.mpr ⟨he, by simp [hno]⟩)
      split at ok
      · rename_i hrem0bEmpty
        have hnil : rem0b = [] := List.isEmpty_iff.mp hrem0bEmpty
        exact lift0 (lift0b (fun e he => by simp [hnil] at he))
      · set edges := allOrientedEdges pre0.mulAffs
        set edgeMap := buildPrefixEdgeMap edges
        have hedges := allOrientedEdges_sound hpre0.mulOk
        have hedgeMap := buildPrefixEdgeMap_sound hedges
        have hpre := refineBoolWithPrefixChains_sound hedgeMap hedges 3 pre0 hpre0
        set pre := refineBoolWithPrefixChains edgeMap edges 3 pre0
        have hb : BoolSound w pre.boolSet := hpre.bool
        have hf1a := collectFactsFromPre_sound hb hpre.direct hpre.directList hpre.linOk hpre.mulOk
        have hf1b := collectDirectSubstFacts_sound hb 2 _ hf1a
        have hf2 := collectPrefixChainFacts_sound hb hf1b hedgeMap hedges
        have hf3 := collectMixedFacts_sound hb hf2 hpre.mulOk
        have hf := closeForcedZeros_sound hb 32 _
          (closeMultiImplToParents_sound hb 32 _ (collectDirectSubstFacts_sound hb 12 _ hf3))
        set facts := closeForcedZeros pre.boolSet 32
          (closeMultiImplToParents pre.boolSet 32
            (collectDirectSubstFacts pre.boolSet 12
              (collectMixedFacts pre.boolSet
                (collectPrefixChainFacts pre.boolSet
                  (collectDirectSubstFacts pre.boolSet 2
                    (collectFactsFromPre pre.boolSet pre.directBool pre.directList pre.linAffs pre.mulAffs))
                  edgeMap edges)
                pre.mulAffs)))
        set remaining := rem0b.filter fun e => !checkExprNoDfs pre.boolSet facts e
        apply lift0
        apply lift0b
        intro e he
        cases hno : checkExprNoDfs pre.boolSet facts e with
        | true => exact checkExprNoDfs_sound hb hf hno
        | false =>
          have herem : e ∈ remaining := List.mem_filter.mpr ⟨he, by simp [hno]⟩
          set focusVars := remaining.flatMap fastVarsDedup
          have hfExcl := closeMultiImplExcl_sound hb focusVars 16 _
            (collectDirectSubstFacts_sound hb 8 _
              (closeMultiImplExcl_sound hb focusVars 16 _ hf))
          set factsExcl := closeMultiImplExcl pre.boolSet focusVars 16
            (collectDirectSubstFacts pre.boolSet 8
              (closeMultiImplExcl pre.boolSet focusVars 16 facts))
          set remExcl := remaining.filter fun x => !checkExprNoDfs pre.boolSet factsExcl x
          cases hno2 : checkExprNoDfs pre.boolSet factsExcl e with
          | true => exact checkExprNoDfs_sound hb hfExcl hno2
          | false =>
            have heremExcl : e ∈ remExcl := List.mem_filter.mpr ⟨herem, by simp [hno2]⟩
            set remVirt := checkVirtualComposite pre remExcl
            by_cases hrv : e ∈ remVirt
            · split at ok
              · rename_i hremEmpty
                have hnil : remaining = [] := List.isEmpty_iff.mp hremEmpty
                simp [hnil] at herem
              · split at ok
                · rename_i hreEmpty
                  have hnil : remExcl = [] := List.isEmpty_iff.mp hreEmpty
                  simp [hnil] at heremExcl
                · split at ok
                  · rename_i hrvEmpty
                    have hnil : remVirt = [] := List.isEmpty_iff.mp hrvEmpty
                    simp [hnil] at hrv
                  · exact checkExprFast_sound sat hb hfExcl ((List.all_eq_true.mp ok) e hrv)
            · exact checkVirtualComposite_sound hpre heremExcl hrv

/-- `checkChipEnables` discharges `Boolean` on every row satisfying the activated
chip's constraints, with no `SmallCast` side condition. -/
theorem boolean_of_checkChipEnables {c : Chip F}
    (ok : checkChipEnables c = true) {w : Var → F}
    (sat : Scalar.Circuit.Satisfies (Activation.compile c).constraints w) : Boolean c w := by
  have hsel : w c.numVars = 0 ∨ w c.numVars = 1 := by
    have h := sat (Activation.boolean c.numVars) (by simp [Activation.compile])
    simpa [Activation.boolean, Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] using h
  rcases hsel with h0 | h1
  · constructor
    · intro s hs
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
      have hguard : (Activation.send c.numVars s0).enable ∈ Activation.guards c :=
        List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨s0, hs0, rfl⟩))
      have hsil := sat (Activation.silent c.numVars (Activation.send c.numVars s0).enable)
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hguard, rfl⟩)))
      simp only [Activation.silent, Polynomial.denote_simplify, Scalar.Circuit.ArithExpr.denote,
        h0, sub_zero, one_mul] at hsil
      exact Or.inl hsil
    · intro m hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      have hguard : (Activation.memory c.numVars m0).enable ∈ Activation.guards c :=
        List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨m0, hm0, rfl⟩))
      have hsil := sat (Activation.silent c.numVars (Activation.memory c.numVars m0).enable)
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hguard, rfl⟩)))
      simp only [Activation.silent, Polynomial.denote_simplify, Scalar.Circuit.ArithExpr.denote,
        h0, sub_zero, one_mul] at hsil
      exact Or.inl hsil
  · have hsat0 : Scalar.Circuit.Satisfies c.constraints w := by
      intro p hp
      have hp' := sat (Activation.polynomial c.numVars p)
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      simpa [Activation.polynomial_active c.numVars p w h1] using hp'
    obtain ⟨hS, hM⟩ := checkChipEnables_unactivated_sound ok hsat0
    constructor
    · intro s hs
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
      simpa [Activation.send, Activation.polynomial_active c.numVars s0.enable w h1] using hS s0 hs0
    · intro m hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      simpa [Activation.memory, Activation.polynomial_active c.numVars m0.enable w h1] using hM m0 hm0

omit [Field F] in
private theorem mem_of_mem_fastDedupExprAux :
    ∀ (xs : List (ArithExpr F)) (seen : Std.HashMap UInt64 (List (ArithExpr F)))
      (acc : List (ArithExpr F)) (z : ArithExpr F),
      z ∈ fastDedupExprAux seen acc xs → z ∈ acc ∨ z ∈ xs
  | [], _, _, _, hz => Or.inl hz
  | x :: rest, seen, acc, z, hz => by
      unfold fastDedupExprAux at hz
      dsimp only at hz
      split_ifs at hz
      · rcases mem_of_mem_fastDedupExprAux rest seen acc z hz with hza | hzr
        · exact Or.inl hza
        · exact Or.inr (List.mem_cons_of_mem _ hzr)
      · rcases mem_of_mem_fastDedupExprAux rest _ (x :: acc) z hz with hza | hzr
        · rcases List.mem_cons.mp hza with rfl | hza'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hza'
        · exact Or.inr (List.mem_cons_of_mem _ hzr)

/-- Any chip whose send and memory enables are all constant `0` or `1` passes
`checkChipEnables` without requiring kernel reduction of `Std.HashMap`. -/
theorem checkChipEnables_of_const_enables {c : Chip F}
    (hs : ∀ s ∈ c.sends, s.enable = .const 0 ∨ s.enable = .const 1)
    (hm : ∀ m ∈ c.memory, m.enable = .const 0 ∨ m.enable = .const 1) :
    checkChipEnables c = true := by
  unfold checkChipEnables
  dsimp only
  by_cases h1 : (fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))).isEmpty = true
  · rw [if_pos h1]
  · rw [if_neg h1]
    have hrem : (fastDedupExpr (c.sends.map (·.enable) ++ c.memory.map (·.enable))).filter
        (fun e => !checkExprNoDfs (collectBoolAndPre c.constraints).boolSet
          (collectFactsFromPre (collectBoolAndPre c.constraints).boolSet
            (collectBoolAndPre c.constraints).directBool
            (collectBoolAndPre c.constraints).directList
            (collectBoolAndPre c.constraints).linAffs
            (collectBoolAndPre c.constraints).mulAffs) e) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have heIn : e ∈ c.sends.map (·.enable) ++ c.memory.map (·.enable) :=
        (mem_of_mem_fastDedupExprAux _ {} [] e he).resolve_left (fun h => by cases h)
      have hconst : e = .const 0 ∨ e = .const 1 := by
        rcases List.mem_append.mp heIn with heS | heM
        · obtain ⟨s, hsIn, rfl⟩ := List.mem_map.mp heS; exact hs s hsIn
        · obtain ⟨m, hmIn, rfl⟩ := List.mem_map.mp heM; exact hm m hmIn
      rcases hconst with rfl | rfl <;> simp [checkExprNoDfs]
    rw [hrem]
    rfl

section SelfTests

private local instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def testChip (F : Type) [Field F] [DecidableEq F] (n : Nat)
    (cs : List (ArithExpr F)) (enables : List (ArithExpr F)) : Chip F :=
  { name := "test"
    numVars := n
    inputs := []
    output := .tuple []
    constraints := cs
    sends := enables.map fun e => ⟨"callee", [], .tuple [], e⟩
    memory := [] }

private def mkBool (F : Type) [Field F] (v : Var) : ArithExpr F :=
  .mul (.var v) (.sub (.var v) (.const 1))

private def mkSum (F : Type) [Field F] (vs : List Var) : ArithExpr F :=
  vs.foldl (fun acc v => .add acc (.var v)) (.const 0)

-- Positive controls: boolean selector, complement, product, mutually exclusive pair.
#guard checkChipEnables (testChip (ZMod 97) 3 [mkBool (ZMod 97) 0] [.var 0]) == true
#guard checkChipEnables (testChip (ZMod 97) 3 [mkBool (ZMod 97) 0] [.sub (.const 1) (.var 0)]) == true
#guard checkChipEnables (testChip (ZMod 97) 3
  [mkBool (ZMod 97) 0, mkBool (ZMod 97) 1] [.mul (.var 0) (.var 1)]) == true
#guard checkChipEnables (testChip (ZMod 97) 3
  [mkBool (ZMod 97) 0, mkBool (ZMod 97) 1, .mul (.var 0) (.var 1)]
  [.add (.var 0) (.var 1)]) == true

-- 20-variable pairwise mutually exclusive sum (exceeds legacy 12-variable cap).
#guard checkChipEnables (testChip (ZMod 97) 21
  ((List.range 20).map (mkBool (ZMod 97)) ++
    (List.range 20).flatMap fun i =>
      (List.range i).map fun j => .mul (.var i) (.var j))
  [mkSum (ZMod 97) (List.range 20)]) == true

-- 15-variable forced-zero sum S·(S + 1) = 0 (accepted with constraint, rejected without).
#guard checkChipEnables (testChip (ZMod 97) 16
  ((List.range 15).map (mkBool (ZMod 97)) ++
    [.mul (mkSum (ZMod 97) (List.range 15))
      (.add (mkSum (ZMod 97) (List.range 15)) (.const 1))])
  [.add (.var 0) (.var 1)]) == true
#guard checkChipEnables (testChip (ZMod 97) 16
  ((List.range 15).map (mkBool (ZMod 97)))
  [.add (.var 0) (.var 1)]) == false

-- Small-characteristic soundness: in ZMod 5 with 4 vars, S·(S + 1) = 0 allows S = 4 = -1,
-- so v0 + v1 can evaluate to 2 and MUST be rejected.
#guard checkChipEnables (testChip (ZMod 5) 5
  ((List.range 4).map (mkBool (ZMod 5)) ++
    [.mul (mkSum (ZMod 5) (List.range 4))
      (.add (mkSum (ZMod 5) (List.range 4)) (.const 1))])
  [.add (.var 0) (.var 1)]) == false

-- Nested match-arm bridge resolved directly by SignedCert without DFS:
-- a + a' = p, b + b' = q, p * q = 0 => a + b is boolean.
#guard checkChipEnables (testChip (ZMod 97) 6
  ((List.range 6).map (mkBool (ZMod 97)) ++
    [.sub (.add (.var 0) (.var 1)) (.var 4),
     .sub (.add (.var 2) (.var 3)) (.var 5),
     .mul (.var 4) (.var 5)])
  [.add (.var 0) (.var 2)]) == true

-- Propagated substituted choice arms & alternating signs:
-- (p - d0 - d1)·(p - d0 - d1 - 1) = 0, (d0 - e0)·(d0 - e0 - 1) = 0, p * q = 0, (q - f0)·(q - f0 - 1) = 0
-- => (p - d0 - d1), (p - d0 + e0), and (p - d0) + (q - f0) are all boolean.
#guard checkChipEnables (testChip (ZMod 97) 6
  ((List.range 6).map (mkBool (ZMod 97)) ++
    [.mul (.sub (.sub (.var 0) (.var 1)) (.var 2))
          (.sub (.sub (.sub (.var 0) (.var 1)) (.var 2)) (.const 1)),
     .mul (.sub (.var 1) (.var 3)) (.sub (.sub (.var 1) (.var 3)) (.const 1)),
     .mul (.var 0) (.var 4),
     .mul (.sub (.var 4) (.var 5)) (.sub (.sub (.var 4) (.var 5)) (.const 1))])
  [.sub (.sub (.var 0) (.var 1)) (.var 2),
   .add (.sub (.var 0) (.var 1)) (.var 3),
   .add (.sub (.var 0) (.var 1)) (.sub (.var 4) (.var 5))]) == true

-- Small-characteristic soundness on semi-uniform product: in ZMod 5 with 4 children,
-- (p - S)·(p - S - 1) = 0 allows p = 0 and S = 4 = -1, so p - v0 can evaluate to -1 and MUST fail.
#guard checkChipEnables (testChip (ZMod 5) 5
  ((List.range 5).map (mkBool (ZMod 5)) ++
    [.mul (.sub (.var 4) (mkSum (ZMod 5) (List.range 4)))
          (.sub (.sub (.var 4) (mkSum (ZMod 5) (List.range 4))) (.const 1))])
  [.sub (.var 4) (.var 0)]) == false

-- Complementary-guard non-univariate boolean variable (`(1 - S)*v = 0` & `S*(v - 1) = 0`).
#guard checkChipEnables (testChip (ZMod 97) 3
  [.mul (.sub (.const 1) (.add (.var 0) (.var 1))) (.var 2),
   .mul (.add (.var 0) (.var 1)) (.sub (.var 2) (.const 1))]
  [.var 2, .sub (.const 1) (.var 2)]) == true

-- Telescoping cascade (`v3 ∈ bool`, `v2*(1 - v2 - v3) = 0`, `v1*(1 - v1 - v2 - v3) = 0`)
-- + Form A mixed-sign exclusion `(v4 + v5)*(1 - (v1 + v2 + v3) + v6 + v7) = 0`.
#guard checkChipEnables (testChip (ZMod 97) 8
  ([mkBool (ZMod 97) 3, mkBool (ZMod 97) 4, mkBool (ZMod 97) 5, mkBool (ZMod 97) 6, mkBool (ZMod 97) 7,
    .mul (.var 2) (.sub (.sub (.const 1) (.var 2)) (.var 3)),
    .mul (.var 1) (.sub (.sub (.sub (.const 1) (.var 1)) (.var 2)) (.var 3)),
    .mul (.add (.var 4) (.var 5))
      (.add (.add (.sub (.const 1) (.add (.add (.var 1) (.var 2)) (.var 3))) (.var 6)) (.var 7))])
  [.add (.add (.var 1) (.var 2)) (.var 3),
   .add (.var 4) (.var 6)]) == true

-- Form B mixed-sign exclusion: `(v1 + v2) * (v0 - (v1 + v2 + v3 + v4)) = 0` with `v0 ∈ bool`
-- => `v1 + v3` and `v0 - v1 - v2` are boolean.
#guard checkChipEnables (testChip (ZMod 97) 5
  ((List.range 5).map (mkBool (ZMod 97)) ++
    [.mul (.add (.var 1) (.var 2))
      (.sub (.var 0) (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)))])
  [.add (.var 1) (.var 3),
   .sub (.sub (.var 0) (.var 1)) (.var 2)]) == true

-- Prefix-zero chain with non-boolean intermediate arm `v1` and mixed arm `(v2 + v3) - (v4 + v5)`
-- ending at `P_end = 1` (discharged in O(N) without DFS).
#guard checkChipEnables (testChip (ZMod 97) 8
  (let p0 : ArithExpr (ZMod 97) := .sub (.const 1) (mkSum (ZMod 97) [0, 1, 2, 3, 6, 7])
   let b1 : ArithExpr (ZMod 97) := .var 0
   let b2 : ArithExpr (ZMod 97) := .var 1
   let b3 : ArithExpr (ZMod 97) := .add (.var 4) (.var 5)
   let b4 : ArithExpr (ZMod 97) := .sub (.add (.var 2) (.var 3)) (.add (.var 4) (.var 5))
   let b5 : ArithExpr (ZMod 97) := .add (.var 6) (.var 7)
   let p1 : ArithExpr (ZMod 97) := .add p0 b1
   let p2 : ArithExpr (ZMod 97) := .add p1 b2
   let p3 : ArithExpr (ZMod 97) := .add p2 b3
   let p4 : ArithExpr (ZMod 97) := .add p3 b4
   [mkBool (ZMod 97) 0, mkBool (ZMod 97) 2, mkBool (ZMod 97) 3,
    mkBool (ZMod 97) 4, mkBool (ZMod 97) 5, mkBool (ZMod 97) 6, mkBool (ZMod 97) 7,
    .mul b1 p0, .mul b2 p1, .mul b3 p2, .mul b4 p3, .mul b5 p4])
  [.var 1, mkSum (ZMod 97) [0, 1, 4, 5, 6, 7]]) == true

-- Clique substitution + multi-parent `sumDiff` + disjoint `groupClique`:
-- `{v0, v1, v2, v3}` clique + `(v0 + v1 - (v4 + v5 + v6)) ∈ directBool`
-- + `v7 * (v2 + v3 - v7) = 0` + `v8 * (v4 - v8) = 0`
-- => `v4 + v2 + v3`, `v4 + v2 + v3 - v7`, and `v4 + v2 + v3 - v7 - v8` are all boolean.
#guard checkChipEnables (testChip (ZMod 97) 9
  ((List.range 9).map (mkBool (ZMod 97)) ++
    [let c : ArithExpr (ZMod 97) := mkSum (ZMod 97) [0, 1, 2, 3]
     .mul c (.sub c (.const 1)),
     let d : ArithExpr (ZMod 97) := .sub (.add (.var 0) (.var 1)) (mkSum (ZMod 97) [4, 5, 6])
     .mul d (.sub d (.const 1)),
     .mul (.var 7) (.sub (.add (.var 2) (.var 3)) (.var 7)),
     .mul (.var 8) (.sub (.var 4) (.var 8))])
  [mkSum (ZMod 97) [4, 2, 3],
   .sub (mkSum (ZMod 97) [4, 2, 3]) (.var 7),
   .sub (.sub (mkSum (ZMod 97) [4, 2, 3]) (.var 7)) (.var 8)]) == true

-- 2-hop transitive `multiImpl` + lifted `groupClique`:
-- `{v0, v1}` clique; `{v2, v3, v6}` children of `v0 + v1`; `{v4, v5}` children of `v2 + v3`
-- => `v0 + v1 - v4 - v5 - v6` is boolean (with NO direct `v4/v5 ⊥ v6` constraint!).
#guard checkChipEnables (testChip (ZMod 97) 7
  ((List.range 7).map (mkBool (ZMod 97)) ++
    [.mul (.var 0) (.var 1),
     let d1 : ArithExpr (ZMod 97) := .sub (.add (.var 0) (.var 1)) (mkSum (ZMod 97) [2, 3, 6])
     .mul d1 (.sub d1 (.const 1)),
     let d2 : ArithExpr (ZMod 97) := .sub (.add (.var 2) (.var 3)) (mkSum (ZMod 97) [4, 5])
     .mul d2 (.sub d2 (.const 1))])
  [.sub (.add (.var 0) (.var 1)) (mkSum (ZMod 97) [4, 5, 6])]) == true

-- 8-hop diamond `multiImpl` chain (`v16 → [v14,v15] → ... → [v1,v2] → v0`, plus `v17 → v16`):
-- => `1 - v0 + v16`, `v0 - v16`, and `v0 - v16 + v17` are all certified boolean.
#guard checkChipEnables (testChip (ZMod 97) 18
  ((List.range 18).map (mkBool (ZMod 97)) ++
    [let d0 : ArithExpr (ZMod 97) := .sub (.var 0) (mkSum (ZMod 97) [1, 2])
     .mul d0 (.sub d0 (.const 1)),
     let d1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [1, 2]) (mkSum (ZMod 97) [3, 4])
     .mul d1 (.sub d1 (.const 1)),
     let d2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [3, 4]) (mkSum (ZMod 97) [5, 6])
     .mul d2 (.sub d2 (.const 1)),
     let d3 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [5, 6]) (mkSum (ZMod 97) [7, 8])
     .mul d3 (.sub d3 (.const 1)),
     let d4 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [7, 8]) (mkSum (ZMod 97) [9, 10])
     .mul d4 (.sub d4 (.const 1)),
     let d5 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [9, 10]) (mkSum (ZMod 97) [11, 12])
     .mul d5 (.sub d5 (.const 1)),
     let d6 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [11, 12]) (mkSum (ZMod 97) [13, 14])
     .mul d6 (.sub d6 (.const 1)),
     let d7 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [13, 14]) (mkSum (ZMod 97) [15, 16])
     .mul d7 (.sub d7 (.const 1)),
     .mul (.var 17) (.sub (.var 16) (.var 17))])
  [.add (.sub (.const 1) (.var 0)) (.var 16),
   .sub (.var 0) (.var 16),
   .add (.sub (.var 0) (.var 16)) (.var 17)]) == true

-- Multi-hop disjoint 2-var fan-in exclusion (`impls=0`, no single LCA var):
-- outer clique `{v0, v1, v2, v3, v4, v5}`; 3 pairs `[v0,v1] → [v6,v7] → [v12,v13]`,
-- `[v2,v3] → [v8,v9] → [v14,v15]`, `[v4,v5] → [v10,v11] → [v16,v17]`
-- => `v12 + v13 + v14 + v15 + v16 + v17` is certified boolean.
#guard checkChipEnables (testChip (ZMod 97) 18
  ((List.range 18).map (mkBool (ZMod 97)) ++
    [let top : ArithExpr (ZMod 97) := mkSum (ZMod 97) [0, 1, 2, 3, 4, 5]
     .mul top (.sub top (.const 1)),
     let a1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [0, 1]) (mkSum (ZMod 97) [6, 7])
     .mul a1 (.sub a1 (.const 1)),
     let a2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [6, 7]) (mkSum (ZMod 97) [12, 13])
     .mul a2 (.sub a2 (.const 1)),
     let b1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [2, 3]) (mkSum (ZMod 97) [8, 9])
     .mul b1 (.sub b1 (.const 1)),
     let b2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [8, 9]) (mkSum (ZMod 97) [14, 15])
     .mul b2 (.sub b2 (.const 1)),
     let c1 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [4, 5]) (mkSum (ZMod 97) [10, 11])
     .mul c1 (.sub c1 (.const 1)),
     let c2 : ArithExpr (ZMod 97) := .sub (mkSum (ZMod 97) [10, 11]) (mkSum (ZMod 97) [16, 17])
     .mul c2 (.sub c2 (.const 1))])
  [mkSum (ZMod 97) [12, 13, 14, 15, 16, 17]]) == true

-- Dead-branch `S * (-S) = 0` forced-zero propagation down `multiImpl`:
-- `(v0+v1+v2)*(-v0-v1-v2)=0` forces `v0=v1=v2=0`; `v3,v4` children of `[v1,v2]` become forced zero;
-- `{v5,v6,v7,v8}` clique => `v3+v4+v5+v6+v7+v8` is certified boolean.
#guard checkChipEnables (testChip (ZMod 97) 9
  ((List.range 9).map (mkBool (ZMod 97)) ++
    [let s : ArithExpr (ZMod 97) := mkSum (ZMod 97) [0, 1, 2]
     .mul s (.sub (.const 0) s),
     let d : ArithExpr (ZMod 97) := .sub (.add (.var 1) (.var 2)) (.add (.var 3) (.var 4))
     .mul d (.sub d (.const 1)),
     let c : ArithExpr (ZMod 97) := mkSum (ZMod 97) [5, 6, 7, 8]
     .mul c (.sub c (.const 1))])
  [mkSum (ZMod 97) [3, 4, 5, 6, 7, 8]]) == true

-- Negative controls: unconstrained, doubled, negated, non-exclusive sum.
#guard checkChipEnables (testChip (ZMod 97) 2 [] [.var 0]) == false
#guard checkChipEnables (testChip (ZMod 97) 2 [mkBool (ZMod 97) 0] [.add (.var 0) (.var 0)]) == false
#guard checkChipEnables (testChip (ZMod 97) 2 [mkBool (ZMod 97) 0] [.sub (.const 0) (.var 0)]) == false
#guard checkChipEnables (testChip (ZMod 97) 3
  [mkBool (ZMod 97) 0, mkBool (ZMod 97) 1] [.add (.var 0) (.var 1)]) == false

end SelfTests

end FastEnables

end Aiur.Tiling.Bridge
