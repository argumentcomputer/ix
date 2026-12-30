module

public import IxCK.Kernel.Cached.ExprNodes
public import IxCK.Kernel.Core

@[expose] public section

/-!
# The cached syntactic operations on `Expr`

The **executed** counterparts of the arena operations in
`IxCK/Kernel/IExpr.lean` — same clauses, same memo discipline, same
cutoffs; the mechanism differs only in where the derived data lives (a
field of the node instead of a parallel array indexed by the node's
arena position) and in how a rebuilt node is obtained (allocation
instead of a cons-table probe).

Two structural consequences of dropping the arena, both load-bearing
for the pilot's numbers:

* the scope and definedness walks' memos are keyed on `Expr` itself
  (`O(1)` hashing off the cached field, pointer-first equality), so
  shared sub-DAGs are still visited once — a `Std.HashMap Expr α`
  replaces the arena's `Std.HashMap EIdx α` one for one.  The
  SUBSTITUTION walks key theirs by address instead; see "The
  substitution walks" below;
* a cutoff (`bvarB ≤ d`, `fvarB ≤ d`, `!hasLP`) returns the node
  **itself**, so the result shares memory with the input and later
  pointer comparisons on it are `O(1)` — the analogue of the arena
  returning the same index.
-/

namespace Ix.Kernel.Expr

/-! ## Spines -/

/-- Prepend the spine arguments of `e` to `acc` (outermost last). -/
def getAppArgsAccC : Expr md → List (Expr md) → List (Expr md)
  | .app f a .., acc => getAppArgsAccC f (a :: acc)
  | _, acc => acc

/-- The arguments of an application spine, outermost last. -/
@[inline] def getAppArgsC (e : Expr md) : List (Expr md) := getAppArgsAccC e []

/-- The number of arguments in an application spine, without allocating. -/
def appSpineLen : @& Expr md → Nat → Nat
  | .app f _ .., n => appSpineLen f (n + 1)
  | _, n => n

private theorem appSpineLen_add (e : Expr md) : ∀ n : Nat,
    appSpineLen e n = appSpineLen e 0 + n := by
  induction e with
  | app f a ihf _ =>
    intro n
    rw [appSpineLen, ihf (n + 1), appSpineLen, ihf 1]
    omega
  | _ => intro n; simp [appSpineLen]

/-- Mode-specialized persistent dummy expressions (`m_rc = 0`, zero atomic RC
operations in `Array.replicate`). -/
def dummyExprAnon : Expr .anon := .bvar 0
def dummyExprMeta : Expr .meta := .bvar 0
def dummyExprSource : Expr .source := .bvar 0

@[inline] def dummyExpr : {md : Mode} → Expr md
  | .anon => dummyExprAnon
  | .meta => dummyExprMeta
  | .source => dummyExprSource

/-- Fill an array of length `appSpineLen e 0` with the spine arguments of `e`,
walking from the outermost argument backward (no intermediate list). -/
def getAppArgsArrGo : Expr md → Nat → Array (Expr md) → Array (Expr md)
  | .app f a .., i + 1, acc => getAppArgsArrGo f i (acc.set! i a)
  | _, _, acc => acc

/-- Proof-indexed spine-argument filler: zero bounds checks, zero `Inhabited`
overhead, borrowed spine traversal. -/
def getAppArgsArrFastGo : (e : @& Expr md) → (i : Nat) → (acc : Array (Expr md)) →
    i ≤ acc.size → Array (Expr md)
  | .app f a .., i + 1, acc, h =>
    getAppArgsArrFastGo f i (acc.set i a (by omega)) (by rw [Array.size_set]; omega)
  | _, _, acc, _ => acc

private theorem getAppArgsArrFastGo_eq_go : ∀ (e : Expr md) (i : Nat)
    (acc1 acc2 : Array (Expr md)) (h1 : i ≤ acc1.size),
    i = appSpineLen e 0 → acc1.size = acc2.size → acc1.toList.drop i = acc2.toList.drop i →
    getAppArgsArrFastGo e i acc1 h1 = getAppArgsArrGo e i acc2
  | .app f a, i + 1, acc1, acc2, h1, hi, hsz, hdrop => by
    have hfl : i = appSpineLen f 0 := by
      rw [appSpineLen, appSpineLen_add] at hi; omega
    have hsz' : (acc1.set i a (by omega)).size = (acc2.set! i a).size := by
      simp [hsz]
    have hdrop' : (acc1.set i a (by omega)).toList.drop i = (acc2.set! i a).toList.drop i := by
      have hi2 : i < acc2.size := by omega
      rw [Array.set!_eq_setIfInBounds, Array.toList_set, Array.toList_setIfInBounds]
      have hlen1 : i < (acc1.toList.set i a).length := by simp; omega
      have hlen2 : i < (acc2.toList.set i a).length := by simp [hi2]
      rw [List.drop_eq_getElem_cons hlen1, List.drop_eq_getElem_cons hlen2]
      simp only [List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self i), hdrop]
    exact getAppArgsArrFastGo_eq_go f i _ _ _ hfl hsz' hdrop'
  | .app f a, 0, _, _, _, hi, _, _ => by
    rw [appSpineLen, appSpineLen_add] at hi; omega
  | .bvar _, i, acc1, acc2, _, hi, _, hdrop
  | .fvar .., i, acc1, acc2, _, hi, _, hdrop
  | .sort _, i, acc1, acc2, _, hi, _, hdrop
  | .const .., i, acc1, acc2, _, hi, _, hdrop
  | .lit _, i, acc1, acc2, _, hi, _, hdrop
  | .lam .., i, acc1, acc2, _, hi, _, hdrop
  | .forallE .., i, acc1, acc2, _, hi, _, hdrop
  | .letE .., i, acc1, acc2, _, hi, _, hdrop
  | .proj .., i, acc1, acc2, _, hi, _, hdrop => by
    have h0 : i = 0 := by simpa [appSpineLen] using hi
    subst h0
    simp only [getAppArgsArrFastGo, getAppArgsArrGo]
    exact Array.toList_inj.mp (by simpa using hdrop)

/-- 2x-unrolled borrowed worker for `getAppFnFast`. -/
def getAppFnGo : @& Expr md → Expr md
  | .app (.app f _) _ => getAppFnGo f
  | .app f _ => f
  | e => e

private theorem getAppFnGo_eq : ∀ (e : Expr md), getAppFnGo e = e.getAppFn
  | .app (.app f a2) a1 => by
    rw [getAppFnGo, getAppFnGo_eq f]
    rfl
  | .app (.bvar _) _ | .app (.fvar ..) _ | .app (.sort _) _ | .app (.const ..) _
  | .app (.lit _) _ | .app (.lam ..) _ | .app (.forallE ..) _ | .app (.letE ..) _
  | .app (.proj ..) _ => rfl
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _
  | .lam .. | .forallE .. | .letE .. | .proj .. => rfl

/-- Inline 0/1-arg fast path for `Expr.getAppFn` (zero cross-TU call and zero
head RC ops for 0/1-arg inputs, and 2x-unrolled borrowed loop for deeper spines).
Swapped in for `Expr.getAppFn` via `@[csimp]`. -/
@[inline] def getAppFnFast : @& Expr md → Expr md
  | .app (.app f _) _ => getAppFnGo f
  | .app f _ => f
  | e => e

private theorem getAppFnFast_eq : ∀ (e : Expr md), getAppFnFast e = e.getAppFn
  | .app (.app f a2) a1 => by
    rw [getAppFnFast, getAppFnGo_eq f]
    rfl
  | .app (.bvar _) _ | .app (.fvar ..) _ | .app (.sort _) _ | .app (.const ..) _
  | .app (.lit _) _ | .app (.lam ..) _ | .app (.forallE ..) _ | .app (.letE ..) _
  | .app (.proj ..) _ => rfl
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _
  | .lam .. | .forallE .. | .letE .. | .proj .. => rfl

@[csimp] theorem getAppFn_eq_fast : @Expr.getAppFn = @Expr.getAppFnFast := by
  funext md e
  exact (getAppFnFast_eq e).symm

theorem usize_size_ge_early : 2 ^ 32 ≤ USize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]

theorem usize_sub_one_toNat {i : USize} (hi : i ≠ 0) :
    (i - 1).toNat = i.toNat - 1 := by
  have hpos : 0 < i.toNat := match Nat.eq_zero_or_pos i.toNat with
    | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) hi
    | .inr hp => hp
  have hlt := USize.toNat_lt_size i
  rw [USize.toNat_sub, USize.toNat_one]
  rw [show USize.size - 1 + i.toNat = (i.toNat - 1) + USize.size by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Unboxed `USize` spine-argument filler using `Array.uset` (zero `Nat` ops,
zero `lean_nat_sub`, zero bounds checks). -/
def getAppArgsArrFastGoU (e : @& Expr md) (i : USize) (acc : Array (Expr md))
    (h : i.toNat ≤ acc.size) : Array (Expr md) :=
  match e with
  | .app f a .. =>
    if hi : i == 0 then acc
    else
      have hne : i ≠ 0 := fun h0 => by subst h0; simp at hi
      have hsub : (i - 1).toNat = i.toNat - 1 := usize_sub_one_toNat hne
      have hpos : 0 < i.toNat := match Nat.eq_zero_or_pos i.toNat with
        | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) hne
        | .inr hp => hp
      let i' := i - 1
      have hlt : i'.toNat < acc.size := by dsimp only [i']; omega
      getAppArgsArrFastGoU f i' (acc.uset i' a hlt) (by simp only [Array.uset, Array.size_set]; omega)
  | _ => acc

private theorem getAppArgsArrFastGoU_eq : ∀ (e : Expr md) (i : USize) (acc : Array (Expr md))
    (h : i.toNat ≤ acc.size),
    getAppArgsArrFastGoU e i acc h = getAppArgsArrFastGo e i.toNat acc h
  | .app f a, i, acc, h => by
    rw [getAppArgsArrFastGoU]
    by_cases hi : i == 0
    · rw [dite_eq_left hi]
      have h0 : i.toNat = 0 := by
        have : i = 0 := by simpa using hi
        subst this; rfl
      simp [h0, getAppArgsArrFastGo]
    · rw [dite_eq_right hi]
      have hne : i ≠ 0 := fun h0 => by subst h0; simp at hi
      have hsub : (i - 1).toNat = i.toNat - 1 := usize_sub_one_toNat hne
      have hpos : 0 < i.toNat := match Nat.eq_zero_or_pos i.toNat with
        | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) hne
        | .inr hp => hp
      rw [getAppArgsArrFastGoU_eq f (i - 1)]
      have hstep : ∀ (k : Nat) (hk : k ≤ acc.size), k = (i - 1).toNat + 1 →
          f.getAppArgsArrFastGo (i - 1).toNat (acc.uset (i - 1) a (by omega)) (by simp [Array.uset]; omega) =
          (f.app a).getAppArgsArrFastGo k acc hk := by
        rintro k hk rfl; rfl
      exact hstep i.toNat h (by omega)
  | .bvar _, _, _, _ | .fvar .., _, _, _ | .sort _, _, _, _ | .const .., _, _, _
  | .lit _, _, _, _ | .lam .., _, _, _ | .forallE .., _, _, _ | .letE .., _, _, _
  | .proj .., _, _, _ => rfl

/-- The arguments of an application spine as an `Array`, outermost last,
in one exact-sized allocation without building an intermediate `List`. -/
def getAppArgsArr (e : Expr md) : Array (Expr md) :=
  let n := appSpineLen e 0
  getAppArgsArrGo e n (Array.replicate n e)

/-- Helper for ≥ 3-argument spines: inline 3/4-arg fast paths, then unboxed `USize` filler. -/
@[specialize md] def getAppArgsArrFast3 (e : @& Expr md) (f3 a3 a2 a1 : @& Expr md) : Array (Expr md) :=
  match f3 with
  | .app f4 a4 .. =>
    match f4 with
    | .app .. =>
      let n := appSpineLen f4 4
      let acc := Array.replicate n dummyExpr
      if hlt : n < 2 ^ 31 then
        have hu : (USize.ofNat n).toNat = n :=
          USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by omega) usize_size_ge_early)
        getAppArgsArrFastGoU e (USize.ofNat n) acc (by simp [acc, hu])
      else
        getAppArgsArrFastGo e n acc (by simp [acc])
    | _ => #[a4, a3, a2, a1]
  | _ => #[a3, a2, a1]

/-- Fast runtime implementation of `getAppArgsArr`: inline 0/1/2-arg fast paths,
3/4-arg helper, persistent `dummyExpr` (zero atomic RC ops in `Array.replicate`),
and unboxed `USize` `Array.uset` filler. Swapped in for `getAppArgsArr` via `@[csimp]`. -/
@[inline, specialize md] def getAppArgsArrFast (e : @& Expr md) : Array (Expr md) :=
  match e with
  | .app f a .. =>
    match f with
    | .app f2 a2 .. =>
      match f2 with
      | .app f3 a3 .. => getAppArgsArrFast3 e f3 a3 a2 a
      | _ => #[a2, a]
    | _ => #[a]
  | _ => #[]

private theorem getAppArgsArrFast_eq (e : Expr md) :
    getAppArgsArrFast e = getAppArgsArr e := by
  cases e with
  | app f a =>
    cases f with
    | app f2 a2 =>
      cases f2 with
      | app f3 a3 =>
        cases f3 with
        | app f4 a4 =>
          cases f4 with
          | app f5 a5 =>
            have hn : appSpineLen (.app f5 a5) 4 =
                appSpineLen (.app (.app (.app (.app (.app f5 a5) a4) a3) a2) a) 0 := by
              simp only [appSpineLen]
            simp only [getAppArgsArrFast, getAppArgsArrFast3, getAppArgsArr, hn]
            split
            · rename_i hlt
              have hu : (USize.ofNat (appSpineLen (.app (.app (.app (.app (.app f5 a5) a4) a3) a2) a) 0)).toNat =
                  appSpineLen (.app (.app (.app (.app (.app f5 a5) a4) a3) a2) a) 0 :=
                USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by omega) usize_size_ge_early)
              rw [getAppArgsArrFastGoU_eq]
              simp only [hu]
              exact getAppArgsArrFastGo_eq_go _ _ _ _ _ rfl (by simp) (by simp)
            · exact getAppArgsArrFastGo_eq_go _ _ _ _ _ rfl (by simp) (by simp)
          | _ =>
            apply Array.toList_inj.mp
            simp [getAppArgsArrFast, getAppArgsArrFast3, getAppArgsArr, appSpineLen,
              getAppArgsArrGo, Array.toList_setIfInBounds]
        | _ =>
          apply Array.toList_inj.mp
          simp [getAppArgsArrFast, getAppArgsArrFast3, getAppArgsArr, appSpineLen,
            getAppArgsArrGo, Array.toList_setIfInBounds]
      | _ =>
        apply Array.toList_inj.mp
        simp [getAppArgsArrFast, getAppArgsArr, appSpineLen, getAppArgsArrGo,
          Array.toList_setIfInBounds]
    | _ =>
      simp [getAppArgsArrFast, getAppArgsArr, appSpineLen, getAppArgsArrGo]
  | _ =>
    simp [getAppArgsArrFast, getAppArgsArr, appSpineLen, getAppArgsArrGo]

@[csimp] theorem getAppArgsArr_eq_fast : @getAppArgsArr = @getAppArgsArrFast := by
  funext md e
  exact (getAppArgsArrFast_eq e).symm

/-- Single-pass spine-head and argument-array filler (proof-indexed `Array.set`). -/
def getAppFnArgsArrGo : (e : @& Expr md) → (i : Nat) → (acc : Array (Expr md)) →
    i ≤ acc.size → Expr md × Array (Expr md)
  | .app f a .., i + 1, acc, h =>
    getAppFnArgsArrGo f i (acc.set i a (by omega)) (by rw [Array.size_set]; omega)
  | e, _, acc, _ => (e, acc)

/-- Unboxed `USize` single-pass spine-head and argument-array filler (`Array.uset`). -/
def getAppFnArgsArrGoU (e : @& Expr md) (i : USize) (acc : Array (Expr md))
    (h : i.toNat ≤ acc.size) : Expr md × Array (Expr md) :=
  match e with
  | .app f a .. =>
    if hi : i == 0 then (e, acc)
    else
      have hne : i ≠ 0 := fun h0 => by subst h0; simp at hi
      have hsub : (i - 1).toNat = i.toNat - 1 := usize_sub_one_toNat hne
      have hpos : 0 < i.toNat := match Nat.eq_zero_or_pos i.toNat with
        | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) hne
        | .inr hp => hp
      let i' := i - 1
      have hlt : i'.toNat < acc.size := by dsimp only [i']; omega
      getAppFnArgsArrGoU f i' (acc.uset i' a hlt) (by simp only [Array.uset, Array.size_set]; omega)
  | e => (e, acc)

private theorem getAppFnArgsArrGoU_eq : ∀ (e : Expr md) (i : USize) (acc : Array (Expr md))
    (h : i.toNat ≤ acc.size),
    getAppFnArgsArrGoU e i acc h = getAppFnArgsArrGo e i.toNat acc h
  | .app f a, i, acc, h => by
    rw [getAppFnArgsArrGoU]
    by_cases hi : i == 0
    · rw [dite_eq_left hi]
      have h0 : i.toNat = 0 := by
        have : i = 0 := by simpa using hi
        subst this; rfl
      simp [h0, getAppFnArgsArrGo]
    · rw [dite_eq_right hi]
      have hne : i ≠ 0 := fun h0 => by subst h0; simp at hi
      have hsub : (i - 1).toNat = i.toNat - 1 := usize_sub_one_toNat hne
      have hpos : 0 < i.toNat := match Nat.eq_zero_or_pos i.toNat with
        | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) hne
        | .inr hp => hp
      rw [getAppFnArgsArrGoU_eq f (i - 1)]
      have hstep : ∀ (k : Nat) (hk : k ≤ acc.size), k = (i - 1).toNat + 1 →
          f.getAppFnArgsArrGo (i - 1).toNat (acc.uset (i - 1) a (by omega)) (by simp [Array.uset]; omega) =
          (f.app a).getAppFnArgsArrGo k acc hk := by
        rintro k hk rfl; rfl
      exact hstep i.toNat h (by omega)
  | .bvar _, _, _, _ | .fvar .., _, _, _ | .sort _, _, _, _ | .const .., _, _, _
  | .lit _, _, _, _ | .lam .., _, _, _ | .forallE .., _, _, _ | .letE .., _, _, _
  | .proj .., _, _, _ => rfl

private theorem getAppFnArgsArrGo_eq : ∀ (e : Expr md) (i : Nat)
    (acc : Array (Expr md)) (h : i ≤ acc.size),
    i = appSpineLen e 0 →
    getAppFnArgsArrGo e i acc h = (e.getAppFn, getAppArgsArrFastGo e i acc h)
  | .app f a, i + 1, acc, h, hi => by
    have hfl : i = appSpineLen f 0 := by
      rw [appSpineLen, appSpineLen_add] at hi; omega
    exact getAppFnArgsArrGo_eq f i (acc.set i a (by omega)) _ hfl
  | .app f a, 0, _, _, hi => by
    rw [appSpineLen, appSpineLen_add] at hi; omega
  | .bvar _, _, _, _, _ | .fvar .., _, _, _, _ | .sort _, _, _, _, _
  | .const .., _, _, _, _ | .lit _, _, _, _, _ | .lam .., _, _, _, _
  | .forallE .., _, _, _, _ | .letE .., _, _, _, _ | .proj .., _, _, _, _ => rfl

@[specialize md] def getAppFnArgsArr3 (e : @& Expr md) (f3 a3 a2 a1 : @& Expr md) :
    Expr md × Array (Expr md) :=
  match f3 with
  | .app f4 a4 .. =>
    match f4 with
    | .app .. =>
      let n := appSpineLen f4 4
      let acc := Array.replicate n dummyExpr
      if hlt : n < 2 ^ 31 then
        have hu : (USize.ofNat n).toNat = n :=
          USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by omega) usize_size_ge_early)
        getAppFnArgsArrGoU e (USize.ofNat n) acc (by simp [acc, hu])
      else
        getAppFnArgsArrGo e n acc (by simp [acc])
    | _ => (f4, #[a4, a3, a2, a1])
  | _ => (f3, #[a3, a2, a1])

/-- Extract the application head and argument array together without walking the
spine twice: 0/1/2-arg inline fast paths, 3/4-arg helper, persistent `dummyExpr`,
and unboxed `USize` `Array.uset` filler. -/
@[inline, specialize md] def getAppFnArgsArr (e : @& Expr md) : Expr md × Array (Expr md) :=
  match e with
  | .app f a .. =>
    match f with
    | .app f2 a2 .. =>
      match f2 with
      | .app f3 a3 .. => getAppFnArgsArr3 e f3 a3 a2 a
      | _ => (f2, #[a2, a])
    | _ => (f, #[a])
  | _ => (e, #[])

theorem getAppFnArgsArr_eq (e : Expr md) :
    getAppFnArgsArr e = (e.getAppFn, e.getAppArgsArr) := by
  rw [← getAppArgsArrFast_eq]
  cases e with
  | app f a =>
    cases f with
    | app f2 a2 =>
      cases f2 with
      | app f3 a3 =>
        cases f3 with
        | app f4 a4 =>
          cases f4 with
          | app f5 a5 =>
            have hn : appSpineLen (.app f5 a5) 4 =
                appSpineLen (.app (.app (.app (.app (.app f5 a5) a4) a3) a2) a) 0 := by
              simp only [appSpineLen]
            simp only [getAppFnArgsArr, getAppFnArgsArr3, getAppArgsArrFast, getAppArgsArrFast3]
            split
            · rename_i hlt
              have hu : (USize.ofNat (appSpineLen (.app f5 a5) 4)).toNat = appSpineLen (.app f5 a5) 4 :=
                USize.toNat_ofNat_of_lt (Nat.lt_of_lt_of_le (by omega) usize_size_ge_early)
              rw [getAppFnArgsArrGoU_eq, getAppArgsArrFastGoU_eq]
              simp only [hu]
              exact getAppFnArgsArrGo_eq _ _ _ _ hn
            · exact getAppFnArgsArrGo_eq _ _ _ _ hn
          | _ => simp [getAppFnArgsArr, getAppFnArgsArr3, getAppArgsArrFast, getAppArgsArrFast3, getAppFn]
        | _ => simp [getAppFnArgsArr, getAppFnArgsArr3, getAppArgsArrFast, getAppArgsArrFast3, getAppFn]
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- Apply `f` to the argument range `args[i:j]`. -/
@[specialize md] def mkAppRange (f : Expr md) (args : @& Array (Expr md)) (i j : Nat) : Expr md :=
  if h : i < j ∧ i < args.size then mkAppRange (mkApp f args[i]) args (i + 1) j else f
termination_by j - i

/-- Re-apply `v` to the argument spine of `e` without allocating a list or array. -/
@[specialize md] def reApplySpine (v : Expr md) : Expr md → Expr md
  | .app f a .. => mkApp (reApplySpine v f) a
  | _ => v

/-! ## The substitution walks (tasks #314, #316, #317)

ONE walk per operation — `instantiate1XP`, `instantiate1LiftXP`,
`instantiateListXP`, `instantiateRevXP`, `abstract1XP`,
`abstractRangeXP`, `instLevelParamsXP` — and ONE memo discipline.  The
design, as landed:

* **Memoise only what is shared.**  At every compound node past the
  cutoff the walk asks `withExclusive`
  (`IxCK/Kernel/Exclusive.lean`) whether the node is an EXCLUSIVE
  object — single-threaded, reference count 1.  An exclusive node
  cannot be reached twice, so it is rebuilt with the memo untouched:
  no key, no probe, no insert.  A shared node (count `> 1`,
  multi-threaded, or persistent — the installed environment) is
  probed and, on a miss, recorded after the rebuild.  The table is
  created at the first shared compound node (`none` until then); the
  root is never probed (it cannot be reached again within its own
  walk).  The official kernel's `replace_fn` caches exactly the
  `!is_likely_unshared(e)` nodes.
* **Key the memo by address and cursor.**  The key is the node's
  address, read by `withPtrAddr` (`Expr.withAddr`) at the top of the
  shared step, packed with the cursor into one `Nat` (`pkey`) — a
  scalar, no allocation, no structural hash.  The table is a
  `Std.HashMap` on that key.
* **Validate a hit by pointer identity.**  A probe that returns an
  entry is believed only after `Expr.ptrDec` (`withPtrEq`, the
  pointer comparison at runtime and the derived structural decision
  in the model) says the stored node IS the current one, and the
  cursors compare equal.  The address is therefore never trusted: a
  wrong key can only cost a rebuild, never a value.
* **Every entry is self-proving.**  A `PEnt` stores its node, its
  rebuild, its cursor and the proof `val = s node depth`.  So there is
  **no table invariant** — the table may be anything, may grow and may
  overwrite — and a validated hit yields the proof the walk's result
  type demands by rewriting along the two equalities.  This is the
  `BeqMap`/`EqPair`/`probeHit` shape of `Expr.beqGoX`, applied to the
  walks.
* **No cutoff.**  The walk is exact: it memoises every shared compound
  node it meets, for as long as the walk lasts, and nothing bounds the
  table.  The node budget of task #313 — a heuristic that stopped
  memoising after 256 nodes and restarted — is gone (task #317).

**The borrowed-parameter convention is a REQUIREMENT, not an
optimisation.**  The node is borrowed (`@&`) all the way down, and so
is the replacement.  An owned parameter is a reference of its own, and
the count `withExclusive` reads would then be "in-tree references
+ 1" — every child of a held root would answer shared, and the memo
would degenerate to the always-memoised walk.  Borrowed, the count is
the number of references INSIDE the term (plus the caller's at the
root, which is never asked), which is the question the memo exists to
answer.  **How this is checked**: by reading the generated C of every
walk (`.lake/build/ir/Ix/Kernel/Cached/ExprOpsC.c`) for a surviving
`lean_inc_ref` of the node before `lean_is_exclusive_obj` — the IR
audits of the task #314 and #316 records (DESIGN.md).  A change to
these walks that drops a `@&` or lets a `let`, a closure or a `Prod`
hold the node across the check is silently correct and measurably
slower; the audit is what catches it.

**Verification is intrinsic** (the `Expr.beqGoX` shape): a walk returns
a `Squash` of the rebuilt term with its proof of equality to the PLAIN
descent (`*P`, the reference — `Verify/Cached/OpsC.lean` proves each
`*P` equal to the specification) beside the memo, which is
unobservable.  The result is a `Subsingleton`, which is the obligation
`withExclusive` and `withPtrAddr` each ask of their continuation — so
the wrapper's theorem holds whatever the reference count and the
address are, by the primitives' contracts, never by a case analysis on
either.  Each walk's `enter*P` is the child step: the cutoff, the
compound test, then the exclusivity read; its `rec` argument is the
descent itself, inlined, so the recursive call is applied to the
subterm and termination is the walk's own.

Nothing here adds to the trust surface beyond the one allowlisted
escape: `withPtrAddr` and `withPtrEq` are `Init.Util`'s (and the tree
already relies on both, in `Expr.beqGoX` and `Name.beq`), and
`withExclusive` is `IxCK/Kernel/Exclusive.lean`'s — the walks' one
`unsafe`-implemented primitive, whose module docstring is the
justification `tests/trust-surface.sh` points at. -/

/-- The nodes a memo entry can save a descent of. -/
@[inline] def isCompound : Expr md → Bool
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => true
  | _ => false

/-- The term of a walk's result (the quotient lifts: the term is fixed
by its subtype). -/
@[inline] def resTerm {c : Expr md} {M : Type} (s : Squash ({ r : (Expr md) // r = c } × M)) : Expr md :=
  Quotient.lift (fun p => p.1.1) (fun p q _ => by rw [p.1.2, q.1.2]) s

/-- What the term of a walk's result is: the value its subtype names.
Whatever the exclusivity reads and the addresses were along the
way. -/
theorem resTerm_eq {c : Expr md} {M : Type} (s : Squash ({ r : (Expr md) // r = c } × M)) :
    resTerm s = c := by
  induction s using Quotient.ind with
  | _ p => exact p.1.2

/-! ### The memo

The key is the node's ADDRESS packed with the cursor into one `Nat`
(`pkey`: addresses are 8-byte aligned, so `addr / 8`, then the cursor
modulo `2^16` in the low bits — pure register arithmetic, a tagged
scalar, no allocation and no structural hash), and the table is a
`Std.HashMap` on it under a MIXING hash (the address bits are dense;
`hash64` is what `Lean.Ptr` uses, and the identity hash of `Nat` would
cluster them after Std's fold — the intern table's lesson of task
#89).

A structural key `(e, c)` was what the walks used before task #316: a
`Prod` allocation per entry, the node's cached hash mixed with the
cursor, and a `beq` on every probe.  The C++ kernel's `replace_fn`
pays none of that — its cache is an `unordered_map` on the raw `expr`
pointer and the offset — and neither does this.

The price of the cheap key is that the key alone proves nothing, so
the entry does: `PEnt` stores its node, its rebuild, its cursor and
the proof, and `PEnt.hit` believes a probe only after the cursors
compare equal and `Expr.ptrDec` says the stored node IS the current
one.  A key collision (an address reused within one walk cannot happen
— every recorded node is held by its entry and the root by the caller
— but nothing here depends on that) fails validation and is a miss.
Hence **no table invariant at all**: the table may grow, rehash and
overwrite freely, and no lemma about it is needed.

`withPtrAddr`'s own obligation is discharged the same way the rest of
the section's are: the continuation of the address read is the whole
shared-node step and returns a `Squash`, so it is `Subsingleton.elim`
(`Expr.withAddr`).  The address may choose HOW the walk computes —
which slot, which entry is consulted — never WHAT. -/

/-- The packed key: the node's address over its 8-byte alignment,
then the cursor modulo `2^16` in the low bits.  Pure `UInt64` register
arithmetic; a tagged scalar as a `Nat` (addresses are below `2^47`).
In the model the address is `0` and the key is the cursor — the
tables never rely on the key: an entry validates itself. -/
@[inline] def pkey (addr : USize) (c : Nat) : Nat :=
  (addr.toUInt64 / 8 * 65536 + (UInt64.ofNat c &&& 65535)).toNat

/-- A memo entry: the node it was made for, its rebuild, the cursor,
and the proof — the entry is its own invariant. -/
structure PEnt (s : Expr md → Nat → Expr md) where
  node : Expr md
  val : Expr md
  depth : Nat
  eq : val = s node depth

/-- A validated hit: the cursor compares equal and the stored node IS
the current one (by pointer at runtime — `Expr.ptrDec` — structurally
in the model); then the entry's proof is the walk's. -/
@[inline] def PEnt.hit {s : Expr md → Nat → Expr md} {β : Sort u} (p : PEnt s) (e : Expr md) (c : Nat)
    (k : { r : (Expr md) // r = s e c } → β) (miss : Unit → β) : β :=
  if hd : p.depth = c then
    match Expr.ptrDec p.node e with
    | isTrue hn => k ⟨p.val, by rw [p.eq, hn, hd]⟩
    | isFalse _ => miss ()
  else miss ()

/-- The hash-map variant's key: the packed `Nat` under a MIXING hash —
the identity hash of `Nat` clusters dense address bits after Std's
fold (the intern table's lesson, task #89). -/
structure PKey where
  val : Nat

instance : BEq PKey := ⟨fun a b => a.val == b.val⟩
instance : Hashable PKey := ⟨fun k => hash64 (UInt64.ofNat k.val)⟩

/-- Full-avalanche 64-bit hash of `(addr, c)` with uniform entropy in the low
bits for power-of-2 bitmask open addressing (`hkey.toUSize &&& mask`). -/
@[inline] def pkeyHash (addr : USize) (c : Nat) : UInt64 :=
  let x := (addr.toUInt64 >>> 3) ^^^ (UInt64.ofNat c * 0x9e3779b97f4a7c15)
  let x := x * 0xbf58476d1ce4e5b9
  x ^^^ (x >>> 32) ^^^ (x >>> 16)

theorem usize_land_le (a b : USize) : (a &&& b).toNat ≤ b.toNat := by
  rw [USize.toNat_and]
  exact Nat.and_le_right

theorem usize_size_ge : 2 ^ 32 ≤ USize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]

theorem usize_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n := by
  have hs : n < USize.size := Nat.lt_of_lt_of_le h usize_size_ge
  exact USize.toNat_ofNat_of_lt hs

theorem usize_sub_one_lt {x : USize} (h : x ≠ 0) : (x - 1).toNat < x.toNat := by
  have hx : 0 < x.toNat := match Nat.eq_zero_or_pos x.toNat with
    | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) h
    | .inr hp => hp
  have hlt := USize.toNat_lt_size x
  have h1 : (1 : USize).toNat = 1 := USize.toNat_one
  rw [USize.toNat_sub, h1]
  have hmod : (USize.size - 1 + x.toNat) % USize.size = x.toNat - 1 := by
    rw [show USize.size - 1 + x.toNat = (x.toNat - 1) + USize.size by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega

/-- One slot of the flat open-addressed substitution memo table:
either `.empty` (scalar tag, 0 allocations) or `.occ` holding the 64-bit hash key,
the input node, its rebuilt value, the cursor, and the self-proving equality.
Replaces `Option` + `PEnt` + `AssocList.cons` (3 heap objects → 1, 0 pointer chasing). -/
inductive FlatSlot (s : Expr md → Nat → Expr md) where
  | empty
  | occ (key : UInt64) (node val : Expr md) (depth : Nat) (eq : val = s node depth)

instance : Inhabited (FlatSlot s) := ⟨.empty⟩

/-- Flat open-addressed linear-probing memo table for substitution walks.
Starts at capacity 64, doubles at 50% load (`count ≥ mask >>> 1`), uses
proof-indexed `uget`/`uset` (zero bounds checks), and has no table invariant
beyond `hmask : mask.toNat + 1 = slots.size`. -/
structure FlatTab (s : Expr md → Nat → Expr md) where
  slots : Array (FlatSlot s)
  count : USize
  mask : USize
  hmask : mask.toNat + 1 = slots.size

theorem usize_add_one_toNat {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have hlt := USize.lt_iff_toNat_lt.mp h
  have hsz := USize.toNat_lt_size n
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by rw [← USize.size]; omega)

/-- Cold-path `DecidableEq` fallback for `ptrDecFast` (not inlined into hot walks). -/
@[noinline, specialize md] def decEqExprSlow {md : Mode} (a b : @& Expr md) : Decidable (a = b) :=
  Expr.decEqPtr a b

/-- Pointer-first identity check with `@[noinline]` structural fallback so hot
memo probes stay compact in L1 instruction cache. -/
@[inline, specialize md] def ptrDecFast {md : Mode} (a b : @& Expr md) : Decidable (a = b) :=
  match md with
  | .anon => withPtrEqDecEq (@withPtrEq (Expr .anon)) (fun _ _ _ _ => rfl) a b (fun _ => decEqExprSlow a b)
  | .meta => withPtrEqDecEq (@withPtrEq (Expr .meta)) (fun _ _ _ _ => rfl) a b (fun _ => decEqExprSlow a b)
  | .source => withPtrEqDecEq (@withPtrEq (Expr .source)) (fun _ _ _ _ => rfl) a b (fun _ => decEqExprSlow a b)

/-- Cold-path `Level` equality fallback for `ptrDecLevelFast`. -/
@[noinline] def decEqLevelSlow (a b : @& Level) : Decidable (a = b) :=
  decEq a b

/-- Pointer-first identity check for `Level`. -/
@[inline] def ptrDecLevelFast (a b : @& Level) : Decidable (a = b) :=
  withPtrEqDecEq (@withPtrEq Level) (fun _ _ _ _ => rfl) a b (fun _ => decEqLevelSlow a b)

/-- Cold-path `BinderMeta` equality fallback for `ptrDecBinderMetaFast`. -/
@[noinline] def decEqBinderMetaSlow (a b : @& BinderMeta) : Decidable (a = b) :=
  decEq a b

/-- Pointer-first identity check for `BinderMeta`. -/
@[inline] def ptrDecBinderMetaFast (a b : @& BinderMeta) : Decidable (a = b) :=
  withPtrEqDecEq (@withPtrEq BinderMeta) (fun _ _ _ _ => rfl) a b (fun _ => decEqBinderMetaSlow a b)

/-- Cold-path `List Level` equality fallback for `ptrDecLevelsFast`. -/
@[noinline] def decEqLevelsSlow (a b : @& List Level) : Decidable (a = b) :=
  decEq a b

/-- Pointer-first identity check for `List Level`. -/
@[inline] def ptrDecLevelsFast (a b : @& List Level) : Decidable (a = b) :=
  withPtrEqDecEq (@withPtrEq (List Level)) (fun _ _ _ _ => rfl) a b (fun _ => decEqLevelsSlow a b)

/-! ### Unboxed cutoff deciders -/

theorem bvarB_le_of_bvarOfData_le {e : Expr md} {d : UInt64}
    (hd : d.toNat < 32767) (hle : bvarOfData e.data ≤ d) :
    e.bvarB ≤ d.toNat := by
  have hraw : e.bvarBRaw ≤ d.toNat := UInt64.le_iff_toNat_le.mp hle
  have hne : (e.bvarBRaw == satRange) = false := by
    simp only [beq_eq_false_iff_ne, satRange]; omega
  show (if e.bvarBRaw == satRange then bvarBoundMemo e else e.bvarBRaw) ≤ d.toNat
  rw [hne]; exact hraw

theorem bvarB_gt_of_bvarOfData_gt {e : Expr md} {d : UInt64}
    (hns : bvarOfData e.data < 32767) (hgt : ¬ bvarOfData e.data ≤ d) :
    ¬ e.bvarB ≤ d.toNat := by
  have hlt : e.bvarBRaw < 32767 := UInt64.lt_iff_toNat_lt.mp hns
  have hgt' : ¬ e.bvarBRaw ≤ d.toNat := fun h => hgt (UInt64.le_iff_toNat_le.mpr h)
  have hne : (e.bvarBRaw == satRange) = false := by
    simp only [beq_eq_false_iff_ne, satRange]; omega
  show ¬ (if e.bvarBRaw == satRange then bvarBoundMemo e else e.bvarBRaw) ≤ d.toNat
  rw [hne]; exact hgt'

@[noinline, specialize md] def bvarLeSlow (e : @& Expr md) (d : Nat) : Decidable (e.bvarB ≤ d) :=
  inferInstance

/-- Fast unboxed `e.bvarB ≤ d` decider: for `d < 32767`, avoids `Nat` conversion,
`lean_nat_dec_le`, and `bvarBoundMemo` inlining on the 100% unsaturated path. -/
@[inline, specialize md] def bvarLeDec (e : @& Expr md) (d : Nat) : Decidable (e.bvarB ≤ d) :=
  if hd : d < 32767 then
    let dU : UInt64 := UInt64.ofNat d
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    let raw := bvarOfData e.data
    if hle : raw ≤ dU then
      isTrue (hdu ▸ bvarB_le_of_bvarOfData_le (by omega) hle)
    else if hns : raw < 32767 then
      isFalse (hdu ▸ bvarB_gt_of_bvarOfData_gt hns hle)
    else
      bvarLeSlow e d
  else
    bvarLeSlow e d

theorem fvarBRaw_le_fvarRange : ∀ (e : Expr md), e.fvarBRaw ≤ fvarRange e
  | .fvar idx _ => by simp only [fvarBRaw_fvar, fvarRange]; exact Nat.min_le_left _ _
  | .bvar _ | .sort _ | .const .. | .lit _ => by simp [fvarRange]
  | .app f a => by
    simp only [fvarBRaw_app, fvarRange]
    exact Nat.max_le.mpr ⟨Nat.le_trans (fvarBRaw_le_fvarRange f) (Nat.le_max_left ..),
      Nat.le_trans (fvarBRaw_le_fvarRange a) (Nat.le_max_right ..)⟩
  | .lam ty b _ => by
    simp only [fvarBRaw_lam, fvarRange]
    exact Nat.max_le.mpr ⟨Nat.le_trans (fvarBRaw_le_fvarRange ty) (Nat.le_max_left ..),
      Nat.le_trans (fvarBRaw_le_fvarRange b) (Nat.le_max_right ..)⟩
  | .forallE ty b _ => by
    simp only [fvarBRaw_forallE, fvarRange]
    exact Nat.max_le.mpr ⟨Nat.le_trans (fvarBRaw_le_fvarRange ty) (Nat.le_max_left ..),
      Nat.le_trans (fvarBRaw_le_fvarRange b) (Nat.le_max_right ..)⟩
  | .letE ty v b _ => by
    simp only [fvarBRaw_letE, fvarRange]
    have ht := fvarBRaw_le_fvarRange ty
    have hv := fvarBRaw_le_fvarRange v
    have hb := fvarBRaw_le_fvarRange b
    omega
  | .proj _ _ sub => by
    simp only [fvarBRaw_proj, fvarRange]
    exact fvarBRaw_le_fvarRange sub

theorem fvarB_le_iff_of_lt {e : Expr md} {d : UInt64} (hd : d.toNat < 32767) :
    fvarOfData e.data ≤ d ↔ e.fvarB ≤ d.toNat := by
  constructor
  · intro hle
    have hraw : e.fvarBRaw ≤ d.toNat := UInt64.le_iff_toNat_le.mp hle
    have hne : (e.fvarBRaw == satRange) = false := by
      simp only [beq_eq_false_iff_ne, satRange]; omega
    show (if e.fvarBRaw == satRange then fvarRangeMemo e else e.fvarBRaw) ≤ d.toNat
    rw [hne]; exact hraw
  · intro hle
    rw [fvarB_eq] at hle
    have hraw : e.fvarBRaw ≤ d.toNat := Nat.le_trans (fvarBRaw_le_fvarRange e) hle
    exact UInt64.le_iff_toNat_le.mpr hraw

theorem fvarB_eq_zero_iff (e : Expr md) :
    (fvarOfData e.data == 0) = (e.fvarB == 0) := by
  have hiff := fvarB_le_iff_of_lt (e := e) (d := 0) (by decide)
  simp only [UInt64.toNat_zero] at hiff
  cases h : (fvarOfData e.data == 0)
  · have hne : fvarOfData e.data ≠ 0 := by simpa [beq_eq_false_iff_ne] using h
    have hnotle : ¬ fvarOfData e.data ≤ 0 := fun hle => by
      have : (fvarOfData e.data).toNat ≤ 0 := UInt64.le_iff_toNat_le.mp hle
      exact hne (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
    have hnotb : ¬ e.fvarB ≤ 0 := fun hb => hnotle (hiff.mpr hb)
    symm; simp only [beq_eq_false_iff_ne]; omega
  · have heq : fvarOfData e.data = 0 := by simpa using h
    have hb : e.fvarB ≤ 0 := hiff.mp (by rw [heq]; exact UInt64.le_refl _)
    symm; simp only [beq_iff_eq]; omega

@[noinline, specialize md] def fvarLeSlow (e : @& Expr md) (d : Nat) : Decidable (e.fvarB ≤ d) :=
  inferInstance

/-- Fast unboxed `e.fvarB ≤ d` decider: exact single-comparison `UInt64` test for `d < 32767`. -/
@[inline, specialize md] def fvarLeDec (e : @& Expr md) (d : Nat) : Decidable (e.fvarB ≤ d) :=
  if hd : d < 32767 then
    let dU : UInt64 := UInt64.ofNat d
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    if hle : fvarOfData e.data ≤ dU then
      isTrue (hdu ▸ (fvarB_le_iff_of_lt (by omega)).mp hle)
    else
      isFalse (fun h => hle ((fvarB_le_iff_of_lt (by omega)).mpr (hdu ▸ h)))
  else
    fvarLeSlow e d

/-- Fast unboxed `(e.fvarB == 0) = true` decider (never touches `fvarRangeMemo`). -/
@[inline, specialize md] def fvarEqZeroDec (e : @& Expr md) : Decidable ((e.fvarB == 0) = true) :=
  if h : (fvarOfData e.data == 0) = true then
    isTrue (by rw [← fvarB_eq_zero_iff]; exact h)
  else
    isFalse (by rw [← fvarB_eq_zero_iff]; exact h)

/-- Unboxed 1-byte (`uint8_t`) proof-carrying boolean (used by `FlatTrueTab.probeHit`).
Both constructors have 0 runtime fields, so it compiles to a bare scalar `0`/`1`
with zero heap allocation. -/
inductive SamePtr (P : Prop) where
  | diff
  | same (h : P)

private theorem level_subst_of_not_hasParamData (ks : List LevelParam) (us : List Level) :
    ∀ (u : Level), u.hasParamData = false → Level.subst ks us u = u
  | .zero, _ => rfl
  | .param _, h => Bool.noConfusion h
  | .succ a, h => by rw [Level.subst, level_subst_of_not_hasParamData ks us a h]
  | .max a b, h => by
    have hab : a.hasParamData = false ∧ b.hasParamData = false := by
      simpa [Level.hasParamData] using h
    rw [Level.subst, level_subst_of_not_hasParamData ks us a hab.1,
      level_subst_of_not_hasParamData ks us b hab.2]
  | .imax a b, h => by
    have hab : a.hasParamData = false ∧ b.hasParamData = false := by
      simpa [Level.hasParamData] using h
    rw [Level.subst, level_subst_of_not_hasParamData ks us a hab.1,
      level_subst_of_not_hasParamData ks us b hab.2]

/-- `Level.subst` with O(1) `!u.hasParamData` ground-level cutoff. -/
@[inline] def levelSubstFast (ks : @& List LevelParam) (us : @& List Level) (u : Level) : Level :=
  if !u.hasParamData then u else Level.subst ks us u

theorem levelSubstFast_eq (ks : List LevelParam) (us : List Level) (u : Level) :
    levelSubstFast ks us u = Level.subst ks us u := by
  unfold levelSubstFast
  cases h : u.hasParamData
  · simp [level_subst_of_not_hasParamData ks us u h]
  · simp

/-- Zero-closure level-list substitution using O(1) `!u.hasParamData` cutoff. -/
def levelsSubstFast (ks : @& List LevelParam) (us : @& List Level) : @& List Level → List Level
  | [] => []
  | v :: rest => levelSubstFast ks us v :: levelsSubstFast ks us rest

theorem levelsSubstFast_eq (ks : List LevelParam) (us : List Level) :
    ∀ vs : List Level, levelsSubstFast ks us vs = vs.map (Level.subst ks us)
  | [] => rfl
  | v :: rest => by rw [levelsSubstFast, List.map_cons, levelSubstFast_eq, levelsSubstFast_eq]

/-! ### Unboxed `TryBool` and budget helpers for zero-alloc `Bool` walks -/

/-- Unboxed 3-state scalar (`uint8_t`) for single-pass budgeted `Bool` walks. -/
inductive TryBool where
  | false
  | true
  | bail

/-- Specification predicate for `TryBool`: `.false` / `.true` prove the exact
target boolean; `.bail` is unconstrained (triggers memoized `*St` fallback). -/
@[reducible] def TryBool.Matches (r : TryBool) (b : Bool) : Prop :=
  match r with
  | .false => b = Bool.false
  | .true => b = Bool.true
  | .bail => True

private theorem tryBool_and_comb {r1 : TryBool} {b1 b2 : Bool} (k : TryBool)
    (h1 : r1.Matches b1) (h2 : k.Matches b2) :
    (match r1 with | .false => TryBool.false | .bail => TryBool.bail | .true => k).Matches (b1 && b2) := by
  cases r1 with
  | false => simp [TryBool.Matches] at h1 ⊢; simp [h1]
  | bail => trivial
  | true => simp [TryBool.Matches] at h1; rw [h1, Bool.true_and]; exact h2

private theorem tryBool_and_comb_comm {r2 : TryBool} {b1 b2 : Bool} (k : TryBool)
    (h2 : r2.Matches b2) (h1 : k.Matches b1) :
    (match r2 with | .false => TryBool.false | .bail => TryBool.bail | .true => k).Matches (b1 && b2) := by
  rw [Bool.and_comm]
  exact tryBool_and_comb k h2 h1

/-- Single-switch check: `true` iff `e` is a compound/fvar node with `fvarOfData ≠ 0`. -/
def isLiveCompoundFVar0 (e : @& Expr md) : Bool :=
  match e with
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => fvarOfData e.data != 0
  | _ => false

/-- Single-switch check: `true` iff `e` is a recursive node with `hasLP = true`. -/
def isLiveCompoundLP (e : @& Expr md) : Bool :=
  match e with
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => e.hasLP
  | _ => false

private theorem hasLP_eq_false_of_not_liveCompoundLP {e : Expr md}
    (hc : match e with | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => True | _ => False)
    (hnl : isLiveCompoundLP e = false) : e.hasLP = false := by
  cases e <;> simp_all [isLiveCompoundLP]

theorem uint32_sub_one_toNat {b : UInt32} (h : b ≠ 0) : (b - 1).toNat = b.toNat - 1 := by
  have hpos : 0 < b.toNat := match Nat.eq_zero_or_pos b.toNat with
    | .inl h0 => absurd (UInt32.toNat_inj.mp (by simpa using h0)) h
    | .inr hp => hp
  have hle : (1 : UInt32) ≤ b := UInt32.le_iff_toNat_le.mpr (by rw [UInt32.toNat_one]; omega)
  rw [UInt32.toNat_sub_of_le b 1 hle, UInt32.toNat_one]

/-- Asymmetric linear-work budget split for binary live compound nodes (`b ≥ 2`):
gives `big = b - small` to the deeper side (spine `f` / binder `body`) and
`small = max 1 (b >>> 2)` to the shallower side (`a` / `ty`). Since
`big + small = b` with `1 ≤ big, small < b`, total nodes visited across ANY DAG
is strictly `≤ 2 * b - 1`. -/
@[inline] def budgetSmall (b : UInt32) : UInt32 :=
  if b < 4 then 1 else b >>> 2

theorem budgetSmall_pos_lt {b : UInt32} (hb : ¬ b ≤ 1) :
    1 ≤ (budgetSmall b).toNat ∧ (budgetSmall b).toNat < b.toNat := by
  have hb2 : 2 ≤ b.toNat := by
    have : ¬ b.toNat ≤ 1 := fun h => hb (UInt32.le_iff_toNat_le.mpr h)
    omega
  unfold budgetSmall
  split
  · constructor <;> simp; omega
  · rename_i hge
    have hb4 : 4 ≤ b.toNat := by
      have : ¬ b.toNat < 4 := fun h => hge (UInt32.lt_iff_toNat_lt.mpr h)
      omega
    have hshr : (b >>> 2).toNat = b.toNat / 4 := by
      rw [UInt32.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    omega

theorem budgetBig_le {b : UInt32} (hb : ¬ b ≤ 1) :
    (b - budgetSmall b).toNat + 1 ≤ b.toNat := by
  have ⟨h1, h2⟩ := budgetSmall_pos_lt hb
  have hlt := b.toNat_lt
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt h2))]
  omega

theorem uint64_add_one_toNat {d : UInt64} (hd : d.toNat < 32767) :
    (d + 1).toNat = d.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

/-- Initial flat table of capacity 16 containing one entry (zero probing). -/
@[inline] def FlatTab.singleton {s : Expr md → Nat → Expr md}
    (hkey : UInt64) (node val : Expr md) (c : Nat) (eq : val = s node c) : FlatTab s :=
  let slots : Array (FlatSlot s) := Array.replicate 16 .empty
  let idx : USize := hkey.toUSize &&& 15
  have h15 : (15 : USize).toNat = 15 := usize_toNat_ofNat_lt (by decide)
  have hlt : idx.toNat < slots.size := by
    have hle : idx.toNat ≤ (15 : USize).toNat := usize_land_le hkey.toUSize 15
    simp only [slots, Array.size_replicate, h15] at hle ⊢
    omega
  { slots := slots.uset idx (.occ hkey node val c eq) hlt
    count := 1
    mask := 15
    hmask := by simp [slots, Array.uset, h15] }

/-- Linear-probing slot lookup: returns the matching slot index `≤ mask`,
or `mask + 1` on miss. Zero allocations, unboxed `USize` loop. -/
def FlatTab.probeIdx {s : Expr md → Nat → Expr md}
    (slots : @& Array (FlatSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (fuel : USize) (idx : USize) : USize :=
  if hf : fuel == 0 then mask + 1
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => mask + 1
    | .occ k' _ _ depth _ =>
      if k' == hkey && depth == c then idx'
      else probeIdx slots mask hmask hkey c (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

/-- Linear-probing in-place insertion into `slots`, preserving `slots.size`. -/
def FlatTab.putGo {s : Expr md → Nat → Expr md}
    (slots : Array (FlatSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (slot : FlatSlot s) (fuel : USize) (idx : USize) :
    { a : Array (FlatSlot s) // a.size = slots.size } :=
  if hf : fuel == 0 then ⟨slots, rfl⟩
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
    | .occ k' _ _ depth _ =>
      if k' == hkey && depth == c then
        ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
      else
        putGo slots mask hmask hkey c slot (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

/-- Zero-allocation unboxed `USize` rehash of all occupied slots from `old` into `dst`:
moves existing `FlatSlot` pointers directly without reconstructing `.occ` nodes. -/
def FlatTab.rehashGo {s : Expr md → Nat → Expr md}
    (old : @& Array (FlatSlot s)) (oldCap : USize) (holdCap : oldCap.toNat = old.size) (i : USize)
    (dst : Array (FlatSlot s)) (newMask : USize) (hmask : newMask.toNat + 1 = dst.size) :
    { a : Array (FlatSlot s) // a.size = dst.size } :=
  if h : i < oldCap then
    have hlt : i.toNat < old.size := by
      have := USize.lt_iff_toNat_lt.mp h; omega
    have hinc : (i + 1).toNat = i.toNat + 1 := usize_add_one_toNat h
    let slot := old.uget i hlt
    match slot with
    | .empty => rehashGo old oldCap holdCap (i + 1) dst newMask hmask
    | .occ hkey _ _ depth _ =>
      let ⟨dst', hsz⟩ := putGo dst newMask hmask hkey depth slot (newMask + 1) hkey.toUSize
      let ⟨res, hsz2⟩ := rehashGo old oldCap holdCap (i + 1) dst' newMask (hsz ▸ hmask)
      ⟨res, hsz2.trans hsz⟩
  else ⟨dst, rfl⟩
termination_by oldCap.toNat - i.toNat
decreasing_by
  all_goals (have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Insert into a flat table, doubling capacity at 50% load (`count ≥ mask >>> 1`). -/
def FlatTab.insert {s : Expr md → Nat → Expr md} (t : FlatTab s)
    (hkey : UInt64) (node val : Expr md) (c : Nat) (eq : val = s node c) : FlatTab s :=
  let ⟨slots, count, mask, hmask⟩ := t
  let slot := FlatSlot.occ hkey node val c eq
  if count ≥ (mask >>> 1) then
    if hcap : mask < 268435456 then
      let newCap := slots.size * 2
      have hmlt : mask.toNat < 268435456 := by
        have h1 := USize.lt_iff_toNat_lt.mp hcap
        have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
        omega
      let oldCap : USize := mask + 1
      have holdCap : oldCap.toNat = slots.size := by
        have hsz := USize.toNat_lt_size mask
        have hge := usize_size_ge
        simp only [oldCap, USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega : mask.toNat + 1 < USize.size)]
        exact hmask
      let newMask : USize := USize.ofNat (newCap - 1)
      have hnm : newMask.toNat + 1 = (Array.replicate newCap (.empty : FlatSlot s)).size := by
        have hlt2 : newCap - 1 < 2 ^ 32 := by omega
        rw [usize_toNat_ofNat_lt hlt2, Array.size_replicate]
        omega
      let ⟨dst, hdst⟩ := rehashGo slots oldCap holdCap 0 (Array.replicate newCap .empty) newMask hnm
      let ⟨dst2, hdst2⟩ := putGo dst newMask (hdst ▸ hnm) hkey c slot (newMask + 1) hkey.toUSize
      { slots := dst2, count := count + 1, mask := newMask, hmask := by rw [hdst2, hdst, hnm] }
    else
      let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
      { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }
  else
    let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
    { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }

/-- The flat open-addressed substitution memo table. -/
abbrev HTab (s : Expr md → Nat → Expr md) := FlatTab s

/-- The pointer-keyed memo: absent until the first shared compound
node. -/
abbrev MemoXP (s : Expr md → Nat → Expr md) := Option (HTab s)

/-- A pointer-keyed walk's result: the term, fixed by its proof,
beside the memo. -/
abbrev ResXP (s : Expr md → Nat → Expr md) (e : Expr md) (c : Nat) :=
  { r : (Expr md) // r = s e c } × MemoXP s

/-- Record an entry under its 64-bit hash key in the flat table (or create a
fresh 32-slot table on first shared node). `@[noinline]` keeps `*XP` walks compact. -/
@[noinline] def MemoXP.insertFlat {s : Expr md → Nat → Expr md} (memo : MemoXP s)
    (hkey : UInt64) (node val : Expr md) (c : Nat) (eq : val = s node c) : MemoXP s :=
  match memo with
  | none => some (FlatTab.singleton hkey node val c eq)
  | some m => some (m.insert hkey node val c eq)

/-- Compatibility wrapper for `MemoXP.insert`. -/
@[inline] def MemoXP.insert {s : Expr md → Nat → Expr md} (memo : MemoXP s) (key : Nat)
    (p : PEnt s) : MemoXP s :=
  memo.insertFlat (hash64 (UInt64.ofNat key)) p.node p.val p.depth p.eq

/-- Probe `m` for `(hkey, e, c)` validating by pointer identity (`ptrDecFast`).
Returns `some ⟨val, eq⟩` on hit and `none` on miss (zero allocation on miss). -/
@[noinline, specialize md] def FlatTab.probeHit {s : Expr md → Nat → Expr md}
    (m : @& FlatTab s) (hkey : UInt64) (e : @& Expr md) (c : Nat) :
    Option { r : Expr md // r = s e c } :=
  let idx := FlatTab.probeIdx m.slots m.mask m.hmask hkey c (m.mask + 1) hkey.toUSize
  if hlt : idx ≤ m.mask then
    have hlt' : idx.toNat < m.slots.size := by
      have := USize.le_iff_toNat_le.mp hlt
      have := m.hmask
      omega
    match m.slots[idx]'hlt' with
    | .occ _ node val depth eq =>
      if hd : depth = c then
        match ptrDecFast node e with
        | isTrue hn => some ⟨val, by rw [eq, hn, hd]⟩
        | isFalse _ => none
      else none
    | .empty => none
  else none

/-- The shared-node step over the flat open-addressed pointer-keyed memo:
single miss path (zero code duplication), compact `@[noinline]` insert, and
L1-friendly `ptrDecFast` hit validation. -/
@[inline] def MemoXP.shared {s : Expr md → Nat → Expr md} (memo : MemoXP s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (ResXP s e c)) : Squash (ResXP s e c) :=
  withAddr e fun addr =>
  let hkey := pkeyHash addr c
  let hit : Option { r : Expr md // r = s e c } :=
    match memo with
    | none => none
    | some m => m.probeHit hkey e c
  match hit with
  | some r => Squash.mk (r, memo)
  | none =>
    Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
      Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e r c hr)

/-- The cursor-free instance (`instLevelParams`): the cursored memo at
cursor `0`. -/
abbrev MemoXP0 (s : Expr md → Expr md) := MemoXP (fun e _ => s e)

abbrev ResXP0 (s : Expr md → Expr md) (e : Expr md) := { r : (Expr md) // r = s e } × MemoXP0 s

@[inline] def MemoXP0.shared {s : Expr md → Expr md} (memo : MemoXP0 s) (e : @& Expr md)
    (rec : Unit → Squash (ResXP0 s e)) : Squash (ResXP0 s e) :=
  MemoXP.shared (s := fun e _ => s e) memo e 0 rec

/-! ### Zero-alloc 1-switch bounded live-node scanners (`hasSmallLive*U`)

For small terms (`< 16` live compound nodes — the vast majority of kernel calls,
especially on persistent `FEnv` expressions where `withExcl` always answers `false`),
these 1-switch unboxed register scans allocate **0** heap objects on bailout and route
directly to a bare-`Expr` 1-switch unboxed `*DirectU` traversal (zero `Memo`, zero
`Prod`, zero `FlatTab`, zero `withExcl`). Truly large terms or DAGs bail out in O(16)
register operations with zero wasted allocations and fall through to `*XP`.

Matching `e` before reading `e.data` eliminates the double constructor switch per node
and skips loading `e.data` completely on atoms. -/

/-- Default compound-node budget for zero-alloc `hasSmallLive*U` pre-checks. -/
def smallWalkBudget : UInt32 := 16

/-- Default compound-node budget for zero-alloc single-pass `TryBool` walks. -/
def smallBoolWalkBudget : UInt32 := 24

private theorem uint32_sub_one_le_of_not_le_one {r : UInt32} (h : ¬ r ≤ 1) :
    (r - 1).toNat = r.toNat - 1 ∧ 2 ≤ r.toNat := by
  have hr : 2 ≤ r.toNat := by
    have : ¬ r.toNat ≤ 1 := fun hle => h (UInt32.le_iff_toNat_le.mpr hle)
    omega
  have h1 : (1 : UInt32) ≤ r := UInt32.le_iff_toNat_le.mpr (by rw [UInt32.toNat_one]; omega)
  exact ⟨by rw [UInt32.toNat_sub_of_le r 1 h1, UInt32.toNat_one], hr⟩

/-- 1-switch zero-alloc bounded live-node scan for bvar substitutions (`d < 32700`).
Returns `> 0` iff `< rem` live compound nodes exist, `0` on exhaustion. -/
@[specialize md] def hasSmallLiveBVarU (e : @& Expr md) (d : UInt64) (rem : UInt32) : UInt32 :=
  match e with
  | .app f a .. =>
    if bvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveBVarU f d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveBVarU a d rem
  | .lam ty body _ .. | .forallE ty body _ .. =>
    if bvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveBVarU ty d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveBVarU body (d + 1) rem
  | .letE ty val body _ =>
    if bvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveBVarU ty d (rem - 1)
      if rem == 0 then 0 else
      let rem := hasSmallLiveBVarU val d rem
      if rem == 0 then 0 else hasSmallLiveBVarU body (d + 1) rem
  | .proj _ _ sub .. =>
    if bvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else hasSmallLiveBVarU sub d (rem - 1)
  | _ => rem

private theorem hasSmallLiveBVarU_le : ∀ (e : Expr md) (d : UInt64) (rem : UInt32),
    (hasSmallLiveBVarU e d rem).toNat ≤ rem.toNat := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d rem; rw [hasSmallLiveBVarU]; split
    · exact Nat.le_refl _
    · split
      · simp
      · rename_i hr1
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have h1 := ihf d (rem - 1)
        by_cases h0 : hasSmallLiveBVarU f d (rem - 1) = 0
        · simp [h0]
        · have hb : (hasSmallLiveBVarU f d (rem - 1) == 0) = false := beq_false_of_ne h0
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have h2 := iha d (hasSmallLiveBVarU f d (rem - 1)); omega
  | lam ty b _ iht ihb =>
    intro d rem; rw [hasSmallLiveBVarU]; split
    · exact Nat.le_refl _
    · split
      · simp
      · rename_i hr1
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have h1 := iht d (rem - 1)
        by_cases h0 : hasSmallLiveBVarU ty d (rem - 1) = 0
        · simp [h0]
        · have hb : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne h0
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have h2 := ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)); omega
  | forallE ty b _ iht ihb =>
    intro d rem; rw [hasSmallLiveBVarU]; split
    · exact Nat.le_refl _
    · split
      · simp
      · rename_i hr1
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have h1 := iht d (rem - 1)
        by_cases h0 : hasSmallLiveBVarU ty d (rem - 1) = 0
        · simp [h0]
        · have hb : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne h0
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have h2 := ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)); omega
  | letE ty v b _ iht ihv ihb =>
    intro d rem; rw [hasSmallLiveBVarU]; split
    · exact Nat.le_refl _
    · split
      · simp
      · rename_i hr1
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have h1 := iht d (rem - 1)
        by_cases h0 : hasSmallLiveBVarU ty d (rem - 1) = 0
        · simp [h0]
        · have hb : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne h0
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have h2 := ihv d (hasSmallLiveBVarU ty d (rem - 1))
          by_cases h0v : hasSmallLiveBVarU v d (hasSmallLiveBVarU ty d (rem - 1)) = 0
          · simp [h0v]
          · have hbv : (hasSmallLiveBVarU v d (hasSmallLiveBVarU ty d (rem - 1)) == 0) = false :=
              beq_false_of_ne h0v
            simp only [hbv, Bool.false_eq_true, ↓reduceIte]
            have h3 := ihb (d + 1) (hasSmallLiveBVarU v d (hasSmallLiveBVarU ty d (rem - 1)))
            omega
  | proj _ _ sub ih =>
    intro d rem; rw [hasSmallLiveBVarU]; split
    · exact Nat.le_refl _
    · split
      · simp
      · rename_i hr1
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have h1 := ih d (rem - 1); omega
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d rem; simp [hasSmallLiveBVarU]

/-- 1-switch zero-alloc bounded live-node scan for fvar abstractions (`d < 32767`). -/
@[specialize md] def hasSmallLiveFVarU (e : @& Expr md) (d : UInt64) (rem : UInt32) : UInt32 :=
  match e with
  | .app f a .. =>
    if fvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveFVarU f d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveFVarU a d rem
  | .lam ty body _ .. | .forallE ty body _ .. =>
    if fvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveFVarU ty d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveFVarU body d rem
  | .letE ty val body _ =>
    if fvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveFVarU ty d (rem - 1)
      if rem == 0 then 0 else
      let rem := hasSmallLiveFVarU val d rem
      if rem == 0 then 0 else hasSmallLiveFVarU body d rem
  | .proj _ _ sub .. =>
    if fvarOfData e.data ≤ d then rem
    else if rem ≤ 1 then 0
    else hasSmallLiveFVarU sub d (rem - 1)
  | _ => rem

/-- 1-switch zero-alloc bounded live-node scan for level-parameter walks (`!e.hasLP`). -/
@[specialize md] def hasSmallLiveLPU (e : @& Expr md) (rem : UInt32) : UInt32 :=
  match e with
  | .const .. =>
    if !e.hasLP then rem
    else if rem ≤ 1 then 0
    else rem - 1
  | .fvar _ ty .. =>
    if !e.hasLP then rem
    else if rem ≤ 1 then 0
    else hasSmallLiveLPU ty (rem - 1)
  | .app f a .. =>
    if !e.hasLP then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveLPU f (rem - 1)
      if rem == 0 then 0 else hasSmallLiveLPU a rem
  | .lam ty body _ .. | .forallE ty body _ .. =>
    if !e.hasLP then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveLPU ty (rem - 1)
      if rem == 0 then 0 else hasSmallLiveLPU body rem
  | .letE ty val body _ =>
    if !e.hasLP then rem
    else if rem ≤ 1 then 0
    else
      let rem := hasSmallLiveLPU ty (rem - 1)
      if rem == 0 then 0 else
      let rem := hasSmallLiveLPU val rem
      if rem == 0 then 0 else hasSmallLiveLPU body rem
  | .proj _ _ sub .. =>
    if !e.hasLP then rem
    else if rem ≤ 1 then 0
    else hasSmallLiveLPU sub (rem - 1)
  | _ => rem

private theorem liftLooseBVars_zero : ∀ (c : Nat) (e : Expr md), Expr.liftLooseBVars 0 c e = e
  | c, .bvar i => by simp [Expr.liftLooseBVars]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app a b => by simp [Expr.liftLooseBVars, liftLooseBVars_zero c a, liftLooseBVars_zero c b]
  | c, .lam ty b m => by
    simp [Expr.liftLooseBVars, liftLooseBVars_zero c ty, liftLooseBVars_zero (c + 1) b]
  | c, .forallE ty b m => by
    simp [Expr.liftLooseBVars, liftLooseBVars_zero c ty, liftLooseBVars_zero (c + 1) b]
  | c, .letE ty v b l => by
    simp [Expr.liftLooseBVars, liftLooseBVars_zero c ty, liftLooseBVars_zero c v,
      liftLooseBVars_zero (c + 1) b]
  | c, .proj _ _ s => by simp [Expr.liftLooseBVars, liftLooseBVars_zero c s]

/-! ### `instantiate1LiftC` (task #214, P4)

The capture-avoiding substitution `Expr.instantiate1Lift` — the one
substitution on the direct install's executed path that once had no
memoised twin at all: `structProjBodies` runs it once per field over
the constructor telescope, turning a DAG-shared field type into an
unshared tree each time.  The twin is the section's walk, with the
`bvarB` cutoff (a node bounded at or below the cursor is returned
unchanged).  `instantiate1LiftC_spec`
(`IxCK/Kernel/Verify/Cached/OpsC.lean`) reads it as
`Expr.instantiate1Lift`. -/

/-- The plain descent of `instantiate1LiftC`: the reference
`instantiate1LiftXP` carries its own proof against. -/
def instantiate1LiftP (v : Expr md) (e : Expr md) (d : Nat) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. =>
    if i = d then Expr.liftLooseBVars d 0 v else if i > d then Expr.mkBvar (i - 1) else e
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (instantiate1LiftP v f d) (instantiate1LiftP v a d)
  | .lam ty body m .. =>
    mkLam (instantiate1LiftP v ty d) (instantiate1LiftP v body (d + 1)) m
  | .forallE ty body m .. =>
    mkForallE (instantiate1LiftP v ty d) (instantiate1LiftP v body (d + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (instantiate1LiftP v ty d) (instantiate1LiftP v val d)
      (instantiate1LiftP v body (d + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiate1LiftP v sub d)

theorem instantiate1LiftP_cut {v e : Expr md} {d : Nat} (h : e.bvarB ≤ d) :
    instantiate1LiftP v e d = e := by
  rw [instantiate1LiftP.eq_def]; simp [h]

private theorem instantiate1LiftP_app (v f a : Expr md) (d : Nat) :
    instantiate1LiftP v (.app f a) d =
      mkApp (instantiate1LiftP v f d) (instantiate1LiftP v a d) := by
  rw [instantiate1LiftP.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1LiftP_cut (by rw [bvarB_eq]; omega),
      instantiate1LiftP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1LiftP_lam (v ty b : Expr md) (m : BinderMeta) (d : Nat) :
    instantiate1LiftP v (.lam ty b m) d =
      mkLam (instantiate1LiftP v ty d) (instantiate1LiftP v b (d + 1)) m := by
  rw [instantiate1LiftP.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1LiftP_cut (by rw [bvarB_eq]; omega),
      instantiate1LiftP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1LiftP_forallE (v ty b : Expr md) (m : BinderMeta) (d : Nat) :
    instantiate1LiftP v (.forallE ty b m) d =
      mkForallE (instantiate1LiftP v ty d) (instantiate1LiftP v b (d + 1)) m := by
  rw [instantiate1LiftP.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1LiftP_cut (by rw [bvarB_eq]; omega),
      instantiate1LiftP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1LiftP_letE (v ty val b : Expr md) (l : LetMeta) (d : Nat) :
    instantiate1LiftP v (.letE ty val b l) d =
      mkLetE (instantiate1LiftP v ty d) (instantiate1LiftP v val d)
        (instantiate1LiftP v b (d + 1)) l := by
  rw [instantiate1LiftP.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1LiftP_cut (by rw [bvarB_eq]; omega),
      instantiate1LiftP_cut (by rw [bvarB_eq]; omega),
      instantiate1LiftP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1LiftP_proj (v sub : Expr md) (sn : Key md) (i d : Nat) :
    instantiate1LiftP v (.proj sn i sub) d = mkProj sn i (instantiate1LiftP v sub d) := by
  rw [instantiate1LiftP.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1LiftP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

/-- Non-compound child of `instantiate1LiftXP`: returns `e` by reference without
reading `e.data` on atoms, handles `.bvar` inline without pair allocation. -/
@[inline] def leafLiftP (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hc : isCompound e = false) : { r : Expr md // r = instantiate1LiftP v e d } :=
  match h : e with
  | .bvar i =>
    if hi : i < d then
      ⟨e, by subst h; exact (instantiate1LiftP_cut (by simp [bvarB_eq, bvarBound]; omega)).symm⟩
    else
      ⟨if i = d then Expr.liftLooseBVars d 0 v else Expr.mkBvar (i - 1), by
        subst h
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
        rw [instantiate1LiftP]; simp only [hcut, ↓reduceIte]
        by_cases hid : i = d
        · simp [hid]
        · have hgt : i > d := by omega
          simp [hid, hgt]⟩
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (instantiate1LiftP_cut (by simp [bvarB_eq, bvarBound])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- The child step of `instantiate1LiftXP`: leaves return without reading `e.data`,
compound nodes use unboxed `bvarLeDec`, `withExcl`, and flat memo. -/
@[inline] def enterLiftP (v : @& (Expr md)) (e : @& (Expr md)) (d : Nat)
    (memo : MemoXP (instantiate1LiftP v))
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (instantiate1LiftP v) e d)) :
    Squash (ResXP (instantiate1LiftP v) e d) :=
  if hc : isCompound e then
    @dite _ (e.bvarB ≤ d) (bvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (instantiate1LiftP_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e d fun _ => rec hcut)
  else
    Squash.mk (leafLiftP v e d (Bool.eq_false_iff.mpr hc), memo)

/-- The walk of `instantiate1LiftC`. -/
@[specialize md] def instantiate1LiftXP (v : @& (Expr md)) (memo : MemoXP (instantiate1LiftP v)) (e : @& (Expr md))
    (d : Nat) (hcut : ¬ e.bvarB ≤ d) : Squash (ResXP (instantiate1LiftP v) e d) :=
  match e with
  | .app f a =>
    enterLiftP v f d memo (instantiate1LiftXP v memo f d) |>.lift fun (⟨f', hf⟩, memo) =>
    enterLiftP v a d memo (instantiate1LiftXP v memo a d) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [instantiate1LiftP_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    enterLiftP v ty d memo (instantiate1LiftXP v memo ty d) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLiftP v body (d + 1) memo (instantiate1LiftXP v memo body (d + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [instantiate1LiftP_lam, ht, hb]⟩, memo)
  | .forallE ty body m =>
    enterLiftP v ty d memo (instantiate1LiftXP v memo ty d) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLiftP v body (d + 1) memo (instantiate1LiftXP v memo body (d + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [instantiate1LiftP_forallE, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterLiftP v ty d memo (instantiate1LiftXP v memo ty d) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLiftP v val d memo (instantiate1LiftXP v memo val d) |>.lift fun (⟨v', hv⟩, memo) =>
    enterLiftP v body (d + 1) memo (instantiate1LiftXP v memo body (d + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [instantiate1LiftP_letE, ht, hv, hb]⟩, memo)
  | .proj sn i sub =>
    enterLiftP v sub d memo (instantiate1LiftXP v memo sub d) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [instantiate1LiftP_proj, hs]⟩, memo)
  | .bvar i => Squash.mk (leafLiftP v (.bvar i) d rfl, memo)
  | .fvar idx ty => Squash.mk (leafLiftP v (.fvar idx ty) d rfl, memo)
  | .sort u => Squash.mk (leafLiftP v (.sort u) d rfl, memo)
  | .const n us => Squash.mk (leafLiftP v (.const n us) d rfl, memo)
  | .lit l => Squash.mk (leafLiftP v (.lit l) d rfl, memo)

/-- 1-switch unboxed zero-memo/zero-`Prod` direct descent for `instantiate1LiftC`. -/
@[specialize md] def instantiate1LiftDirectU (v : @& Expr md) (e : @& Expr md)
    (d : UInt64) : Expr md :=
  match e with
  | .bvar i =>
    if d == 0 then
      if i == 0 then v else Expr.mkBvar (i - 1)
    else
      let dNat := d.toNat
      if i < dNat then e else if i = dNat then Expr.liftLooseBVars dNat 0 v else Expr.mkBvar (i - 1)
  | .app f a =>
    if bvarOfData e.data ≤ d then e
    else mkApp (instantiate1LiftDirectU v f d) (instantiate1LiftDirectU v a d)
  | .lam ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkLam (instantiate1LiftDirectU v ty d) (instantiate1LiftDirectU v body (d + 1)) m
  | .forallE ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkForallE (instantiate1LiftDirectU v ty d) (instantiate1LiftDirectU v body (d + 1)) m
  | .letE ty val body lmeta =>
    if bvarOfData e.data ≤ d then e
    else mkLetE (instantiate1LiftDirectU v ty d) (instantiate1LiftDirectU v val d)
                (instantiate1LiftDirectU v body (d + 1)) lmeta
  | .proj sn i sub =>
    if bvarOfData e.data ≤ d then e
    else mkProj sn i (instantiate1LiftDirectU v sub d)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e

private theorem instantiate1LiftDirectU_eq (v : Expr md) :
    ∀ (e : Expr md) (d : UInt64) (rem : UInt32),
      hasSmallLiveBVarU e d rem ≠ 0 → d.toNat + rem.toNat < 32767 →
      instantiate1LiftDirectU v e d = instantiate1LiftP v e d.toNat := by
  intro e
  induction e with
  | bvar i =>
    intro d rem _ _
    rw [instantiate1LiftDirectU, instantiate1LiftP.eq_def]
    by_cases hd0 : d == 0
    · have hdn : d.toNat = 0 := by
        have hdeq : d = 0 := beq_iff_eq.mp hd0
        subst hdeq; rfl
      simp only [hd0, ↓reduceIte, hdn]
      have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
      simp only [hcut, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; simp [liftLooseBVars_zero]
      · have hgt : i > 0 := by omega
        simp [hi0, hgt]
    · simp only [hd0]
      by_cases hlt : i < d.toNat
      · have hcut : (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp [hlt, hcut]
      · have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp only [hlt, hcut, ↓reduceIte]
        by_cases hid : i = d.toNat
        · simp [hid]
        · have hgt : i > d.toNat := by omega
          simp [hid, hgt]
  | app f a ihf iha =>
    intro d rem hsmall hd
    rw [instantiate1LiftDirectU]
    split
    · rename_i hle
      exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have hf_ne : hasSmallLiveBVarU f d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have hf_beq : (hasSmallLiveBVarU f d (rem - 1) == 0) = false := beq_false_of_ne hf_ne
        simp only [hf_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have hf_le := hasSmallLiveBVarU_le f d (rem - 1)
        rw [instantiate1LiftP_app, ihf d (rem - 1) hf_ne (by omega),
          iha d (hasSmallLiveBVarU f d (rem - 1)) hsmall (by omega)]
  | lam ty body m iht ihb =>
    intro d rem hsmall hd
    rw [instantiate1LiftDirectU]
    split
    · rename_i hle
      exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
        simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
        have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
        rw [instantiate1LiftP_lam, iht d (rem - 1) ht_ne (by omega),
          ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hsmall (by omega), hd1]
  | forallE ty body m iht ihb =>
    intro d rem hsmall hd
    rw [instantiate1LiftDirectU]
    split
    · rename_i hle
      exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
        simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
        have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
        rw [instantiate1LiftP_forallE, iht d (rem - 1) ht_ne (by omega),
          ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hsmall (by omega), hd1]
  | letE ty val body lmeta iht ihv ihb =>
    intro d rem hsmall hd
    rw [instantiate1LiftDirectU]
    split
    · rename_i hle
      exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
        simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
        have hv_ne : hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) ≠ 0 :=
          fun h0 => by simp [h0] at hsmall
        have hv_beq : (hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) == 0) = false :=
          beq_false_of_ne hv_ne
        simp only [hv_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have hv_le := hasSmallLiveBVarU_le val d (hasSmallLiveBVarU ty d (rem - 1))
        have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
        rw [instantiate1LiftP_letE, iht d (rem - 1) ht_ne (by omega),
          ihv d _ hv_ne (by omega), ihb (d + 1) _ hsmall (by omega), hd1]
  | proj sn i sub ih =>
    intro d rem hsmall hd
    rw [instantiate1LiftDirectU]
    split
    · rename_i hle
      exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        rw [instantiate1LiftP_proj, ih d (rem - 1) hsmall (by omega)]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d rem _ _
    rw [instantiate1LiftDirectU]
    exact (instantiate1LiftP_cut (by simp [bvarB_eq, bvarBound])).symm

@[noinline] def instantiate1LiftDispatch (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ =>
    if i = d then Expr.liftLooseBVars d 0 v else Expr.mkBvar (i - 1)
  | e, hcut =>
    if d < 32700 then
      let dU := UInt64.ofNat d
      if hasSmallLiveBVarU e dU smallWalkBudget != 0 then
        instantiate1LiftDirectU v e dU
      else
        resTerm (instantiate1LiftXP v none e d hcut)
    else
      resTerm (instantiate1LiftXP v none e d hcut)

theorem instantiate1LiftDispatch_eq (v e : Expr md) (d : Nat) (hcut : ¬ e.bvarB ≤ d) :
    instantiate1LiftDispatch v e d hcut = instantiate1LiftP v e d := by
  cases e with
  | bvar i =>
    have hge : d ≤ i := by rw [bvarB_eq, bvarBound] at hcut; omega
    simp only [instantiate1LiftDispatch, instantiate1LiftP, hcut, ↓reduceIte]
    by_cases hid : i = d
    · simp [hid]
    · have hgt : i > d := by omega
      simp [hid, hgt]
  | _ =>
    dsimp only [instantiate1LiftDispatch]
    split
    · rename_i hd
      have hdu : (UInt64.ofNat d).toNat = d := by
        simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      have hbud : smallWalkBudget.toNat = 16 := by decide
      split
      · rename_i hsmall
        simp only [bne_iff_ne] at hsmall
        have h := instantiate1LiftDirectU_eq v _ (UInt64.ofNat d) smallWalkBudget hsmall (by omega)
        rwa [hdu] at h
      · exact resTerm_eq _
    · exact resTerm_eq _

/-- The cached `Expr.instantiate1Lift`: unboxed cutoff, single-pass budgeted
fast path, else flat-memoized DAG walk. -/
@[inline] def instantiate1LiftC (e : @& (Expr md)) (v : @& Expr md) (d : Nat := 0) : Expr md :=
  @dite _ (e.bvarB ≤ d) (bvarLeDec e d) (fun _ => e) fun hcut =>
  resTerm (M := Unit) (Squash.mk (⟨instantiate1LiftDispatch v e d hcut,
    instantiate1LiftDispatch_eq v e d hcut⟩, ()))

/-- The plain descent of `instantiate1C`: the reference the walk is
verified against (`instantiate1P_spec`, `Verify/Cached/OpsC.lean`, is
the equation to `Expr.instantiate1`). -/
def instantiate1P (v : Expr md) (e : Expr md) (d : Nat) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. => if i = d then v else if i > d then Expr.mkBvar (i - 1) else e
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (instantiate1P v f d) (instantiate1P v a d)
  | .lam ty body m .. => mkLam (instantiate1P v ty d) (instantiate1P v body (d + 1)) m
  | .forallE ty body m .. =>
    mkForallE (instantiate1P v ty d) (instantiate1P v body (d + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (instantiate1P v ty d) (instantiate1P v val d) (instantiate1P v body (d + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiate1P v sub d)

theorem instantiate1P_cut {v e : Expr md} {d : Nat} (h : e.bvarB ≤ d) :
    instantiate1P v e d = e := by
  rw [instantiate1P.eq_def]; simp [h]

private theorem instantiate1P_app (v f a : Expr md) (d : Nat) :
    instantiate1P v (.app f a) d = mkApp (instantiate1P v f d) (instantiate1P v a d) := by
  rw [instantiate1P.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1P_cut (by rw [bvarB_eq]; omega),
      instantiate1P_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1P_lam (v ty b : Expr md) (m : BinderMeta) (d : Nat) :
    instantiate1P v (.lam ty b m) d =
      mkLam (instantiate1P v ty d) (instantiate1P v b (d + 1)) m := by
  rw [instantiate1P.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1P_cut (by rw [bvarB_eq]; omega),
      instantiate1P_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1P_forallE (v ty b : Expr md) (m : BinderMeta) (d : Nat) :
    instantiate1P v (.forallE ty b m) d =
      mkForallE (instantiate1P v ty d) (instantiate1P v b (d + 1)) m := by
  rw [instantiate1P.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1P_cut (by rw [bvarB_eq]; omega),
      instantiate1P_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1P_letE (v ty val b : Expr md) (l : LetMeta) (d : Nat) :
    instantiate1P v (.letE ty val b l) d =
      mkLetE (instantiate1P v ty d) (instantiate1P v val d) (instantiate1P v b (d + 1)) l := by
  rw [instantiate1P.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1P_cut (by rw [bvarB_eq]; omega),
      instantiate1P_cut (by rw [bvarB_eq]; omega),
      instantiate1P_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiate1P_proj (v sub : Expr md) (sn : Key md) (i d : Nat) :
    instantiate1P v (.proj sn i sub) d = mkProj sn i (instantiate1P v sub d) := by
  rw [instantiate1P.eq_def]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiate1P_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

/-- Non-compound child of `instantiate1XP`: returns `e` by reference without
reading `e.data` on atoms, handles `.bvar` inline without pair allocation. -/
@[inline] def leaf1P (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hc : isCompound e = false) : { r : Expr md // r = instantiate1P v e d } :=
  match h : e with
  | .bvar i =>
    if hi : i < d then
      ⟨e, by subst h; exact (instantiate1P_cut (by simp [bvarB_eq, bvarBound]; omega)).symm⟩
    else
      ⟨if i = d then v else Expr.mkBvar (i - 1), by
        subst h
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
        rw [instantiate1P]; simp only [hcut, ↓reduceIte]
        by_cases hid : i = d
        · simp [hid]
        · have hgt : i > d := by omega
          simp [hid, hgt]⟩
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (instantiate1P_cut (by simp [bvarB_eq, bvarBound])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- The child step of `instantiate1XP`: leaves return without reading `e.data`,
compound nodes use unboxed `bvarLeDec`, `withExcl`, and flat memo. -/
@[inline] def enter1P (v : @& (Expr md)) (e : @& (Expr md)) (d : Nat) (memo : MemoXP (instantiate1P v))
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (instantiate1P v) e d)) :
    Squash (ResXP (instantiate1P v) e d) :=
  if hc : isCompound e then
    @dite _ (e.bvarB ≤ d) (bvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (instantiate1P_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e d fun _ => rec hcut)
  else
    Squash.mk (leaf1P v e d (Bool.eq_false_iff.mpr hc), memo)

/-- The walk of `instantiate1C` (the node is past the cutoff: the
wrapper and `enter1P` test it). -/
@[specialize md] def instantiate1XP (v : @& (Expr md)) (memo : MemoXP (instantiate1P v)) (e : @& (Expr md)) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Squash (ResXP (instantiate1P v) e d) :=
  match e with
  | .app f a =>
    enter1P v f d memo (instantiate1XP v memo f d) |>.lift fun (⟨f', hf⟩, memo) =>
    enter1P v a d memo (instantiate1XP v memo a d) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [instantiate1P_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    enter1P v ty d memo (instantiate1XP v memo ty d) |>.lift fun (⟨ty', ht⟩, memo) =>
    enter1P v body (d + 1) memo (instantiate1XP v memo body (d + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [instantiate1P_lam, ht, hb]⟩, memo)
  | .forallE ty body m =>
    enter1P v ty d memo (instantiate1XP v memo ty d) |>.lift fun (⟨ty', ht⟩, memo) =>
    enter1P v body (d + 1) memo (instantiate1XP v memo body (d + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [instantiate1P_forallE, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enter1P v ty d memo (instantiate1XP v memo ty d) |>.lift fun (⟨ty', ht⟩, memo) =>
    enter1P v val d memo (instantiate1XP v memo val d) |>.lift fun (⟨v', hv⟩, memo) =>
    enter1P v body (d + 1) memo (instantiate1XP v memo body (d + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [instantiate1P_letE, ht, hv, hb]⟩, memo)
  | .proj sn i sub =>
    enter1P v sub d memo (instantiate1XP v memo sub d) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [instantiate1P_proj, hs]⟩, memo)
  | .bvar i => Squash.mk (leaf1P v (.bvar i) d rfl, memo)
  | .fvar idx ty => Squash.mk (leaf1P v (.fvar idx ty) d rfl, memo)
  | .sort u => Squash.mk (leaf1P v (.sort u) d rfl, memo)
  | .const n us => Squash.mk (leaf1P v (.const n us) d rfl, memo)
  | .lit l => Squash.mk (leaf1P v (.lit l) d rfl, memo)

/-- 1-switch unboxed zero-memo/zero-`Prod` direct descent for `instantiate1C`. -/
@[specialize md] def instantiate1DirectU (v : @& Expr md) (e : @& Expr md)
    (d : UInt64) : Expr md :=
  match e with
  | .bvar i =>
    if d == 0 then
      if i == 0 then v else Expr.mkBvar (i - 1)
    else
      let dNat := d.toNat
      if i < dNat then e else if i = dNat then v else Expr.mkBvar (i - 1)
  | .app f a =>
    if bvarOfData e.data ≤ d then e
    else mkApp (instantiate1DirectU v f d) (instantiate1DirectU v a d)
  | .lam ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkLam (instantiate1DirectU v ty d) (instantiate1DirectU v body (d + 1)) m
  | .forallE ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkForallE (instantiate1DirectU v ty d) (instantiate1DirectU v body (d + 1)) m
  | .letE ty val body lmeta =>
    if bvarOfData e.data ≤ d then e
    else mkLetE (instantiate1DirectU v ty d) (instantiate1DirectU v val d)
                (instantiate1DirectU v body (d + 1)) lmeta
  | .proj sn i sub =>
    if bvarOfData e.data ≤ d then e
    else mkProj sn i (instantiate1DirectU v sub d)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e

private theorem instantiate1DirectU_eq (v : Expr md) :
    ∀ (e : Expr md) (d : UInt64) (rem : UInt32),
      hasSmallLiveBVarU e d rem ≠ 0 → d.toNat + rem.toNat < 32767 →
      instantiate1DirectU v e d = instantiate1P v e d.toNat := by
  intro e
  induction e with
  | bvar i =>
    intro d rem _ _
    rw [instantiate1DirectU, instantiate1P.eq_def]
    by_cases hd0 : d == 0
    · have hdn : d.toNat = 0 := by
        have hdeq : d = 0 := beq_iff_eq.mp hd0
        subst hdeq; rfl
      simp only [hd0, ↓reduceIte, hdn]
      have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
      simp only [hcut, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hgt : i > 0 := by omega
        simp [hi0, hgt]
    · simp only [hd0]
      by_cases hlt : i < d.toNat
      · have hcut : (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp [hlt, hcut]
      · have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp only [hlt, hcut, ↓reduceIte]
        by_cases hid : i = d.toNat
        · simp [hid]
        · have hgt : i > d.toNat := by omega
          simp [hid, hgt]
  | app f a ihf iha =>
    intro d rem hsmall hd
    rw [instantiate1DirectU]
    split
    · rename_i hle
      exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have hf_ne : hasSmallLiveBVarU f d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have hf_beq : (hasSmallLiveBVarU f d (rem - 1) == 0) = false := beq_false_of_ne hf_ne
        simp only [hf_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have hf_le := hasSmallLiveBVarU_le f d (rem - 1)
        rw [instantiate1P_app, ihf d (rem - 1) hf_ne (by omega),
          iha d (hasSmallLiveBVarU f d (rem - 1)) hsmall (by omega)]
  | lam ty body m iht ihb =>
    intro d rem hsmall hd
    rw [instantiate1DirectU]
    split
    · rename_i hle
      exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
        simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
        have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
        rw [instantiate1P_lam, iht d (rem - 1) ht_ne (by omega),
          ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hsmall (by omega), hd1]
  | forallE ty body m iht ihb =>
    intro d rem hsmall hd
    rw [instantiate1DirectU]
    split
    · rename_i hle
      exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
        simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
        have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
        rw [instantiate1P_forallE, iht d (rem - 1) ht_ne (by omega),
          ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hsmall (by omega), hd1]
  | letE ty val body lmeta iht ihv ihb =>
    intro d rem hsmall hd
    rw [instantiate1DirectU]
    split
    · rename_i hle
      exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
        have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
        simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
        have hv_ne : hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) ≠ 0 :=
          fun h0 => by simp [h0] at hsmall
        have hv_beq : (hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) == 0) = false :=
          beq_false_of_ne hv_ne
        simp only [hv_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
        have hv_le := hasSmallLiveBVarU_le val d (hasSmallLiveBVarU ty d (rem - 1))
        have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
        rw [instantiate1P_letE, iht d (rem - 1) ht_ne (by omega),
          ihv d _ hv_ne (by omega), ihb (d + 1) _ hsmall (by omega), hd1]
  | proj sn i sub ih =>
    intro d rem hsmall hd
    rw [instantiate1DirectU]
    split
    · rename_i hle
      exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
    · rename_i hgt
      rw [hasSmallLiveBVarU] at hsmall
      simp only [hgt, ↓reduceIte] at hsmall
      by_cases hr1 : rem ≤ 1
      · simp [hr1] at hsmall
      · simp only [hr1, ↓reduceIte] at hsmall
        have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
        rw [instantiate1P_proj, ih d (rem - 1) hsmall (by omega)]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d rem _ _
    rw [instantiate1DirectU]
    exact (instantiate1P_cut (by simp [bvarB_eq, bvarBound])).symm

@[noinline] def instantiate1Dispatch (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ => if i = d then v else Expr.mkBvar (i - 1)
  | e, hcut =>
    if d < 32700 then
      let dU := UInt64.ofNat d
      if hasSmallLiveBVarU e dU smallWalkBudget != 0 then
        instantiate1DirectU v e dU
      else
        resTerm (instantiate1XP v none e d hcut)
    else
      resTerm (instantiate1XP v none e d hcut)

theorem instantiate1Dispatch_eq (v e : Expr md) (d : Nat) (hcut : ¬ e.bvarB ≤ d) :
    instantiate1Dispatch v e d hcut = instantiate1P v e d := by
  cases e with
  | bvar i =>
    have hge : d ≤ i := by rw [bvarB_eq, bvarBound] at hcut; omega
    simp only [instantiate1Dispatch, instantiate1P, hcut, ↓reduceIte]
    by_cases hid : i = d
    · simp [hid]
    · have hgt : i > d := by omega
      simp [hid, hgt]
  | _ =>
    dsimp only [instantiate1Dispatch]
    split
    · rename_i hd
      have hdu : (UInt64.ofNat d).toNat = d := by
        simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      have hbud : smallWalkBudget.toNat = 16 := by decide
      split
      · rename_i hsmall
        simp only [bne_iff_ne] at hsmall
        have h := instantiate1DirectU_eq v _ (UInt64.ofNat d) smallWalkBudget hsmall (by omega)
        rwa [hdu] at h
      · exact resTerm_eq _
    · exact resTerm_eq _

/-- The cached `Expr.instantiate1`: unboxed cutoff, single-pass budgeted
fast path, else flat-memoized DAG walk. -/
@[inline] def instantiate1C (e : @& (Expr md)) (v : @& Expr md) (d : Nat := 0) : Expr md :=
  @dite _ (e.bvarB ≤ d) (bvarLeDec e d) (fun _ => e) fun hcut =>
  resTerm (M := Unit) (Squash.mk (⟨instantiate1Dispatch v e d hcut,
    instantiate1Dispatch_eq v e d hcut⟩, ()))

/-- The plain descent of `instantiateListC`: the reference
`instantiateListXP` carries its own proof against. -/
def instantiateListP (vs : Array (Expr md)) (e : Expr md) (k : Nat) (d : Nat) : Expr md :=
  if k = 0 then e
  else if e.bvarB ≤ d then e
  else
    match e with
    | .bvar i .. =>
      if i < d then e
      else if _h : i - d < k then
        if h : i - d < vs.size then
          let w := vs[i - d]
          if i - d = 0 || w.bvarB ≤ d then w
          else instantiateListP vs w (i - d) d
        else e
      else Expr.mkBvar (i - k)
    | .fvar .. | .sort .. | .const .. | .lit .. => e
    | .app f a .. => mkApp (instantiateListP vs f k d) (instantiateListP vs a k d)
    | .lam ty body m .. => mkLam (instantiateListP vs ty k d) (instantiateListP vs body k (d + 1)) m
    | .forallE ty body m .. =>
      mkForallE (instantiateListP vs ty k d) (instantiateListP vs body k (d + 1)) m
    | .letE ty val body lmeta =>
      mkLetE (instantiateListP vs ty k d) (instantiateListP vs val k d) (instantiateListP vs body k (d + 1)) lmeta
    | .proj sn i sub .. => mkProj sn i (instantiateListP vs sub k d)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

theorem instantiateListP_cut {vs : Array (Expr md)} {e : Expr md} {k d : Nat} (h : e.bvarB ≤ d) :
    instantiateListP vs e k d = e := by
  rw [instantiateListP.eq_def]; simp [h]

/-- The type of the re-entry of `leafListP` (see `reentListP`): the walk at a
shorter live prefix `j` under a fresh memo, as a bare term. -/
abbrev ReentListP (vs : Array (Expr md)) (k d : Nat) : Type :=
  (j : Nat) → j < k → (w : Expr md) → ¬ j = 0 → ¬ w.bvarB ≤ d →
    { r : Expr md // r = instantiateListP vs w j d }

private theorem instantiateListP_app (vs : Array (Expr md)) (f a : Expr md) (k d : Nat) (hk : ¬ k = 0) :
    instantiateListP vs (.app f a) k d =
      mkApp (instantiateListP vs f k d) (instantiateListP vs a k d) := by
  rw [instantiateListP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateListP_cut (by rw [bvarB_eq]; omega),
      instantiateListP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateListP_lam (vs : Array (Expr md)) (ty b : Expr md) (m : BinderMeta)
    (k d : Nat) (hk : ¬ k = 0) :
    instantiateListP vs (.lam ty b m) k d =
      mkLam (instantiateListP vs ty k d) (instantiateListP vs b k (d + 1)) m := by
  rw [instantiateListP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateListP_cut (by rw [bvarB_eq]; omega),
      instantiateListP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateListP_forallE (vs : Array (Expr md)) (ty b : Expr md) (m : BinderMeta)
    (k d : Nat) (hk : ¬ k = 0) :
    instantiateListP vs (.forallE ty b m) k d =
      mkForallE (instantiateListP vs ty k d) (instantiateListP vs b k (d + 1)) m := by
  rw [instantiateListP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateListP_cut (by rw [bvarB_eq]; omega),
      instantiateListP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateListP_letE (vs : Array (Expr md)) (ty val b : Expr md) (l : LetMeta)
    (k d : Nat) (hk : ¬ k = 0) :
    instantiateListP vs (.letE ty val b l) k d =
      mkLetE (instantiateListP vs ty k d) (instantiateListP vs val k d)
        (instantiateListP vs b k (d + 1)) l := by
  rw [instantiateListP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateListP_cut (by rw [bvarB_eq]; omega),
      instantiateListP_cut (by rw [bvarB_eq]; omega),
      instantiateListP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateListP_proj (vs : Array (Expr md)) (sub : Expr md) (sn : Key md)
    (i k d : Nat) (hk : ¬ k = 0) :
    instantiateListP vs (.proj sn i sub) k d = mkProj sn i (instantiateListP vs sub k d) := by
  rw [instantiateListP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateListP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

/-- Non-compound node of bulk instantiation: returns `e` by reference without
reading `e.data` on atoms, handles `.bvar` inline using `bvarLeDec`. -/
@[inline] def leafListP (vs : @& Array (Expr md)) (k : Nat) (e : @& (Expr md)) (d : Nat)
    (hk : ¬ k = 0) (reent : ReentListP vs k d) (hc : isCompound e = false) :
    { r : Expr md // r = instantiateListP vs e k d } :=
  match h : e with
  | .bvar i =>
    if hi : i < d then
      ⟨e, by subst h; exact (instantiateListP_cut (by simp [bvarB_eq, bvarBound]; omega)).symm⟩
    else if hlt : i - d < k then
      if hv : i - d < vs.size then
        let w := vs[i - d]
        if hz : i - d = 0 then
          ⟨w, by
            subst h
            have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
            rw [instantiateListP.eq_def]; simp only [hk, hcut, hi, hlt, hv, w, ↓reduceIte, ↓reduceDIte]; simp [hz]⟩
        else
          @dite _ (w.bvarB ≤ d) (bvarLeDec w d)
            (fun hw => ⟨w, by
              subst h
              have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
              rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt, hv, w, hw]⟩)
            (fun hw =>
              match reent (i - d) hlt w hz hw with
              | ⟨r, hr⟩ => ⟨r, by
                subst h
                have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
                rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt, hv, w, hz, hw, hr]⟩)
      else
        ⟨e, by
          subst h
          have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
          rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt, hv]⟩
    else
      ⟨Expr.mkBvar (i - k), by
        subst h
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
        rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt]⟩
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (instantiateListP_cut (by simp [bvarB_eq, bvarBound])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- Child step of `instantiateListXP`: leaves skip `e.data`, compound nodes use `bvarLeDec`. -/
@[inline] def enterListP (vs : @& Array (Expr md)) (e : @& (Expr md)) (k d : Nat) (hk : ¬ k = 0)
    (memo : MemoXP (fun e d => instantiateListP vs e k d))
    (reent : ReentListP vs k d)
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (fun e d => instantiateListP vs e k d) e d)) :
    Squash (ResXP (fun e d => instantiateListP vs e k d) e d) :=
  if hc : isCompound e then
    @dite _ (e.bvarB ≤ d) (bvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (instantiateListP_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e d fun _ => rec hcut)
  else
    Squash.mk (leafListP vs k e d hk reent (Bool.eq_false_iff.mpr hc), memo)

mutual

/-- The re-entry of `leafListP`: the walk at the shorter live prefix `j`
under a fresh memo, which is dropped. -/
@[specialize md] def reentListP (vs : @& Array (Expr md)) (k d : Nat) (j : Nat) (_hj : j < k)
    (w : @& (Expr md)) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) :
    { r : Expr md // r = instantiateListP vs w j d } :=
  ⟨resTerm (instantiateListXP vs j none w d h0 hw), resTerm_eq _⟩
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- The walk of the bulk instantiation. -/
@[specialize md] def instantiateListXP (vs : @& Array (Expr md)) (k : Nat)
    (memo : MemoXP (fun e d => instantiateListP vs e k d))
    (e : @& (Expr md)) (d : Nat) (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXP (fun e d => instantiateListP vs e k d) e d) :=
  match e with
  | .app f a .. =>
    enterListP vs f k d hk memo (reentListP vs k d) (instantiateListXP vs k memo f d hk) |>.lift fun (⟨f', hf⟩, memo) =>
    enterListP vs a k d hk memo (reentListP vs k d) (instantiateListXP vs k memo a d hk) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by dsimp only; rw [instantiateListP_app _ _ _ _ _ hk, hf, ha]⟩, memo)
  | .lam ty body m .. =>
    enterListP vs ty k d hk memo (reentListP vs k d) (instantiateListXP vs k memo ty d hk) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterListP vs body k (d + 1) hk memo (reentListP vs k (d + 1)) (instantiateListXP vs k memo body (d + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by dsimp only; rw [instantiateListP_lam _ _ _ _ _ _ hk, ht, hb]⟩, memo)
  | .forallE ty body m .. =>
    enterListP vs ty k d hk memo (reentListP vs k d) (instantiateListXP vs k memo ty d hk) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterListP vs body k (d + 1) hk memo (reentListP vs k (d + 1)) (instantiateListXP vs k memo body (d + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by dsimp only; rw [instantiateListP_forallE _ _ _ _ _ _ hk, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterListP vs ty k d hk memo (reentListP vs k d) (instantiateListXP vs k memo ty d hk) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterListP vs val k d hk memo (reentListP vs k d) (instantiateListXP vs k memo val d hk) |>.lift fun (⟨v', hv⟩, memo) =>
    enterListP vs body k (d + 1) hk memo (reentListP vs k (d + 1)) (instantiateListXP vs k memo body (d + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by dsimp only; rw [instantiateListP_letE _ _ _ _ _ _ _ hk, ht, hv, hb]⟩, memo)
  | .proj sn i sub .. =>
    enterListP vs sub k d hk memo (reentListP vs k d) (instantiateListXP vs k memo sub d hk) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by dsimp only; rw [instantiateListP_proj _ _ _ _ _ _ hk, hs]⟩, memo)
  | .bvar i => Squash.mk (leafListP vs k (.bvar i) d hk (reentListP vs k d) rfl, memo)
  | .fvar idx ty => Squash.mk (leafListP vs k (.fvar idx ty) d hk (reentListP vs k d) rfl, memo)
  | .sort u => Squash.mk (leafListP vs k (.sort u) d hk (reentListP vs k d) rfl, memo)
  | .const n us => Squash.mk (leafListP vs k (.const n us) d hk (reentListP vs k d) rfl, memo)
  | .lit l => Squash.mk (leafListP vs k (.lit l) d hk (reentListP vs k d) rfl, memo)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

mutual

/-- Zero-alloc bounded re-entry for `instantiateListC` at shorter live prefix `j < k`. -/
@[noinline, specialize md] def reentListFast (vs : @& Array (Expr md)) (k : Nat) (d : Nat)
    (j : Nat) (_hj : j < k) (w : @& Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) : Expr md :=
  if d < 32700 then
    let dU := UInt64.ofNat d
    if hasSmallLiveBVarU w dU smallWalkBudget != 0 then
      instantiateListDirectU vs j w dU h0
    else
      resTerm (instantiateListXP vs j none w d h0 hw)
  else
    resTerm (instantiateListXP vs j none w d h0 hw)
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- 1-switch unboxed zero-memo/zero-`Prod` direct descent for `instantiateListC`. -/
@[specialize md] def instantiateListDirectU (vs : @& Array (Expr md)) (k : Nat)
    (e : @& Expr md) (d : UInt64) (hk : ¬ k = 0) : Expr md :=
  match e with
  | .bvar i =>
    if d == 0 then
      if hlt : i < k then
        if hv : i < vs.size then
          let w := vs[i]
          if hz : i = 0 then w
          else
            @dite _ (w.bvarB ≤ 0) (bvarLeDec w 0)
              (fun _ => w)
              (fun hw => reentListFast vs k 0 i hlt w hz hw)
        else e
      else Expr.mkBvar (i - k)
    else
      let dNat := d.toNat
      if i < dNat then e
      else if hlt : i - dNat < k then
        if hv : i - dNat < vs.size then
          let w := vs[i - dNat]
          if hz : i - dNat = 0 then w
          else
            @dite _ (w.bvarB ≤ dNat) (bvarLeDec w dNat)
              (fun _ => w)
              (fun hw => reentListFast vs k dNat (i - dNat) hlt w hz hw)
        else e
      else Expr.mkBvar (i - k)
  | .app f a =>
    if bvarOfData e.data ≤ d then e
    else mkApp (instantiateListDirectU vs k f d hk) (instantiateListDirectU vs k a d hk)
  | .lam ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkLam (instantiateListDirectU vs k ty d hk) (instantiateListDirectU vs k body (d + 1) hk) m
  | .forallE ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkForallE (instantiateListDirectU vs k ty d hk)
                   (instantiateListDirectU vs k body (d + 1) hk) m
  | .letE ty val body lmeta =>
    if bvarOfData e.data ≤ d then e
    else mkLetE (instantiateListDirectU vs k ty d hk) (instantiateListDirectU vs k val d hk)
                (instantiateListDirectU vs k body (d + 1) hk) lmeta
  | .proj sn i sub =>
    if bvarOfData e.data ≤ d then e
    else mkProj sn i (instantiateListDirectU vs k sub d hk)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

private theorem instantiateListDirectU_eq (vs : Array (Expr md)) :
    ∀ (k : Nat) (e : Expr md) (d : UInt64) (rem : UInt32) (hk : ¬ k = 0),
      hasSmallLiveBVarU e d rem ≠ 0 → d.toNat + rem.toNat < 32767 →
      instantiateListDirectU vs k e d hk = instantiateListP vs e k d.toNat := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hreent : ∀ (d : Nat) (j : Nat) (hj : j < k) (w : Expr md) (h0 : ¬ j = 0)
        (hw : ¬ w.bvarB ≤ d),
        reentListFast vs k d j hj w h0 hw = instantiateListP vs w j d := by
      intro d j hj w h0 hw
      rw [reentListFast.eq_def]
      split
      · rename_i hd
        have hdu : (UInt64.ofNat d).toNat = d := by
          simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
        have hbud : smallWalkBudget.toNat = 16 := by decide
        dsimp only; split
        · rename_i hsmall
          simp only [bne_iff_ne] at hsmall
          have h := ihk j hj w (UInt64.ofNat d) smallWalkBudget h0 hsmall (by omega)
          rwa [hdu] at h
        · exact resTerm_eq _
      · exact resTerm_eq _
    intro e
    induction e with
    | bvar i =>
      intro d rem hk _ _
      rw [instantiateListDirectU.eq_def, instantiateListP.eq_def]; dsimp only
      by_cases hd0 : d == 0
      · have hdn : d.toNat = 0 := by
          have hdeq : d = 0 := beq_iff_eq.mp hd0
          subst hdeq; rfl
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
        simp only [hd0, ↓reduceIte, hdn, hk, hcut, Nat.not_lt_zero, Nat.sub_zero]
        split
        · rename_i hlt
          split
          · rename_i hv
            split
            · rename_i hz; simp [hz]
            · rename_i hz
              split
              · rename_i hw; simp [hw]
              · rename_i hw
                simp only [hz, hw, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact hreent 0 i hlt _ hz hw
          · rfl
        · rfl
      · simp only [hd0, Bool.false_eq_true, ↓reduceIte, hk]
        by_cases hlt : i < d.toNat
        · have hcut : (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
          simp [hlt, hcut]
        · have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
          simp only [hlt, hcut, ↓reduceIte]
          split
          · rename_i hlt'
            split
            · rename_i hv
              split
              · rename_i hz; simp [hz]
              · rename_i hz
                split
                · rename_i hw; simp [hw]
                · rename_i hw
                  simp only [hz, hw, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  exact hreent d.toNat (i - d.toNat) hlt' _ hz hw
            · rfl
          · rfl
    | app f a ihf iha =>
      intro d rem hk hsmall hd
      rw [instantiateListDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have hf_ne : hasSmallLiveBVarU f d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have hf_beq : (hasSmallLiveBVarU f d (rem - 1) == 0) = false := beq_false_of_ne hf_ne
          simp only [hf_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have hf_le := hasSmallLiveBVarU_le f d (rem - 1)
          rw [instantiateListP_app vs f a k d.toNat hk, ihf d (rem - 1) hk hf_ne (by omega),
            iha d (hasSmallLiveBVarU f d (rem - 1)) hk hsmall (by omega)]
    | lam ty body m iht ihb =>
      intro d rem hk hsmall hd
      rw [instantiateListDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
          simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
          have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
          rw [instantiateListP_lam vs ty body m k d.toNat hk, iht d (rem - 1) hk ht_ne (by omega),
            ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hk hsmall (by omega), hd1]
    | forallE ty body m iht ihb =>
      intro d rem hk hsmall hd
      rw [instantiateListDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
          simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
          have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
          rw [instantiateListP_forallE vs ty body m k d.toNat hk, iht d (rem - 1) hk ht_ne (by omega),
            ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hk hsmall (by omega), hd1]
    | letE ty val body lmeta iht ihv ihb =>
      intro d rem hk hsmall hd
      rw [instantiateListDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
          simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
          have hv_ne : hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) ≠ 0 :=
            fun h0 => by simp [h0] at hsmall
          have hv_beq : (hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) == 0) = false :=
            beq_false_of_ne hv_ne
          simp only [hv_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have hv_le := hasSmallLiveBVarU_le val d (hasSmallLiveBVarU ty d (rem - 1))
          have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
          rw [instantiateListP_letE vs ty val body lmeta k d.toNat hk,
            iht d (rem - 1) hk ht_ne (by omega),
            ihv d _ hk hv_ne (by omega), ihb (d + 1) _ hk hsmall (by omega), hd1]
    | proj sn i sub ih =>
      intro d rem hk hsmall hd
      rw [instantiateListDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          rw [instantiateListP_proj vs sub sn i k d.toNat hk, ih d (rem - 1) hk hsmall (by omega)]
    | fvar _ _ | sort _ | const _ _ | lit _ =>
      intro d rem hk _ _
      rw [instantiateListDirectU.eq_def]; dsimp only
      exact (instantiateListP_cut (by simp [bvarB_eq, bvarBound])).symm

@[noinline] def instantiateListDispatch (vs : @& Array (Expr md)) (k : Nat)
    (e : @& Expr md) (d : Nat) (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  if d < 32700 then
    let dU := UInt64.ofNat d
    if hasSmallLiveBVarU e dU smallWalkBudget != 0 then
      instantiateListDirectU vs k e dU hk
    else
      resTerm (instantiateListXP vs k none e d hk hcut)
  else
    resTerm (instantiateListXP vs k none e d hk hcut)

theorem instantiateListDispatch_eq (vs : Array (Expr md)) (k : Nat) (e : Expr md) (d : Nat)
    (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) :
    instantiateListDispatch vs k e d hk hcut = instantiateListP vs e k d := by
  unfold instantiateListDispatch
  split
  · rename_i hd
    have hdu : (UInt64.ofNat d).toNat = d := by
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    have hbud : smallWalkBudget.toNat = 16 := by decide
    dsimp only; split
    · rename_i hsmall
      simp only [bne_iff_ne] at hsmall
      have h := instantiateListDirectU_eq vs k e (UInt64.ofNat d) smallWalkBudget hk hsmall (by omega)
      rwa [hdu] at h
    · exact resTerm_eq _
  · exact resTerm_eq _

/-- The cached `Expr.instantiateList` (bulk): unboxed cutoff, single-pass budgeted
fast path, else flat-memoized DAG walk. -/
@[specialize md] def instantiateListC (e : @& (Expr md)) (vs : List (Expr md)) (d : Nat := 0) : Expr md :=
  match vs with
  | [] => e
  | v :: vs' =>
    let a := (v :: vs').toArray
    @dite _ (e.bvarB ≤ d) (bvarLeDec e d) (fun _ => e) fun hcut =>
    resTerm (M := Unit) (Squash.mk (⟨instantiateListDispatch a a.size e d (by simp [a]) hcut,
      instantiateListDispatch_eq a a.size e d (by simp [a]) hcut⟩, ()))

/-- The plain descent of `instantiateRevRange` (as `instantiateListP` on
the reversed prefix `vs[:n]`): the reference of `instantiateRevXP`. -/
def instantiateRevP (vs : Array (Expr md)) (n : Nat) (e : Expr md) (k : Nat) (d : Nat) : Expr md :=
  if k = 0 then e
  else if e.bvarB ≤ d then e
  else
    match e with
    | .bvar i .. =>
      if i < d then e
      else if _h : i - d < k then
        if h : i - d < n ∧ n ≤ vs.size then
          let w := vs[n - 1 - (i - d)]'(by omega)
          if i - d = 0 || w.bvarB ≤ d then w
          else instantiateRevP vs n w (i - d) d
        else e
      else Expr.mkBvar (i - k)
    | .fvar .. | .sort .. | .const .. | .lit .. => e
    | .app f a .. => mkApp (instantiateRevP vs n f k d) (instantiateRevP vs n a k d)
    | .lam ty body m .. => mkLam (instantiateRevP vs n ty k d) (instantiateRevP vs n body k (d + 1)) m
    | .forallE ty body m .. =>
      mkForallE (instantiateRevP vs n ty k d) (instantiateRevP vs n body k (d + 1)) m
    | .letE ty val body lmeta =>
      mkLetE (instantiateRevP vs n ty k d) (instantiateRevP vs n val k d) (instantiateRevP vs n body k (d + 1)) lmeta
    | .proj sn i sub .. => mkProj sn i (instantiateRevP vs n sub k d)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

theorem instantiateRevP_cut {vs : Array (Expr md)} {n : Nat} {e : Expr md} {k d : Nat} (h : e.bvarB ≤ d) :
    instantiateRevP vs n e k d = e := by
  rw [instantiateRevP.eq_def]; simp [h]

private theorem instantiateRevP_app (vs : Array (Expr md)) (n : Nat) (f a : Expr md)
    (k d : Nat) (hk : ¬ k = 0) :
    instantiateRevP vs n (.app f a) k d =
      mkApp (instantiateRevP vs n f k d) (instantiateRevP vs n a k d) := by
  rw [instantiateRevP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateRevP_cut (by rw [bvarB_eq]; omega),
      instantiateRevP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateRevP_lam (vs : Array (Expr md)) (n : Nat) (ty b : Expr md)
    (m : BinderMeta) (k d : Nat) (hk : ¬ k = 0) :
    instantiateRevP vs n (.lam ty b m) k d =
      mkLam (instantiateRevP vs n ty k d) (instantiateRevP vs n b k (d + 1)) m := by
  rw [instantiateRevP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateRevP_cut (by rw [bvarB_eq]; omega),
      instantiateRevP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateRevP_forallE (vs : Array (Expr md)) (n : Nat) (ty b : Expr md)
    (m : BinderMeta) (k d : Nat) (hk : ¬ k = 0) :
    instantiateRevP vs n (.forallE ty b m) k d =
      mkForallE (instantiateRevP vs n ty k d) (instantiateRevP vs n b k (d + 1)) m := by
  rw [instantiateRevP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateRevP_cut (by rw [bvarB_eq]; omega),
      instantiateRevP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateRevP_letE (vs : Array (Expr md)) (n : Nat) (ty val b : Expr md)
    (l : LetMeta) (k d : Nat) (hk : ¬ k = 0) :
    instantiateRevP vs n (.letE ty val b l) k d =
      mkLetE (instantiateRevP vs n ty k d) (instantiateRevP vs n val k d)
        (instantiateRevP vs n b k (d + 1)) l := by
  rw [instantiateRevP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateRevP_cut (by rw [bvarB_eq]; omega),
      instantiateRevP_cut (by rw [bvarB_eq]; omega),
      instantiateRevP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

private theorem instantiateRevP_proj (vs : Array (Expr md)) (n : Nat) (sub : Expr md)
    (sn : Key md) (i k d : Nat) (hk : ¬ k = 0) :
    instantiateRevP vs n (.proj sn i sub) k d = mkProj sn i (instantiateRevP vs n sub k d) := by
  rw [instantiateRevP.eq_def]; simp only [hk, ↓reduceIte]; split
  · rename_i hcut; rw [bvarB_eq, bvarBound] at hcut
    rw [instantiateRevP_cut (by rw [bvarB_eq]; omega)]; rfl
  · rfl

/-- The type of the re-entry of `leafRevP` (see `reentRevP`): the walk at a
shorter live prefix `j` under a fresh memo, as a bare term. -/
abbrev ReentRevP (vs : Array (Expr md)) (n k d : Nat) : Type :=
  (j : Nat) → j < k → (w : Expr md) → ¬ j = 0 → ¬ w.bvarB ≤ d →
    { r : Expr md // r = instantiateRevP vs n w j d }

/-- Non-compound node of reversed bulk instantiation: returns `e` by reference
without reading `e.data` on atoms, handles `.bvar` inline with `bvarLeDec`. -/
@[inline] def leafRevP (vs : @& Array (Expr md)) (n k : Nat) (e : @& (Expr md)) (d : Nat)
    (hk : ¬ k = 0) (hn : n ≤ vs.size) (reent : ReentRevP vs n k d)
    (hc : isCompound e = false) :
    { r : Expr md // r = instantiateRevP vs n e k d } :=
  match h : e with
  | .bvar i =>
    if hi : i < d then
      ⟨e, by subst h; exact (instantiateRevP_cut (by simp [bvarB_eq, bvarBound]; omega)).symm⟩
    else if hlt : i - d < k then
      if hn' : i - d < n then
        let w := vs[n - 1 - (i - d)]'(by omega)
        if hz : i - d = 0 then
          ⟨w, by
            subst h
            have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
            rw [instantiateRevP.eq_def]; simp only [hk, hcut, hi, hlt, hn', hn, and_self, w, ↓reduceIte, ↓reduceDIte]; simp [hz]⟩
        else
          @dite _ (w.bvarB ≤ d) (bvarLeDec w d)
            (fun hw => ⟨w, by
              subst h
              have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
              rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt, hn', hn, w, hw]⟩)
            (fun hw =>
              match reent (i - d) hlt w hz hw with
              | ⟨r, hr⟩ => ⟨r, by
                subst h
                have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
                rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt, hn', hn, w, hz, hw, hr]⟩)
      else
        ⟨e, by
          subst h
          have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
          rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt, hn']⟩
    else
      ⟨Expr.mkBvar (i - k), by
        subst h
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d := by simp [bvarB_eq, bvarBound]; omega
        rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt]⟩
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (instantiateRevP_cut (by simp [bvarB_eq, bvarBound])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- Child step of `instantiateRevXP`: leaves skip `e.data`, compound nodes use `bvarLeDec`. -/
@[inline] def enterRevP (vs : @& Array (Expr md)) (n : Nat) (e : @& (Expr md)) (k d : Nat)
    (hk : ¬ k = 0) (hn : n ≤ vs.size)
    (memo : MemoXP (fun e d => instantiateRevP vs n e k d))
    (reent : ReentRevP vs n k d)
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (fun e d => instantiateRevP vs n e k d) e d)) :
    Squash (ResXP (fun e d => instantiateRevP vs n e k d) e d) :=
  if hc : isCompound e then
    @dite _ (e.bvarB ≤ d) (bvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (instantiateRevP_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e d fun _ => rec hcut)
  else
    Squash.mk (leafRevP vs n k e d hk hn reent (Bool.eq_false_iff.mpr hc), memo)

mutual

/-- The re-entry of `leafRevP`: the walk at the shorter live prefix `j`
under a fresh memo, which is dropped. -/
@[specialize md] def reentRevP (vs : @& Array (Expr md)) (n k d : Nat) (hn : n ≤ vs.size)
    (j : Nat) (_hj : j < k) (w : @& (Expr md)) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) :
    { r : Expr md // r = instantiateRevP vs n w j d } :=
  ⟨resTerm (instantiateRevXP vs n j none w d h0 hn hw), resTerm_eq _⟩
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- The walk of the bulk instantiation on a reversed array slice `vs[:n]`. -/
@[specialize md] def instantiateRevXP (vs : @& Array (Expr md)) (n k : Nat)
    (memo : MemoXP (fun e d => instantiateRevP vs n e k d))
    (e : @& (Expr md)) (d : Nat) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXP (fun e d => instantiateRevP vs n e k d) e d) :=
  match e with
  | .app f a .. =>
    enterRevP vs n f k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo f d hk hn) |>.lift fun (⟨f', hf⟩, memo) =>
    enterRevP vs n a k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo a d hk hn) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by dsimp only; rw [instantiateRevP_app _ _ _ _ _ _ hk, hf, ha]⟩, memo)
  | .lam ty body m .. =>
    enterRevP vs n ty k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo ty d hk hn) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterRevP vs n body k (d + 1) hk hn memo (reentRevP vs n k (d + 1) hn) (instantiateRevXP vs n k memo body (d + 1) hk hn) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by dsimp only; rw [instantiateRevP_lam _ _ _ _ _ _ _ hk, ht, hb]⟩, memo)
  | .forallE ty body m .. =>
    enterRevP vs n ty k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo ty d hk hn) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterRevP vs n body k (d + 1) hk hn memo (reentRevP vs n k (d + 1) hn) (instantiateRevXP vs n k memo body (d + 1) hk hn) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by dsimp only; rw [instantiateRevP_forallE _ _ _ _ _ _ _ hk, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterRevP vs n ty k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo ty d hk hn) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterRevP vs n val k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo val d hk hn) |>.lift fun (⟨v', hv⟩, memo) =>
    enterRevP vs n body k (d + 1) hk hn memo (reentRevP vs n k (d + 1) hn) (instantiateRevXP vs n k memo body (d + 1) hk hn) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by dsimp only; rw [instantiateRevP_letE _ _ _ _ _ _ _ _ hk, ht, hv, hb]⟩, memo)
  | .proj sn i sub .. =>
    enterRevP vs n sub k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo sub d hk hn) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by dsimp only; rw [instantiateRevP_proj _ _ _ _ _ _ _ hk, hs]⟩, memo)
  | .bvar i => Squash.mk (leafRevP vs n k (.bvar i) d hk hn (reentRevP vs n k d hn) rfl, memo)
  | .fvar idx ty => Squash.mk (leafRevP vs n k (.fvar idx ty) d hk hn (reentRevP vs n k d hn) rfl, memo)
  | .sort u => Squash.mk (leafRevP vs n k (.sort u) d hk hn (reentRevP vs n k d hn) rfl, memo)
  | .const c us => Squash.mk (leafRevP vs n k (.const c us) d hk hn (reentRevP vs n k d hn) rfl, memo)
  | .lit l => Squash.mk (leafRevP vs n k (.lit l) d hk hn (reentRevP vs n k d hn) rfl, memo)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

mutual

/-- Zero-alloc bounded re-entry for `instantiateRevRange` at shorter live prefix `j < k`. -/
@[noinline, specialize md] def reentRevFast (vs : @& Array (Expr md)) (n k d : Nat) (hn : n ≤ vs.size)
    (j : Nat) (_hj : j < k) (w : @& Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) : Expr md :=
  if d < 32700 then
    let dU := UInt64.ofNat d
    if hasSmallLiveBVarU w dU smallWalkBudget != 0 then
      instantiateRevDirectU vs n j w dU h0 hn
    else
      resTerm (instantiateRevXP vs n j none w d h0 hn hw)
  else
    resTerm (instantiateRevXP vs n j none w d h0 hn hw)
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- 1-switch unboxed zero-memo/zero-`Prod` direct descent for `instantiateRevRange`. -/
@[specialize md] def instantiateRevDirectU (vs : @& Array (Expr md)) (n k : Nat)
    (e : @& Expr md) (d : UInt64) (hk : ¬ k = 0) (hn : n ≤ vs.size) : Expr md :=
  match e with
  | .bvar i =>
    if d == 0 then
      if hlt : i < k then
        if hn' : i < n then
          let w := vs[n - 1 - i]'(by omega)
          if hz : i = 0 then w
          else
            @dite _ (w.bvarB ≤ 0) (bvarLeDec w 0)
              (fun _ => w)
              (fun hw => reentRevFast vs n k 0 hn i hlt w hz hw)
        else e
      else Expr.mkBvar (i - k)
    else
      let dNat := d.toNat
      if i < dNat then e
      else if hlt : i - dNat < k then
        if hn' : i - dNat < n then
          let w := vs[n - 1 - (i - dNat)]'(by omega)
          if hz : i - dNat = 0 then w
          else
            @dite _ (w.bvarB ≤ dNat) (bvarLeDec w dNat)
              (fun _ => w)
              (fun hw => reentRevFast vs n k dNat hn (i - dNat) hlt w hz hw)
        else e
      else Expr.mkBvar (i - k)
  | .app f a =>
    if bvarOfData e.data ≤ d then e
    else mkApp (instantiateRevDirectU vs n k f d hk hn) (instantiateRevDirectU vs n k a d hk hn)
  | .lam ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkLam (instantiateRevDirectU vs n k ty d hk hn)
               (instantiateRevDirectU vs n k body (d + 1) hk hn) m
  | .forallE ty body m =>
    if bvarOfData e.data ≤ d then e
    else mkForallE (instantiateRevDirectU vs n k ty d hk hn)
                   (instantiateRevDirectU vs n k body (d + 1) hk hn) m
  | .letE ty val body lmeta =>
    if bvarOfData e.data ≤ d then e
    else mkLetE (instantiateRevDirectU vs n k ty d hk hn) (instantiateRevDirectU vs n k val d hk hn)
                (instantiateRevDirectU vs n k body (d + 1) hk hn) lmeta
  | .proj sn i sub =>
    if bvarOfData e.data ≤ d then e
    else mkProj sn i (instantiateRevDirectU vs n k sub d hk hn)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

private theorem instantiateRevDirectU_eq (vs : Array (Expr md)) (n : Nat) (hn : n ≤ vs.size) :
    ∀ (k : Nat) (e : Expr md) (d : UInt64) (rem : UInt32) (hk : ¬ k = 0),
      hasSmallLiveBVarU e d rem ≠ 0 → d.toNat + rem.toNat < 32767 →
      instantiateRevDirectU vs n k e d hk hn = instantiateRevP vs n e k d.toNat := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hreent : ∀ (d : Nat) (j : Nat) (hj : j < k) (w : Expr md) (h0 : ¬ j = 0)
        (hw : ¬ w.bvarB ≤ d),
        reentRevFast vs n k d hn j hj w h0 hw = instantiateRevP vs n w j d := by
      intro d j hj w h0 hw
      rw [reentRevFast.eq_def]
      split
      · rename_i hd
        have hdu : (UInt64.ofNat d).toNat = d := by
          simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
        have hbud : smallWalkBudget.toNat = 16 := by decide
        dsimp only; split
        · rename_i hsmall
          simp only [bne_iff_ne] at hsmall
          have h := ihk j hj w (UInt64.ofNat d) smallWalkBudget h0 hsmall (by omega)
          rwa [hdu] at h
        · exact resTerm_eq _
      · exact resTerm_eq _
    intro e
    induction e with
    | bvar i =>
      intro d rem hk _ _
      rw [instantiateRevDirectU.eq_def, instantiateRevP.eq_def]; dsimp only
      by_cases hd0 : d == 0
      · have hdn : d.toNat = 0 := by
          have hdeq : d = 0 := beq_iff_eq.mp hd0
          subst hdeq; rfl
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
        simp only [hd0, ↓reduceIte, hdn, hk, hcut, Nat.not_lt_zero, Nat.sub_zero]
        split
        · rename_i hlt
          split
          · rename_i hn'
            simp only [hn', hn, and_self, ↓reduceDIte]
            split
            · rename_i hz; simp [hz]
            · rename_i hz
              split
              · rename_i hw; simp [hw]
              · rename_i hw
                simp only [hz, hw, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact hreent 0 i hlt _ hz hw
          · rename_i hn'
            have : ¬ (i < n ∧ n ≤ vs.size) := fun h => hn' h.1
            simp [this]
        · rfl
      · simp only [hd0, Bool.false_eq_true, ↓reduceIte, hk]
        by_cases hlt : i < d.toNat
        · have hcut : (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
          simp [hlt, hcut]
        · have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
          simp only [hlt, hcut, ↓reduceIte]
          split
          · rename_i hlt'
            split
            · rename_i hn'
              simp only [hn', hn, and_self, ↓reduceDIte]
              split
              · rename_i hz; simp [hz]
              · rename_i hz
                split
                · rename_i hw; simp [hw]
                · rename_i hw
                  simp only [hz, hw, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  exact hreent d.toNat (i - d.toNat) hlt' _ hz hw
            · rename_i hn'
              have : ¬ (i - d.toNat < n ∧ n ≤ vs.size) := fun h => hn' h.1
              simp [this]
          · rfl
    | app f a ihf iha =>
      intro d rem hk hsmall hd
      rw [instantiateRevDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have hf_ne : hasSmallLiveBVarU f d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have hf_beq : (hasSmallLiveBVarU f d (rem - 1) == 0) = false := beq_false_of_ne hf_ne
          simp only [hf_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have hf_le := hasSmallLiveBVarU_le f d (rem - 1)
          rw [instantiateRevP_app vs n f a k d.toNat hk, ihf d (rem - 1) hk hf_ne (by omega),
            iha d (hasSmallLiveBVarU f d (rem - 1)) hk hsmall (by omega)]
    | lam ty body m iht ihb =>
      intro d rem hk hsmall hd
      rw [instantiateRevDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
          simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
          have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
          rw [instantiateRevP_lam vs n ty body m k d.toNat hk, iht d (rem - 1) hk ht_ne (by omega),
            ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hk hsmall (by omega), hd1]
    | forallE ty body m iht ihb =>
      intro d rem hk hsmall hd
      rw [instantiateRevDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
          simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
          have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
          rw [instantiateRevP_forallE vs n ty body m k d.toNat hk, iht d (rem - 1) hk ht_ne (by omega),
            ihb (d + 1) (hasSmallLiveBVarU ty d (rem - 1)) hk hsmall (by omega), hd1]
    | letE ty val body lmeta iht ihv ihb =>
      intro d rem hk hsmall hd
      rw [instantiateRevDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          have ht_ne : hasSmallLiveBVarU ty d (rem - 1) ≠ 0 := fun h0 => by simp [h0] at hsmall
          have ht_beq : (hasSmallLiveBVarU ty d (rem - 1) == 0) = false := beq_false_of_ne ht_ne
          simp only [ht_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have ht_le := hasSmallLiveBVarU_le ty d (rem - 1)
          have hv_ne : hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) ≠ 0 :=
            fun h0 => by simp [h0] at hsmall
          have hv_beq : (hasSmallLiveBVarU val d (hasSmallLiveBVarU ty d (rem - 1)) == 0) = false :=
            beq_false_of_ne hv_ne
          simp only [hv_beq, Bool.false_eq_true, ↓reduceIte] at hsmall
          have hv_le := hasSmallLiveBVarU_le val d (hasSmallLiveBVarU ty d (rem - 1))
          have hd1 : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
          rw [instantiateRevP_letE vs n ty val body lmeta k d.toNat hk,
            iht d (rem - 1) hk ht_ne (by omega),
            ihv d _ hk hv_ne (by omega), ihb (d + 1) _ hk hsmall (by omega), hd1]
    | proj sn i sub ih =>
      intro d rem hk hsmall hd
      rw [instantiateRevDirectU.eq_def]; dsimp only
      split
      · rename_i hle
        exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le (by omega) hle)).symm
      · rename_i hgt
        rw [hasSmallLiveBVarU] at hsmall
        simp only [hgt, ↓reduceIte] at hsmall
        by_cases hr1 : rem ≤ 1
        · simp [hr1] at hsmall
        · simp only [hr1, ↓reduceIte] at hsmall
          have ⟨hsub, hge2⟩ := uint32_sub_one_le_of_not_le_one hr1
          rw [instantiateRevP_proj vs n sub sn i k d.toNat hk, ih d (rem - 1) hk hsmall (by omega)]
    | fvar _ _ | sort _ | const _ _ | lit _ =>
      intro d rem hk _ _
      rw [instantiateRevDirectU.eq_def]; dsimp only
      exact (instantiateRevP_cut (by simp [bvarB_eq, bvarBound])).symm

private theorem reentRevFast_eq (vs : Array (Expr md)) (n k d : Nat) (hn : n ≤ vs.size)
    (j : Nat) (hj : j < k) (w : Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) :
    reentRevFast vs n k d hn j hj w h0 hw = instantiateRevP vs n w j d := by
  rw [reentRevFast.eq_def]
  split
  · rename_i hd
    have hdu : (UInt64.ofNat d).toNat = d := by
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    have hbud : smallWalkBudget.toNat = 16 := by decide
    dsimp only; split
    · rename_i hsmall
      simp only [bne_iff_ne] at hsmall
      have h := instantiateRevDirectU_eq vs n hn j w (UInt64.ofNat d) smallWalkBudget h0 hsmall (by omega)
      rwa [hdu] at h
    · exact resTerm_eq _
  · exact resTerm_eq _

/-- Inline `.bvar` + zero-alloc `hasSmallLiveBVarU` dispatch for `instantiateRevRange`:
handles bare `.bvar j` in a handful of instructions, checks `< 16` live compound nodes
with zero allocation before calling 1-switch unboxed `instantiateRevDirectU`, and falls
back to flat-memoized `instantiateRevXP` on large terms/DAGs. -/
@[noinline] def instantiateRevDispatch (vs : @& Array (Expr md)) (n k : Nat)
    (e : @& Expr md) (d : Nat) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hkn : k ≤ n)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ =>
    if hlt : i - d < k then
      let w := vs[n - 1 - (i - d)]'(by omega)
      if hz : i - d = 0 then w
      else
        @dite _ (w.bvarB ≤ d) (bvarLeDec w d)
          (fun _ => w)
          (fun hw => reentRevFast vs n k d hn (i - d) hlt w hz hw)
    else Expr.mkBvar (i - k)
  | e, hcut =>
    if d < 32700 then
      let dU := UInt64.ofNat d
      if hasSmallLiveBVarU e dU smallWalkBudget != 0 then
        instantiateRevDirectU vs n k e dU hk hn
      else
        resTerm (instantiateRevXP vs n k none e d hk hn hcut)
    else
      resTerm (instantiateRevXP vs n k none e d hk hn hcut)

theorem instantiateRevDispatch_eq (vs : Array (Expr md)) (n k : Nat)
    (e : Expr md) (d : Nat) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hkn : k ≤ n)
    (hcut : ¬ e.bvarB ≤ d) :
    instantiateRevDispatch vs n k e d hk hn hkn hcut = instantiateRevP vs n e k d := by
  cases e with
  | bvar i =>
    have hi : ¬ i < d := by rw [bvarB_eq, bvarBound] at hcut; omega
    rw [instantiateRevDispatch, instantiateRevP.eq_def]
    simp only [hk, hcut, hi, ↓reduceIte]
    split
    · rename_i hlt
      have hn' : i - d < n := Nat.lt_of_lt_of_le hlt hkn
      simp only [hn', hn, and_self, ↓reduceDIte]
      split
      · rename_i hz; simp [hz]
      · rename_i hz
        split
        · rename_i hw; simp [hw]
        · rename_i hw
          simp only [hz, hw, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact reentRevFast_eq vs n k d hn _ hlt _ hz hw
    · rfl
  | _ =>
    dsimp only [instantiateRevDispatch]
    split
    · rename_i hd
      have hdu : (UInt64.ofNat d).toNat = d := by
        simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      have hbud : smallWalkBudget.toNat = 16 := by decide
      split
      · rename_i hsmall
        simp only [bne_iff_ne] at hsmall
        have h := instantiateRevDirectU_eq vs n hn k _ (UInt64.ofNat d) smallWalkBudget hk hsmall (by omega)
        rwa [hdu] at h
      · exact resTerm_eq _
    · exact resTerm_eq _

/-- Bulk instantiation from the range `vs[s:n]` of an array, read from its end:
bound variable `j` below `n - s` becomes `vs[n - 1 - j]`, matching official's
`instantiate(e, n - s, vs.data() + s)` with zero intermediate array/list
allocation (task #583). `n` is clamped to `vs.size`, so `instantiateRevRange_spec`
needs no hypothesis. -/
@[inline] def instantiateRevRange (e : @& (Expr md)) (vs : @& Array (Expr md))
    (s n : Nat) (d : Nat := 0) : Expr md :=
  let n := min n vs.size
  if hk : n - s = 0 then e
  else @dite _ (e.bvarB ≤ d) (bvarLeDec e d) (fun _ => e) fun hcut =>
  resTerm (M := Unit) (Squash.mk
    (⟨instantiateRevDispatch vs n (n - s) e d hk (Nat.min_le_right ..) (Nat.sub_le ..) hcut,
      instantiateRevDispatch_eq vs n (n - s) e d hk (Nat.min_le_right ..) (Nat.sub_le ..) hcut⟩,
      ()))

/-- Bulk instantiation on a reversed accumulator array: the whole array's range. -/
@[inline] def instantiateRev (e : @& (Expr md)) (vs : @& Array (Expr md)) (d : Nat := 0) : Expr md :=
  instantiateRevRange e vs 0 vs.size d

/-! ## Abstraction -/

/-- The plain descent of `abstract1C`: the reference of
`abstract1XP`. -/
def abstract1P (d : Nat) (e : Expr md) (k : Nat) : Expr md :=
  if e.fvarB ≤ d then e else
  match e with
  | .fvar idx .. => if idx = d then Expr.mkBvar k else e
  | .bvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (abstract1P d f k) (abstract1P d a k)
  | .lam ty body m .. => mkLam (abstract1P d ty k) (abstract1P d body (k + 1)) m
  | .forallE ty body m .. => mkForallE (abstract1P d ty k) (abstract1P d body (k + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (abstract1P d ty k) (abstract1P d val k) (abstract1P d body (k + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (abstract1P d sub k)

theorem abstract1P_cut {d : Nat} {e : Expr md} {k : Nat} (h : e.fvarB ≤ d) :
    abstract1P d e k = e := by
  rw [abstract1P.eq_def]; simp [h]

private theorem abstract1P_app (d : Nat) (f a : Expr md) (k : Nat) :
    abstract1P d (.app f a) k = mkApp (abstract1P d f k) (abstract1P d a k) := by
  rw [abstract1P.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstract1P_cut (by rw [fvarB_eq]; omega),
      abstract1P_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstract1P_lam (d : Nat) (ty b : Expr md) (m : BinderMeta) (k : Nat) :
    abstract1P d (.lam ty b m) k = mkLam (abstract1P d ty k) (abstract1P d b (k + 1)) m := by
  rw [abstract1P.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstract1P_cut (by rw [fvarB_eq]; omega),
      abstract1P_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstract1P_forallE (d : Nat) (ty b : Expr md) (m : BinderMeta) (k : Nat) :
    abstract1P d (.forallE ty b m) k =
      mkForallE (abstract1P d ty k) (abstract1P d b (k + 1)) m := by
  rw [abstract1P.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstract1P_cut (by rw [fvarB_eq]; omega),
      abstract1P_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstract1P_letE (d : Nat) (ty val b : Expr md) (l : LetMeta) (k : Nat) :
    abstract1P d (.letE ty val b l) k =
      mkLetE (abstract1P d ty k) (abstract1P d val k) (abstract1P d b (k + 1)) l := by
  rw [abstract1P.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstract1P_cut (by rw [fvarB_eq]; omega),
      abstract1P_cut (by rw [fvarB_eq]; omega),
      abstract1P_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstract1P_proj (d : Nat) (sub : Expr md) (sn : Key md) (i k : Nat) :
    abstract1P d (.proj sn i sub) k = mkProj sn i (abstract1P d sub k) := by
  rw [abstract1P.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstract1P_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

@[inline] def leafAbs1P (d : Nat) (e : @& Expr md) (k : Nat) (hc : isCompound e = false) :
    { r : Expr md // r = abstract1P d e k } :=
  match h : e with
  | .fvar idx ty =>
    if hid : idx = d then
      ⟨Expr.mkBvar k, by
        subst h
        have hcut : ¬ (Expr.fvar (md := md) idx ty).fvarB ≤ d := by simp [fvarB_eq, fvarRange]; omega
        rw [abstract1P, ite_eq_right hcut, ite_eq_left hid]⟩
    else
      ⟨e, by
        subst h
        rw [abstract1P]; split
        · rfl
        · rfl⟩
  | .bvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (abstract1P_cut (by simp [fvarB_eq, fvarRange])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- Child step of `abstract1XP`: leaves skip `e.data`, compound nodes use `fvarLeDec`. -/
@[inline] def enterAbs1P (d : Nat) (e : @& (Expr md)) (k : Nat) (memo : (MemoXP (md := md)) (abstract1P d))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXP (abstract1P d) e k)) :
    Squash (ResXP (abstract1P d) e k) :=
  if hc : isCompound e then
    @dite _ (e.fvarB ≤ d) (fvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (abstract1P_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e k fun _ => rec hcut)
  else
    Squash.mk (leafAbs1P d e k (Bool.eq_false_iff.mpr hc), memo)

/-- The walk of `abstract1C`. -/
@[specialize md] def abstract1XP (d : Nat) (memo : (MemoXP (md := md)) (abstract1P d)) (e : @& (Expr md)) (k : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXP (abstract1P d) e k) :=
  match e with
  | .app f a .. =>
    enterAbs1P d f k memo (abstract1XP d memo f k) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbs1P d a k memo (abstract1XP d memo a k) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstract1P_app, hf, ha]⟩, memo)
  | .lam ty body m .. =>
    enterAbs1P d ty k memo (abstract1XP d memo ty k) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d body (k + 1) memo (abstract1XP d memo body (k + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [abstract1P_lam, ht, hb]⟩, memo)
  | .forallE ty body m .. =>
    enterAbs1P d ty k memo (abstract1XP d memo ty k) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d body (k + 1) memo (abstract1XP d memo body (k + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [abstract1P_forallE, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterAbs1P d ty k memo (abstract1XP d memo ty k) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d val k memo (abstract1XP d memo val k) |>.lift fun (⟨v', hv⟩, memo) =>
    enterAbs1P d body (k + 1) memo (abstract1XP d memo body (k + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstract1P_letE, ht, hv, hb]⟩, memo)
  | .proj sn i sub .. =>
    enterAbs1P d sub k memo (abstract1XP d memo sub k) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstract1P_proj, hs]⟩, memo)
  | .fvar idx ty => Squash.mk (leafAbs1P d (.fvar idx ty) k rfl, memo)
  | .bvar i => Squash.mk (leafAbs1P d (.bvar i) k rfl, memo)
  | .sort u => Squash.mk (leafAbs1P d (.sort u) k rfl, memo)
  | .const n us => Squash.mk (leafAbs1P d (.const n us) k rfl, memo)
  | .lit l => Squash.mk (leafAbs1P d (.lit l) k rfl, memo)

/-- 1-switch unboxed zero-memo/zero-`Prod` direct descent for `abstract1C`. -/
@[specialize md] def abstract1DirectU (d : Nat) (dU : UInt64) (e : @& Expr md) (k : Nat) : Expr md :=
  match e with
  | .fvar idx .. => if idx = d then Expr.mkBvar k else e
  | .app f a =>
    if fvarOfData e.data ≤ dU then e
    else mkApp (abstract1DirectU d dU f k) (abstract1DirectU d dU a k)
  | .lam ty body m =>
    if fvarOfData e.data ≤ dU then e
    else mkLam (abstract1DirectU d dU ty k) (abstract1DirectU d dU body (k + 1)) m
  | .forallE ty body m =>
    if fvarOfData e.data ≤ dU then e
    else mkForallE (abstract1DirectU d dU ty k) (abstract1DirectU d dU body (k + 1)) m
  | .letE ty val body lmeta =>
    if fvarOfData e.data ≤ dU then e
    else mkLetE (abstract1DirectU d dU ty k) (abstract1DirectU d dU val k)
                (abstract1DirectU d dU body (k + 1)) lmeta
  | .proj sn i sub =>
    if fvarOfData e.data ≤ dU then e
    else mkProj sn i (abstract1DirectU d dU sub k)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => e

private theorem abstract1DirectU_eq (d : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : d < 32767) :
    ∀ (e : Expr md) (k : Nat), abstract1DirectU d dU e k = abstract1P d e k := by
  subst hdu
  intro e
  induction e with
  | fvar idx ty =>
    intro k
    rw [abstract1DirectU, abstract1P.eq_def]
    by_cases hid : idx = dU.toNat
    · have hcut : ¬ (Expr.fvar (md := md) idx ty).fvarB ≤ dU.toNat := by simp [fvarB_eq, fvarRange]; omega
      rw [ite_eq_left hid, ite_eq_right hcut]; dsimp only; rw [ite_eq_left hid]
    · simp only [hid, ↓reduceIte]; split <;> rfl
  | app f a ihf iha =>
    intro k
    rw [abstract1DirectU]
    split
    · rename_i hle
      exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstract1P_app, ihf k, iha k]
  | lam ty body m iht ihb =>
    intro k
    rw [abstract1DirectU]
    split
    · rename_i hle
      exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstract1P_lam, iht k, ihb (k + 1)]
  | forallE ty body m iht ihb =>
    intro k
    rw [abstract1DirectU]
    split
    · rename_i hle
      exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstract1P_forallE, iht k, ihb (k + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro k
    rw [abstract1DirectU]
    split
    · rename_i hle
      exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstract1P_letE, iht k, ihv k, ihb (k + 1)]
  | proj sn i sub ih =>
    intro k
    rw [abstract1DirectU]
    split
    · rename_i hle
      exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstract1P_proj, ih k]
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro k
    rw [abstract1DirectU]
    exact (abstract1P_cut (by simp [fvarB_eq, fvarRange])).symm

@[noinline] def abstract1Dispatch (d : Nat) (e : @& Expr md) (k : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Expr md :=
  match e, hcut with
  | e@(.fvar idx ..), _ => if idx = d then Expr.mkBvar k else e
  | e, hcut =>
    if d < 32767 then
      let dU := UInt64.ofNat d
      if hasSmallLiveFVarU e dU smallWalkBudget != 0 then
        abstract1DirectU d dU e k
      else
        resTerm (abstract1XP d none e k hcut)
    else
      resTerm (abstract1XP d none e k hcut)

theorem abstract1Dispatch_eq (d : Nat) (e : Expr md) (k : Nat) (hcut : ¬ e.fvarB ≤ d) :
    abstract1Dispatch d e k hcut = abstract1P d e k := by
  cases e with
  | fvar idx ty =>
    simp only [abstract1Dispatch, abstract1P, hcut, ↓reduceIte]
  | _ =>
    dsimp only [abstract1Dispatch]
    split
    · rename_i hd
      have hdu : (UInt64.ofNat d).toNat = d := by
        simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      split
      · exact abstract1DirectU_eq d (UInt64.ofNat d) hdu hd _ k
      · exact resTerm_eq _
    · exact resTerm_eq _

/-- The cached `Expr.abstract1`: unboxed cutoff, single-pass budgeted fast path
with pointer-equality node reuse, else flat-memoized DAG walk. -/
@[inline] def abstract1C (e : @& (Expr md)) (d : Nat) (k : Nat := 0) : Expr md :=
  @dite _ (e.fvarB ≤ d) (fvarLeDec e d) (fun _ => e) fun hcut =>
  resTerm (M := Unit) (Squash.mk (⟨abstract1Dispatch d e k hcut,
    abstract1Dispatch_eq d e k hcut⟩, ()))

/-- The plain descent of `abstractRangeC`: the reference of
`abstractRangeXP`. -/
def abstractRangeP (d k : Nat) (e : Expr md) (c : Nat) : Expr md :=
  if e.fvarB ≤ d then e else
  match e with
  | .fvar idx .. =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | .bvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (abstractRangeP d k f c) (abstractRangeP d k a c)
  | .lam ty body m .. =>
    mkLam (abstractRangeP d k ty c) (abstractRangeP d k body (c + 1)) m
  | .forallE ty body m .. =>
    mkForallE (abstractRangeP d k ty c) (abstractRangeP d k body (c + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (abstractRangeP d k ty c) (abstractRangeP d k val c)
      (abstractRangeP d k body (c + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (abstractRangeP d k sub c)

theorem abstractRangeP_cut {d k : Nat} {e : Expr md} {c : Nat} (h : e.fvarB ≤ d) :
    abstractRangeP d k e c = e := by
  rw [abstractRangeP.eq_def]; simp [h]

private theorem abstractRangeP_app (d k : Nat) (f a : Expr md) (c : Nat) :
    abstractRangeP d k (.app f a) c = mkApp (abstractRangeP d k f c) (abstractRangeP d k a c) := by
  rw [abstractRangeP.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstractRangeP_cut (by rw [fvarB_eq]; omega),
      abstractRangeP_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstractRangeP_lam (d k : Nat) (ty b : Expr md) (m : BinderMeta) (c : Nat) :
    abstractRangeP d k (.lam ty b m) c =
      mkLam (abstractRangeP d k ty c) (abstractRangeP d k b (c + 1)) m := by
  rw [abstractRangeP.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstractRangeP_cut (by rw [fvarB_eq]; omega),
      abstractRangeP_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstractRangeP_forallE (d k : Nat) (ty b : Expr md) (m : BinderMeta) (c : Nat) :
    abstractRangeP d k (.forallE ty b m) c =
      mkForallE (abstractRangeP d k ty c) (abstractRangeP d k b (c + 1)) m := by
  rw [abstractRangeP.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstractRangeP_cut (by rw [fvarB_eq]; omega),
      abstractRangeP_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstractRangeP_letE (d k : Nat) (ty val b : Expr md) (l : LetMeta) (c : Nat) :
    abstractRangeP d k (.letE ty val b l) c =
      mkLetE (abstractRangeP d k ty c) (abstractRangeP d k val c)
        (abstractRangeP d k b (c + 1)) l := by
  rw [abstractRangeP.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstractRangeP_cut (by rw [fvarB_eq]; omega),
      abstractRangeP_cut (by rw [fvarB_eq]; omega),
      abstractRangeP_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

private theorem abstractRangeP_proj (d k : Nat) (sub : Expr md) (sn : Key md) (i c : Nat) :
    abstractRangeP d k (.proj sn i sub) c = mkProj sn i (abstractRangeP d k sub c) := by
  rw [abstractRangeP.eq_def]; split
  · rename_i hcut; rw [fvarB_eq, fvarRange] at hcut
    rw [abstractRangeP_cut (by rw [fvarB_eq]; omega)]; rfl
  · rfl

/-- Non-compound child of `abstractRangeXP` handled inline without pair allocation
and returning `e` by reference on unchanged atoms. -/
@[inline] def leafAbsRP (d k : Nat) (e : @& (Expr md)) (c : Nat)
    (hc : isCompound e = false) :
    { r : Expr md // r = abstractRangeP d k e c } :=
  match h : e with
  | .fvar idx ty =>
    if hr : d ≤ idx ∧ idx < d + k then
      ⟨Expr.mkBvar (c + (d + k - 1 - idx)), by
        subst h
        have hcut : ¬ (Expr.fvar (md := md) idx ty).fvarB ≤ d := by simp [fvarB_eq, fvarRange]; omega
        rw [abstractRangeP, ite_eq_right hcut, ite_eq_left hr]⟩
    else
      ⟨e, by
        subst h
        rw [abstractRangeP]; split
        · rfl
        · rfl⟩
  | .bvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (abstractRangeP_cut (by simp [fvarB_eq, fvarRange])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- Child step of `abstractRangeXP`: leaves skip `e.data`, compound nodes use `fvarLeDec`. -/
@[inline] def enterAbsRP (d k : Nat) (e : @& (Expr md)) (c : Nat) (memo : (MemoXP (md := md)) (abstractRangeP d k))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXP (abstractRangeP d k) e c)) :
    Squash (ResXP (abstractRangeP d k) e c) :=
  if hc : isCompound e then
    @dite _ (e.fvarB ≤ d) (fvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (abstractRangeP_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e c fun _ => rec hcut)
  else
    Squash.mk (leafAbsRP d k e c (Bool.eq_false_iff.mpr hc), memo)

/-- The walk of `abstractRangeC`. -/
@[specialize md] def abstractRangeXP (d k : Nat) (memo : (MemoXP (md := md)) (abstractRangeP d k)) (e : @& (Expr md)) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXP (abstractRangeP d k) e c) :=
  match e with
  | .app f a .. =>
    enterAbsRP d k f c memo (abstractRangeXP d k memo f c) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbsRP d k a c memo (abstractRangeXP d k memo a c) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstractRangeP_app, hf, ha]⟩, memo)
  | .lam ty body m .. =>
    enterAbsRP d k ty c memo (abstractRangeXP d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXP d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [abstractRangeP_lam, ht, hb]⟩, memo)
  | .forallE ty body m .. =>
    enterAbsRP d k ty c memo (abstractRangeXP d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXP d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [abstractRangeP_forallE, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterAbsRP d k ty c memo (abstractRangeXP d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k val c memo (abstractRangeXP d k memo val c) |>.lift fun (⟨v', hv⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXP d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstractRangeP_letE, ht, hv, hb]⟩, memo)
  | .proj sn i sub .. =>
    enterAbsRP d k sub c memo (abstractRangeXP d k memo sub c) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstractRangeP_proj, hs]⟩, memo)
  | .fvar idx ty => Squash.mk (leafAbsRP d k (.fvar idx ty) c rfl, memo)
  | .bvar i => Squash.mk (leafAbsRP d k (.bvar i) c rfl, memo)
  | .sort u => Squash.mk (leafAbsRP d k (.sort u) c rfl, memo)
  | .const n us => Squash.mk (leafAbsRP d k (.const n us) c rfl, memo)
  | .lit l => Squash.mk (leafAbsRP d k (.lit l) c rfl, memo)

/-- 1-switch unboxed zero-memo/zero-`Prod` direct descent for `abstractRangeC`. -/
@[specialize md] def abstractRangeDirectU (d k : Nat) (dU : UInt64) (e : @& Expr md) (c : Nat) : Expr md :=
  match e with
  | .fvar idx .. =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | .app f a =>
    if fvarOfData e.data ≤ dU then e
    else mkApp (abstractRangeDirectU d k dU f c) (abstractRangeDirectU d k dU a c)
  | .lam ty body m =>
    if fvarOfData e.data ≤ dU then e
    else mkLam (abstractRangeDirectU d k dU ty c) (abstractRangeDirectU d k dU body (c + 1)) m
  | .forallE ty body m =>
    if fvarOfData e.data ≤ dU then e
    else mkForallE (abstractRangeDirectU d k dU ty c) (abstractRangeDirectU d k dU body (c + 1)) m
  | .letE ty val body lmeta =>
    if fvarOfData e.data ≤ dU then e
    else mkLetE (abstractRangeDirectU d k dU ty c) (abstractRangeDirectU d k dU val c)
                (abstractRangeDirectU d k dU body (c + 1)) lmeta
  | .proj sn i sub =>
    if fvarOfData e.data ≤ dU then e
    else mkProj sn i (abstractRangeDirectU d k dU sub c)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => e

private theorem abstractRangeDirectU_eq (d k : Nat) (dU : UInt64) (hdu : dU.toNat = d)
    (hd : d < 32767) :
    ∀ (e : Expr md) (c : Nat), abstractRangeDirectU d k dU e c = abstractRangeP d k e c := by
  subst hdu
  intro e
  induction e with
  | fvar idx ty =>
    intro c
    rw [abstractRangeDirectU, abstractRangeP.eq_def]
    by_cases hr : dU.toNat ≤ idx ∧ idx < dU.toNat + k
    · have hcut : ¬ (Expr.fvar (md := md) idx ty).fvarB ≤ dU.toNat := by simp [fvarB_eq, fvarRange]; omega
      rw [ite_eq_left hr, ite_eq_right hcut]; dsimp only; rw [ite_eq_left hr]
    · simp only [hr, ↓reduceIte]; split <;> rfl
  | app f a ihf iha =>
    intro c
    rw [abstractRangeDirectU]
    split
    · rename_i hle
      exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstractRangeP_app, ihf c, iha c]
  | lam ty body m iht ihb =>
    intro c
    rw [abstractRangeDirectU]
    split
    · rename_i hle
      exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstractRangeP_lam, iht c, ihb (c + 1)]
  | forallE ty body m iht ihb =>
    intro c
    rw [abstractRangeDirectU]
    split
    · rename_i hle
      exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstractRangeP_forallE, iht c, ihb (c + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro c
    rw [abstractRangeDirectU]
    split
    · rename_i hle
      exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstractRangeP_letE, iht c, ihv c, ihb (c + 1)]
  | proj sn i sub ih =>
    intro c
    rw [abstractRangeDirectU]
    split
    · rename_i hle
      exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp hle)).symm
    · rw [abstractRangeP_proj, ih c]
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro c
    rw [abstractRangeDirectU]
    exact (abstractRangeP_cut (by simp [fvarB_eq, fvarRange])).symm

@[noinline] def abstractRangeDispatch (d k : Nat) (e : @& Expr md) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Expr md :=
  match e, hcut with
  | e@(.fvar idx ..), _ =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | e, hcut =>
    if d < 32767 then
      let dU := UInt64.ofNat d
      if hasSmallLiveFVarU e dU smallWalkBudget != 0 then
        abstractRangeDirectU d k dU e c
      else
        resTerm (abstractRangeXP d k none e c hcut)
    else
      resTerm (abstractRangeXP d k none e c hcut)

theorem abstractRangeDispatch_eq (d k : Nat) (e : Expr md) (c : Nat) (hcut : ¬ e.fvarB ≤ d) :
    abstractRangeDispatch d k e c hcut = abstractRangeP d k e c := by
  cases e with
  | fvar idx ty =>
    simp only [abstractRangeDispatch, abstractRangeP, hcut, ↓reduceIte]
  | _ =>
    dsimp only [abstractRangeDispatch]
    split
    · rename_i hd
      have hdu : (UInt64.ofNat d).toNat = d := by
        simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      split
      · exact abstractRangeDirectU_eq d k (UInt64.ofNat d) hdu hd _ c
      · exact resTerm_eq _
    · exact resTerm_eq _

/-- The cached `Expr.abstractRange` (`k = 0` is the identity and skips
the traversal, as in the arena): unboxed cutoff, single-pass budgeted fast path
with pointer-equality node reuse, else flat-memoized DAG walk. -/
@[inline] def abstractRangeC (e : @& (Expr md)) (d k : Nat) (c : Nat := 0) : Expr md :=
  match k with
  | 0 => e
  | _ + 1 =>
    @dite _ (e.fvarB ≤ d) (fvarLeDec e d) (fun _ => e) fun hcut =>
    resTerm (M := Unit) (Squash.mk (⟨abstractRangeDispatch d k e c hcut,
      abstractRangeDispatch_eq d k e c hcut⟩, ()))

/-! ## Level instantiation -/

/-- A binder's metadata under a level substitution,
`{ m with pw := Level.substPW ks us m.pw }` (`BinderMeta.substPWC_eq`),
without allocating a new object where none is needed: `m` itself when its
datum has no parameter (`Level.substPW_eq_self`), `BinderMeta.withPw`
otherwise. -/
@[inline] def _root_.Ix.Kernel.BinderMeta.substPWC (ks : List LevelParam) (us : List Level)
    (m : BinderMeta) : BinderMeta :=
  if m.pw.hasParams then m.withPw (Level.substPW ks us m.pw) else m

theorem _root_.Ix.Kernel.BinderMeta.substPWC_eq (ks : List LevelParam) (us : List Level)
    (m : BinderMeta) : m.substPWC ks us = { m with pw := Level.substPW ks us m.pw } := by
  unfold BinderMeta.substPWC
  split
  · exact BinderMeta.withPw_eq _ _
  · next h => rw [Level.substPW_eq_self (Bool.not_eq_true _ ▸ h)]

/-- The plain descent of `instLevelParams`: the reference of
`instLevelParamsXP`. -/

def instLevelParamsP (ks : List LevelParam) (us : List Level) (e : Expr md) : Expr md :=
  if !e.hasLP then e else
  match e with
  | .bvar .. | .lit .. => e
  | .sort u .. => mkSort (Level.subst ks us u)
  | .const n vs .. => mkConst n (vs.map (Level.subst ks us))
  | .fvar idx ty .. => mkFVar idx (instLevelParamsP ks us ty)
  | .app f a .. => mkApp (instLevelParamsP ks us f) (instLevelParamsP ks us a)
  | .lam ty body m .. =>
    mkLam (instLevelParamsP ks us ty) (instLevelParamsP ks us body) (m.substPWC ks us)
  | .forallE ty body m .. =>
    mkForallE (instLevelParamsP ks us ty) (instLevelParamsP ks us body) (m.substPWC ks us)
  | .letE ty val body lmeta =>
    mkLetE (instLevelParamsP ks us ty) (instLevelParamsP ks us val)
      (instLevelParamsP ks us body) lmeta
  | .proj s i sub .. => mkProj s i (instLevelParamsP ks us sub)

theorem instLevelParamsP_cut {ks : List LevelParam} {us : List Level} {e : Expr md}
    (h : (!e.hasLP) = true) : instLevelParamsP ks us e = e := by
  rw [instLevelParamsP.eq_def]; simp [h]

/-- The child step of `instLevelParamsXP`: the cutoff, then the
exclusivity read on EVERY node past it — there is no compound test
here, since a `const` with level parameters is a `Level.subst` per
occurrence and worth recording. -/
@[inline] def enterLPP (ks : @& List LevelParam) (us : @& List Level) (e : @& (Expr md))
    (memo : (MemoXP0 (md := md)) (instLevelParamsP ks us))
    (rec : (hcut : ¬ (!e.hasLP) = true) → Squash (ResXP0 (instLevelParamsP ks us) e)) :
    Squash (ResXP0 (instLevelParamsP ks us) e) :=
  if hcut : (!e.hasLP) = true then Squash.mk (⟨e, (instLevelParamsP_cut hcut).symm⟩, memo)
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e fun _ => rec hcut

private theorem instLevelParamsP_fvar (ks : List LevelParam) (us : List Level)
    (idx : Nat) (ty : Expr md) :
    instLevelParamsP ks us (.fvar idx ty) = mkFVar idx (instLevelParamsP ks us ty) := by
  rw [instLevelParamsP.eq_def]; split
  · rename_i hcut
    have ht : (!ty.hasLP) = true := by simpa [hasLP_fvar] using hcut
    rw [instLevelParamsP_cut ht]; rfl
  · rfl

private theorem instLevelParamsP_app (ks : List LevelParam) (us : List Level) (f a : Expr md) :
    instLevelParamsP ks us (.app f a) =
      mkApp (instLevelParamsP ks us f) (instLevelParamsP ks us a) := by
  rw [instLevelParamsP.eq_def]; split
  · rename_i hcut
    have hfa : f.hasLP = false ∧ a.hasLP = false := by simpa [hasLP_app] using hcut
    rw [instLevelParamsP_cut (by simp [hfa.1]), instLevelParamsP_cut (by simp [hfa.2])]; rfl
  · rfl

private theorem instLevelParamsP_lam (ks : List LevelParam) (us : List Level)
    (ty b : Expr md) (m : BinderMeta) :
    instLevelParamsP ks us (.lam ty b m) =
      mkLam (instLevelParamsP ks us ty) (instLevelParamsP ks us b) (m.substPWC ks us) := by
  rw [instLevelParamsP.eq_def]; split
  · rename_i hcut
    have h3 : (ty.hasLP = false ∧ b.hasLP = false) ∧ m.pw.hasParams = false := by
      simpa [hasLP_lam] using hcut
    rw [instLevelParamsP_cut (by simp [h3.1.1]), instLevelParamsP_cut (by simp [h3.1.2])]
    simp [BinderMeta.substPWC, h3.2]
  · rfl

private theorem instLevelParamsP_forallE (ks : List LevelParam) (us : List Level)
    (ty b : Expr md) (m : BinderMeta) :
    instLevelParamsP ks us (.forallE ty b m) =
      mkForallE (instLevelParamsP ks us ty) (instLevelParamsP ks us b) (m.substPWC ks us) := by
  rw [instLevelParamsP.eq_def]; split
  · rename_i hcut
    have h3 : (ty.hasLP = false ∧ b.hasLP = false) ∧ m.pw.hasParams = false := by
      simpa [hasLP_forallE] using hcut
    rw [instLevelParamsP_cut (by simp [h3.1.1]), instLevelParamsP_cut (by simp [h3.1.2])]
    simp [BinderMeta.substPWC, h3.2]
  · rfl

private theorem instLevelParamsP_letE (ks : List LevelParam) (us : List Level)
    (ty val b : Expr md) (l : LetMeta) :
    instLevelParamsP ks us (.letE ty val b l) =
      mkLetE (instLevelParamsP ks us ty) (instLevelParamsP ks us val)
        (instLevelParamsP ks us b) l := by
  rw [instLevelParamsP.eq_def]; split
  · rename_i hcut
    have h3 : (ty.hasLP = false ∧ val.hasLP = false) ∧ b.hasLP = false := by
      simpa [hasLP_letE] using hcut
    rw [instLevelParamsP_cut (by simp [h3.1.1]), instLevelParamsP_cut (by simp [h3.1.2]),
      instLevelParamsP_cut (by simp [h3.2])]; rfl
  · rfl

private theorem instLevelParamsP_proj (ks : List LevelParam) (us : List Level)
    (sn : Key md) (i : Nat) (sub : Expr md) :
    instLevelParamsP ks us (.proj sn i sub) = mkProj sn i (instLevelParamsP ks us sub) := by
  rw [instLevelParamsP.eq_def]; split
  · rename_i hcut
    have hs : (!sub.hasLP) = true := by simpa [hasLP_proj] using hcut
    rw [instLevelParamsP_cut hs]; rfl
  · rfl

/-- The walk of `instLevelParams`, with O(1) ground-level cutoffs (`levelSubstFast`). -/
@[specialize md] def instLevelParamsXP (ks : @& List LevelParam) (us : @& List Level)
    (memo : (MemoXP0 (md := md)) (instLevelParamsP ks us)) (e : @& (Expr md)) (hcut : ¬ (!e.hasLP) = true) :
    Squash (ResXP0 (instLevelParamsP ks us) e) :=
  match h : e with
  | .bvar i => Squash.mk (⟨e, by subst h; rw [instLevelParamsP.eq_def, ite_eq_right hcut]⟩, memo)
  | .lit l => Squash.mk (⟨e, by subst h; rw [instLevelParamsP.eq_def, ite_eq_right hcut]⟩, memo)
  | .sort u =>
    Squash.mk (⟨mkSort (levelSubstFast ks us u), by
      subst h; rw [instLevelParamsP.eq_def, ite_eq_right hcut, levelSubstFast_eq]⟩, memo)
  | .const n vs =>
    Squash.mk (⟨mkConst n (levelsSubstFast ks us vs), by
      subst h; rw [instLevelParamsP.eq_def, ite_eq_right hcut, levelsSubstFast_eq]⟩, memo)
  | .fvar idx ty =>
    enterLPP ks us ty memo (instLevelParamsXP ks us memo ty) |>.lift fun (⟨t, ht⟩, memo) =>
    Squash.mk (⟨mkFVar idx t, by subst h; rw [instLevelParamsP_fvar, ht]⟩, memo)
  | .app f a =>
    enterLPP ks us f memo (instLevelParamsXP ks us memo f) |>.lift fun (⟨f', hf⟩, memo) =>
    enterLPP ks us a memo (instLevelParamsXP ks us memo a) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by subst h; rw [instLevelParamsP_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    enterLPP ks us ty memo (instLevelParamsXP ks us memo ty) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us body memo (instLevelParamsXP ks us memo body) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' (m.substPWC ks us), by subst h; rw [instLevelParamsP_lam, ht, hb]⟩, memo)
  | .forallE ty body m =>
    enterLPP ks us ty memo (instLevelParamsXP ks us memo ty) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us body memo (instLevelParamsXP ks us memo body) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' (m.substPWC ks us), by subst h; rw [instLevelParamsP_forallE, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterLPP ks us ty memo (instLevelParamsXP ks us memo ty) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us val memo (instLevelParamsXP ks us memo val) |>.lift fun (⟨v', hv⟩, memo) =>
    enterLPP ks us body memo (instLevelParamsXP ks us memo body) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by subst h; rw [instLevelParamsP_letE, ht, hv, hb]⟩, memo)
  | .proj sn i sub =>
    enterLPP ks us sub memo (instLevelParamsXP ks us memo sub) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by subst h; rw [instLevelParamsP_proj, hs]⟩, memo)

/-- Recursive worker for `isIdLevelSubst`. -/
def isIdLevelSubstGo : @& List LevelParam → @& List Level → Bool
  | [], _ | _, [] => true
  | k :: ks, .param p :: us => k == p && isIdLevelSubstGo ks us
  | _, _ => false

/-- True when substituting `us` for `ks` is the identity on every level parameter
(handles `[]`, `[0] ↦ [.param 0]`, `[0, 1] ↦ [.param 0, .param 1]`, etc. in O(k)
without touching the expression). -/
@[inline] def isIdLevelSubst : @& List LevelParam → @& List Level → Bool
  | [], _ | _, [] => true
  | [k], [.param p] => k == p
  | k :: ks, .param p :: us => k == p && isIdLevelSubstGo ks us
  | _, _ => false

private theorem isIdLevelSubst_eq_go : ∀ ks us, isIdLevelSubst ks us = isIdLevelSubstGo ks us
  | [], _ => rfl
  | _ :: _, [] => rfl
  | [k], [.param p] => by simp [isIdLevelSubst, isIdLevelSubstGo]
  | [k], .zero :: _ | [k], .succ _ :: _ | [k], .max .. :: _ | [k], .imax .. :: _ => rfl
  | [k], .param _ :: _ :: _ => rfl
  | _ :: _ :: _, u :: vs => by cases u <;> cases vs <;> rfl

private theorem subst_go_of_isIdLevelSubstGo : ∀ ks us,
    isIdLevelSubstGo ks us = true → ∀ n, Level.subst.go ks us n = .param n
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: ks, .param p :: us, h, n => by
    simp only [isIdLevelSubstGo, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hkp, hrest⟩ := h
    rw [Level.subst.go]
    split
    · subst hkp; rename_i hkn; subst hkn; rfl
    · exact subst_go_of_isIdLevelSubstGo ks us hrest n
  | _ :: _, .zero :: _, h, _ | _ :: _, .succ _ :: _, h, _
  | _ :: _, .max .. :: _, h, _ | _ :: _, .imax .. :: _, h, _ => Bool.noConfusion h

private theorem level_subst_of_isIdLevelSubst {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubst ks us = true) : ∀ u : Level, Level.subst ks us u = u
  | .zero => rfl
  | .succ a => by rw [Level.subst, level_subst_of_isIdLevelSubst h a]
  | .max a b => by
    rw [Level.subst, level_subst_of_isIdLevelSubst h a, level_subst_of_isIdLevelSubst h b]
  | .imax a b => by
    rw [Level.subst, level_subst_of_isIdLevelSubst h a, level_subst_of_isIdLevelSubst h b]
  | .param n => subst_go_of_isIdLevelSubstGo ks us (isIdLevelSubst_eq_go ks us ▸ h) n

private theorem binderMeta_substPWC_of_isIdLevelSubst {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubst ks us = true) (m : BinderMeta) : m.substPWC ks us = m := by
  rw [BinderMeta.substPWC_eq]
  have hgo : ∀ n, Level.subst.go ks us n = .param n :=
    subst_go_of_isIdLevelSubstGo ks us (isIdLevelSubst_eq_go ks us ▸ h)
  have hpw : Level.substPW ks us m.pw = m.pw := by
    unfold Level.substPW
    have hfn : (fun n => Level.zeronessOf (Level.subst.go ks us n)) =
        (fun n => PropWhen.ifAllZero [n]) := by
      funext n; rw [hgo n]; rfl
    rw [hfn, PropWhen.bindZ_unit]
  rw [hpw]

/-- Identity level substitution leaves `instLevelParamsP` unchanged. -/
theorem instLevelParamsP_of_isIdLevelSubst {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubst ks us = true) : ∀ (e : Expr md), instLevelParamsP ks us e = e := by
  intro e
  induction e with
  | sort u =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkSort, level_subst_of_isIdLevelSubst h]
  | const n vs =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkConst, List.map_id'' (level_subst_of_isIdLevelSubst h)]
  | fvar idx ty iht =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkFVar, iht]
  | app f a ihf iha =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkApp, ihf, iha]
  | lam ty b m iht ihb =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkLam, iht, ihb, binderMeta_substPWC_of_isIdLevelSubst h]
  | forallE ty b m iht ihb =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkForallE, iht, ihb, binderMeta_substPWC_of_isIdLevelSubst h]
  | letE ty val b l iht ihv ihb =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkLetE, iht, ihv, ihb]
  | proj s i sub ih =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkProj, ih]
  | _ =>
    rw [instLevelParamsP]; split <;> rfl

/-- 1-switch zero-memo/zero-`Prod` direct descent for `instLevelParams`. -/
@[specialize md] def instLevelParamsDirect (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) : Expr md :=
  match e with
  | .sort u => if !e.hasLP then e else mkSort (levelSubstFast ks us u)
  | .const n vs => if !e.hasLP then e else mkConst n (levelsSubstFast ks us vs)
  | .fvar idx ty => if !e.hasLP then e else mkFVar idx (instLevelParamsDirect ks us ty)
  | .app f a =>
    if !e.hasLP then e
    else mkApp (instLevelParamsDirect ks us f) (instLevelParamsDirect ks us a)
  | .lam ty body m =>
    if !e.hasLP then e
    else mkLam (instLevelParamsDirect ks us ty) (instLevelParamsDirect ks us body) (m.substPWC ks us)
  | .forallE ty body m =>
    if !e.hasLP then e
    else mkForallE (instLevelParamsDirect ks us ty) (instLevelParamsDirect ks us body) (m.substPWC ks us)
  | .letE ty val body lmeta =>
    if !e.hasLP then e
    else mkLetE (instLevelParamsDirect ks us ty) (instLevelParamsDirect ks us val)
                (instLevelParamsDirect ks us body) lmeta
  | .proj sn i sub =>
    if !e.hasLP then e
    else mkProj sn i (instLevelParamsDirect ks us sub)
  | .bvar _ | .lit _ => e

private theorem instLevelParamsDirect_eq (ks : List LevelParam) (us : List Level) :
    ∀ (e : Expr md), instLevelParamsDirect ks us e = instLevelParamsP ks us e := by
  intro e
  induction e with
  | sort u =>
    rw [instLevelParamsDirect, instLevelParamsP.eq_def]; split
    · rfl
    · rw [levelSubstFast_eq]
  | const n vs =>
    rw [instLevelParamsDirect, instLevelParamsP.eq_def]; split
    · rfl
    · rw [levelsSubstFast_eq]
  | fvar idx ty iht =>
    rw [instLevelParamsDirect]; split
    · rename_i hcut; exact (instLevelParamsP_cut hcut).symm
    · rw [instLevelParamsP_fvar, iht]
  | app f a ihf iha =>
    rw [instLevelParamsDirect]; split
    · rename_i hcut; exact (instLevelParamsP_cut hcut).symm
    · rw [instLevelParamsP_app, ihf, iha]
  | lam ty body m iht ihb =>
    rw [instLevelParamsDirect]; split
    · rename_i hcut; exact (instLevelParamsP_cut hcut).symm
    · rw [instLevelParamsP_lam, iht, ihb]
  | forallE ty body m iht ihb =>
    rw [instLevelParamsDirect]; split
    · rename_i hcut; exact (instLevelParamsP_cut hcut).symm
    · rw [instLevelParamsP_forallE, iht, ihb]
  | letE ty val body lmeta iht ihv ihb =>
    rw [instLevelParamsDirect]; split
    · rename_i hcut; exact (instLevelParamsP_cut hcut).symm
    · rw [instLevelParamsP_letE, iht, ihv, ihb]
  | proj sn i sub ih =>
    rw [instLevelParamsDirect]; split
    · rename_i hcut; exact (instLevelParamsP_cut hcut).symm
    · rw [instLevelParamsP_proj, ih]
  | bvar _ | lit _ =>
    rw [instLevelParamsDirect, instLevelParamsP.eq_def]; split <;> rfl

@[noinline] def instLevelParamsDispatch (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) (hcut : ¬ (!e.hasLP) = true) : Expr md :=
  if isIdLevelSubst ks us then e
  else
    match e with
    | .sort u => mkSort (levelSubstFast ks us u)
    | .const n vs => mkConst n (levelsSubstFast ks us vs)
    | e' =>
      if hasSmallLiveLPU e' smallWalkBudget != 0 then
        instLevelParamsDirect ks us e'
      else
        resTerm (instLevelParamsXP ks us none e' hcut)

theorem instLevelParamsDispatch_eq (ks : List LevelParam) (us : List Level) (e : Expr md)
    (hcut : ¬ (!e.hasLP) = true) :
    instLevelParamsDispatch ks us e hcut = instLevelParamsP ks us e := by
  unfold instLevelParamsDispatch
  split
  · rename_i hId
    exact (instLevelParamsP_of_isIdLevelSubst hId e).symm
  · cases e with
    | sort u =>
      dsimp only
      rw [instLevelParamsP, ite_eq_right hcut, levelSubstFast_eq]
    | const n vs =>
      dsimp only
      rw [instLevelParamsP, ite_eq_right hcut, levelsSubstFast_eq]
    | _ =>
      dsimp only
      split
      · exact instLevelParamsDirect_eq ks us _
      · exact resTerm_eq _

/-- The cached `Expr.instantiateLevelParams`: cutoff, O(k) identity-substitution
short-circuit, small-tree direct fast path, else flat-memoized DAG walk. -/
@[inline] def instLevelParams (ks : @& List LevelParam) (us : @& List Level)
    (e : @& (Expr md)) : Expr md :=
  if hcut : (!e.hasLP) = true then e else
  resTerm (M := Unit) (Squash.mk (⟨instLevelParamsDispatch ks us e hcut,
    instLevelParamsDispatch_eq ks us e hcut⟩, ()))

/-- The cached `ProjEntry.typeAt`: the same two instantiations through
the memoized, **sharing-preserving** `instLevelParams` and
`instantiateListC` (`ProjEntry.typeAtI_eq`, `IxCK/Kernel/Verify/Cached/
OpsC.lean`, is the equation).

The executable `.proj` inference clause used to call the spec's
`ProjEntry.typeAt` directly — legitimate as a *value* (`Expr = Expr`)
but not as a *computation*: `Expr.instantiateList` is the unmemoized
tree walk, and its `bvar` arm re-traverses the replacement (`vs[j - d]`
under `vs.take (j - d)`), so every occurrence of the subject and of
every parameter in the field type came back as a fresh **tree copy**
of a term that was a DAG.  On a projection chain over a Mathlib
carrier (`(Classical.choice …).ColimitCocone.0.Cocone.0.CommRingCat.0`)
the copies nest, and at `AlgebraicGeometry.isAffine_of_isAffineOpen_basicOpen`
(subject tree 3.9 · 10⁸ nodes on a 3 106-node DAG) the copy alone is
the out-of-memory — DESIGN.md "The affine frontier". -/
@[specialize md] def _root_.Ix.Kernel.ProjEntry.typeAtI (entry : ProjEntry md) (us : List Level)
    (targs : List (Expr md)) (pe : Expr md) : Expr md :=
  instantiateRev (instLevelParams entry.levelParams us entry.body)
    (targs.toArray.push pe) 0

/-! ## The `Bool`-valued walks

The scope, definedness and resolution guards are the substitution
walks' design over a `Bool`, and the tree has ONE memo discipline for
every traversal memo in it (task #319; `Expr.beqGoX` is the third
instance).  Each guard used to create a `Std.HashMap` per call, keyed
STRUCTURALLY on the node (and, for the scope walk, the cursor), and
record EVERY node it decided — a probe that compared the stored node
with the query by `Expr.beq`, and an entry for every leaf.  Instead:

* **memoise only what is shared** — at every compound child past the
  cutoff, `withExclusive` (`IxCK/Kernel/Exclusive.lean`) on the
  node (borrowed); an exclusive node is descended with the memo
  untouched (no key, no probe, no insert), a shared one is probed and
  recorded on a miss.  A node with one reference cannot be reached
  again, so recording it is pure loss;
* **key by address and cursor** — `withPtrAddr` (`Expr.withAddr`) at
  the top of the shared step, packed with the cursor into one `Nat`
  (`pkey`), under the mixing hash of `PKey`.  No structural hash and
  no `Expr.beq` on any probe;
* **validate a hit by pointer identity** — `Expr.ptrDec` on the
  stored node against the current one, plus a cursor compare.  The
  address is never trusted: a wrong key can only cost a descent,
  never a value;
* **every entry is self-proving** — a `BEnt` carries its node, its
  cursor, its decision and the proof `val = s node depth`, so there
  is **no table invariant** and no lemma about the table at all;
* **no cutoff beyond the walk's own** (`fvarB`, `hasLP`, and none at
  all for `constsResolveFC`): every shared compound node the walk
  meets is memoised, for as long as the call lasts.

A walk's result is a `Squash` of `{ r : Bool // r = <the plain
descent> }` beside the memo — a `Subsingleton`, which is the
obligation `withExclusive` and `withPtrAddr` each ask of their
continuation — and the wrapper reads the decision off it with
`resBool`.  The plain descents (`*P`) carry the cutoff and are proved
equal to their `Ix.Kernel.Expr` specifications in
`IxCK/Kernel/Verify/Cached/{OpsC,GuardsC}.lean`.  **The borrowed
parameter is a requirement, not an optimisation**, for the reason the
substitution walks' section states.

The one walk of this file that is NOT of this shape is
`fvarLeavesGoC`, whose memo is a visited SET; its docstring says
why. -/

/-- The nodes a `Bool` memo entry can save a descent of: the compound
nodes, and `fvar` — every walk of this section descends into the
ANNOTATION, so the cached fvar range does not decide an `fvar` node. -/
@[inline] def isCompoundF : Expr md → Bool
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. | .fvar .. => true
  | _ => false

/-- A `Bool` memo entry: the node it was decided for, the cursor, the
decision, and the proof — the entry is its own invariant (`PEnt` with
`Bool` in place of the rebuilt term). -/
structure BEnt (s : Expr md → Nat → Bool) where
  node : Expr md
  depth : Nat
  val : Bool
  eq : val = s node depth

/-- A validated hit: the cursor compares equal and the stored node IS
the current one (by pointer at runtime — `Expr.ptrDec` — structurally
in the model); then the entry's proof is the walk's. -/
@[inline] def BEnt.hit {s : Expr md → Nat → Bool} {β : Sort u} (p : BEnt s) (e : Expr md) (c : Nat)
    (k : { r : Bool // r = s e c } → β) (miss : Unit → β) : β :=
  if hd : p.depth = c then
    match Expr.ptrDec p.node e with
    | isTrue hn => k ⟨p.val, by rw [p.eq, hn, hd]⟩
    | isFalse _ => miss ()
  else miss ()

/-- One slot of the flat open-addressed `Bool` memo table (replaces
`Option` + `BEnt` + `AssocList.cons`). -/
inductive FlatBSlot (s : Expr md → Nat → Bool) where
  | empty
  | occ (key : UInt64) (node : Expr md) (depth : Nat) (val : Bool) (eq : val = s node depth)

instance : Inhabited (FlatBSlot s) := ⟨.empty⟩

/-- Flat open-addressed linear-probing table for general `Bool` walks (used by
`MemoB` / `MemoB0`, including `constsResolveFC` in `StateC.lean`). -/
structure FlatBTab (s : Expr md → Nat → Bool) where
  slots : Array (FlatBSlot s)
  count : USize
  mask : USize
  hmask : mask.toNat + 1 = slots.size

@[inline] def FlatBTab.singleton {s : Expr md → Nat → Bool}
    (hkey : UInt64) (node : Expr md) (c : Nat) (val : Bool) (eq : val = s node c) : FlatBTab s :=
  let slots : Array (FlatBSlot s) := Array.replicate 16 .empty
  let idx : USize := hkey.toUSize &&& 15
  have h15 : (15 : USize).toNat = 15 := usize_toNat_ofNat_lt (by decide)
  have hlt : idx.toNat < slots.size := by
    have hle : idx.toNat ≤ (15 : USize).toNat := usize_land_le hkey.toUSize 15
    simp only [slots, Array.size_replicate, h15] at hle ⊢
    omega
  { slots := slots.uset idx (.occ hkey node c val eq) hlt
    count := 1
    mask := 15
    hmask := by simp [slots, Array.uset, h15] }

def FlatBTab.probeIdx {s : Expr md → Nat → Bool}
    (slots : @& Array (FlatBSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (fuel : USize) (idx : USize) : USize :=
  if hf : fuel == 0 then mask + 1
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => mask + 1
    | .occ k' _ depth _ _ =>
      if k' == hkey && depth == c then idx'
      else probeIdx slots mask hmask hkey c (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatBTab.putGo {s : Expr md → Nat → Bool}
    (slots : Array (FlatBSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (slot : FlatBSlot s) (fuel : USize) (idx : USize) :
    { a : Array (FlatBSlot s) // a.size = slots.size } :=
  if hf : fuel == 0 then ⟨slots, rfl⟩
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
    | .occ k' _ depth _ _ =>
      if k' == hkey && depth == c then
        ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
      else
        putGo slots mask hmask hkey c slot (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatBTab.rehashGo {s : Expr md → Nat → Bool}
    (old : @& Array (FlatBSlot s)) (oldCap : USize) (holdCap : oldCap.toNat = old.size) (i : USize)
    (dst : Array (FlatBSlot s)) (newMask : USize) (hmask : newMask.toNat + 1 = dst.size) :
    { a : Array (FlatBSlot s) // a.size = dst.size } :=
  if h : i < oldCap then
    have hlt : i.toNat < old.size := by
      have := USize.lt_iff_toNat_lt.mp h; omega
    have hinc : (i + 1).toNat = i.toNat + 1 := usize_add_one_toNat h
    let slot := old.uget i hlt
    match slot with
    | .empty => rehashGo old oldCap holdCap (i + 1) dst newMask hmask
    | .occ hkey _ depth _ _ =>
      let ⟨dst', hsz⟩ := putGo dst newMask hmask hkey depth slot (newMask + 1) hkey.toUSize
      let ⟨res, hsz2⟩ := rehashGo old oldCap holdCap (i + 1) dst' newMask (hsz ▸ hmask)
      ⟨res, hsz2.trans hsz⟩
  else ⟨dst, rfl⟩
termination_by oldCap.toNat - i.toNat
decreasing_by
  all_goals (have := USize.lt_iff_toNat_lt.mp h; omega)

def FlatBTab.insert {s : Expr md → Nat → Bool} (t : FlatBTab s)
    (hkey : UInt64) (node : Expr md) (c : Nat) (val : Bool) (eq : val = s node c) : FlatBTab s :=
  let ⟨slots, count, mask, hmask⟩ := t
  let slot := FlatBSlot.occ hkey node c val eq
  if count ≥ (mask >>> 1) then
    if hcap : mask < 268435456 then
      let newCap := slots.size * 2
      have hmlt : mask.toNat < 268435456 := by
        have h1 := USize.lt_iff_toNat_lt.mp hcap
        have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
        omega
      let oldCap : USize := mask + 1
      have holdCap : oldCap.toNat = slots.size := by
        have hge := usize_size_ge
        simp only [oldCap, USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega : mask.toNat + 1 < USize.size)]
        exact hmask
      let newMask : USize := USize.ofNat (newCap - 1)
      have hnm : newMask.toNat + 1 = (Array.replicate newCap (.empty : FlatBSlot s)).size := by
        have hlt2 : newCap - 1 < 2 ^ 32 := by omega
        rw [usize_toNat_ofNat_lt hlt2, Array.size_replicate]
        omega
      let ⟨dst, hdst⟩ := rehashGo slots oldCap holdCap 0 (Array.replicate newCap .empty) newMask hnm
      let ⟨dst2, hdst2⟩ := putGo dst newMask (hdst ▸ hnm) hkey c slot (newMask + 1) hkey.toUSize
      { slots := dst2, count := count + 1, mask := newMask, hmask := by rw [hdst2, hdst, hnm] }
    else
      let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
      { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }
  else
    let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
    { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }

/-- The flat open-addressed `Bool` table. -/
abbrev BTab (s : Expr md → Nat → Bool) := FlatBTab s

/-- The pointer-keyed `Bool` memo: absent until the first shared
compound node. -/
abbrev MemoB (s : Expr md → Nat → Bool) := Option (BTab s)

/-- A `Bool` walk's result: the decision, fixed by its proof, beside
the memo. -/
abbrev ResB (s : Expr md → Nat → Bool) (e : Expr md) (c : Nat) :=
  { r : Bool // r = s e c } × MemoB s

@[noinline] def MemoB.insertFlat {s : Expr md → Nat → Bool} (memo : MemoB s)
    (hkey : UInt64) (node : Expr md) (c : Nat) (val : Bool) (eq : val = s node c) : MemoB s :=
  match memo with
  | none => some (FlatBTab.singleton hkey node c val eq)
  | some m => some (m.insert hkey node c val eq)

/-- Compatibility wrapper for `MemoB.insert`. -/
@[inline] def MemoB.insert {s : Expr md → Nat → Bool} (memo : MemoB s) (key : Nat)
    (p : BEnt s) : MemoB s :=
  memo.insertFlat (hash64 (UInt64.ofNat key)) p.node p.depth p.val p.eq

@[noinline, specialize md] def FlatBTab.probeHit {s : Expr md → Nat → Bool}
    (m : @& FlatBTab s) (hkey : UInt64) (e : @& Expr md) (c : Nat) :
    Option { r : Bool // r = s e c } :=
  let idx := FlatBTab.probeIdx m.slots m.mask m.hmask hkey c (m.mask + 1) hkey.toUSize
  if hlt : idx ≤ m.mask then
    have hlt' : idx.toNat < m.slots.size := by
      have := USize.le_iff_toNat_le.mp hlt
      have := m.hmask
      omega
    match m.slots[idx]'hlt' with
    | .occ _ node depth val eq =>
      if hd : depth = c then
        match ptrDecFast node e with
        | isTrue hn => some ⟨val, by rw [eq, hn, hd]⟩
        | isFalse _ => none
      else none
    | .empty => none
  else none

/-- The shared-node step over the flat open-addressed `Bool` memo. -/
@[inline] def MemoB.shared {s : Expr md → Nat → Bool} (memo : MemoB s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (ResB s e c)) : Squash (ResB s e c) :=
  withAddr e fun addr =>
  let hkey := pkeyHash addr c
  let hit : Option { r : Bool // r = s e c } :=
    match memo with
    | none => none
    | some m => m.probeHit hkey e c
  match hit with
  | some r => Squash.mk (r, memo)
  | none =>
    Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
      Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e c r hr)

/-- The cursor-free instance: the cursored `Bool` memo at cursor
`0`. -/
abbrev MemoB0 (s : Expr md → Bool) := MemoB (fun e _ => s e)

abbrev ResB0 (s : Expr md → Bool) (e : Expr md) := { r : Bool // r = s e } × MemoB0 s

@[inline] def MemoB0.shared {s : Expr md → Bool} (memo : MemoB0 s) (e : @& Expr md)
    (rec : Unit → Squash (ResB0 s e)) : Squash (ResB0 s e) :=
  MemoB.shared (s := fun e _ => s e) memo e 0 rec

/-! ### Zero-`Prod` `BoolSt` + `FlatTrueTab` for conjunctive `Bool` walks

For conjunctive walks (`allLevelParamsDefined`, `wscopedB`, `leavesSub`),
any `false` result immediately short-circuits the entire walk, so the memo
only ever records `true` entries (`FlatTrueSlot`), and the walk returns
`BoolSt` (`.fail | .empty | .tab t`) directly — eliminating the `(Bool, Memo)`
`Prod` allocation on every recursive step! -/

/-- One slot of the flat open-addressed table of proved-`true` nodes
(no `val : Bool` field, no `Option`, no `AssocList.cons`). -/
inductive FlatTrueSlot (s : Expr md → Nat → Bool) where
  | empty
  | occ (key : UInt64) (node : Expr md) (depth : Nat) (eq : s node depth = true)

instance : Inhabited (FlatTrueSlot s) := ⟨.empty⟩

/-- Flat open-addressed table of proved-`true` nodes. -/
structure FlatTrueTab (s : Expr md → Nat → Bool) where
  slots : Array (FlatTrueSlot s)
  count : USize
  mask : USize
  hmask : mask.toNat + 1 = slots.size

@[inline] def FlatTrueTab.singleton {s : Expr md → Nat → Bool}
    (hkey : UInt64) (node : Expr md) (c : Nat) (eq : s node c = true) : FlatTrueTab s :=
  let slots : Array (FlatTrueSlot s) := Array.replicate 16 .empty
  let idx : USize := hkey.toUSize &&& 15
  have h15 : (15 : USize).toNat = 15 := usize_toNat_ofNat_lt (by decide)
  have hlt : idx.toNat < slots.size := by
    have hle : idx.toNat ≤ (15 : USize).toNat := usize_land_le hkey.toUSize 15
    simp only [slots, Array.size_replicate, h15] at hle ⊢
    omega
  { slots := slots.uset idx (.occ hkey node c eq) hlt
    count := 1
    mask := 15
    hmask := by simp [slots, Array.uset, h15] }

def FlatTrueTab.probeIdx {s : Expr md → Nat → Bool}
    (slots : @& Array (FlatTrueSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (fuel : USize) (idx : USize) : USize :=
  if hf : fuel == 0 then mask + 1
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => mask + 1
    | .occ k' _ depth _ =>
      if k' == hkey && depth == c then idx'
      else probeIdx slots mask hmask hkey c (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatTrueTab.putGo {s : Expr md → Nat → Bool}
    (slots : Array (FlatTrueSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (slot : FlatTrueSlot s) (fuel : USize) (idx : USize) :
    { a : Array (FlatTrueSlot s) // a.size = slots.size } :=
  if hf : fuel == 0 then ⟨slots, rfl⟩
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
    | .occ k' _ depth _ =>
      if k' == hkey && depth == c then
        ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
      else
        putGo slots mask hmask hkey c slot (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatTrueTab.rehashGo {s : Expr md → Nat → Bool}
    (old : @& Array (FlatTrueSlot s)) (oldCap : USize) (holdCap : oldCap.toNat = old.size) (i : USize)
    (dst : Array (FlatTrueSlot s)) (newMask : USize) (hmask : newMask.toNat + 1 = dst.size) :
    { a : Array (FlatTrueSlot s) // a.size = dst.size } :=
  if h : i < oldCap then
    have hlt : i.toNat < old.size := by
      have := USize.lt_iff_toNat_lt.mp h; omega
    have hinc : (i + 1).toNat = i.toNat + 1 := usize_add_one_toNat h
    let slot := old.uget i hlt
    match slot with
    | .empty => rehashGo old oldCap holdCap (i + 1) dst newMask hmask
    | .occ hkey _ depth _ =>
      let ⟨dst', hsz⟩ := putGo dst newMask hmask hkey depth slot (newMask + 1) hkey.toUSize
      let ⟨res, hsz2⟩ := rehashGo old oldCap holdCap (i + 1) dst' newMask (hsz ▸ hmask)
      ⟨res, hsz2.trans hsz⟩
  else ⟨dst, rfl⟩
termination_by oldCap.toNat - i.toNat
decreasing_by
  all_goals (have := USize.lt_iff_toNat_lt.mp h; omega)

def FlatTrueTab.insert {s : Expr md → Nat → Bool} (t : FlatTrueTab s)
    (hkey : UInt64) (node : Expr md) (c : Nat) (eq : s node c = true) : FlatTrueTab s :=
  let ⟨slots, count, mask, hmask⟩ := t
  let slot := FlatTrueSlot.occ hkey node c eq
  if count ≥ (mask >>> 1) then
    if hcap : mask < 268435456 then
      let newCap := slots.size * 2
      have hmlt : mask.toNat < 268435456 := by
        have h1 := USize.lt_iff_toNat_lt.mp hcap
        have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
        omega
      let oldCap : USize := mask + 1
      have holdCap : oldCap.toNat = slots.size := by
        have hge := usize_size_ge
        simp only [oldCap, USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega : mask.toNat + 1 < USize.size)]
        exact hmask
      let newMask : USize := USize.ofNat (newCap - 1)
      have hnm : newMask.toNat + 1 = (Array.replicate newCap (.empty : FlatTrueSlot s)).size := by
        have hlt2 : newCap - 1 < 2 ^ 32 := by omega
        rw [usize_toNat_ofNat_lt hlt2, Array.size_replicate]
        omega
      let ⟨dst, hdst⟩ := rehashGo slots oldCap holdCap 0 (Array.replicate newCap .empty) newMask hnm
      let ⟨dst2, hdst2⟩ := putGo dst newMask (hdst ▸ hnm) hkey c slot (newMask + 1) hkey.toUSize
      { slots := dst2, count := count + 1, mask := newMask, hmask := by rw [hdst2, hdst, hnm] }
    else
      let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
      { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }
  else
    let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
    { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }

/-- Input memo state for conjunctive `BoolSt` walks: either unallocated (`.empty`,
scalar `0`) or holding a flat open-addressed table of proved-`true` nodes. -/
inductive TrueMemo (s : Expr md → Nat → Bool) where
  | empty
  | tab (t : FlatTrueTab s)

/-- Zero-`Prod` state+result for conjunctive `Bool`-valued DAG walks:
- `.fail`: `s e c = false` (scalar tag `0`, short-circuits immediately)
- `.empty`: `s e c = true` with no table allocated yet (scalar tag `1`)
- `.tab t`: `s e c = true` with flat table `t` (reused in place via Lean's reset/reuse) -/
inductive BoolSt (s : Expr md → Nat → Bool) (e : Expr md) (c : Nat) where
  | fail (h : s e c = false)
  | empty (h : s e c = true)
  | tab (t : FlatTrueTab s) (h : s e c = true)

@[inline] def BoolSt.ofMemo {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (memo : TrueMemo s) (h : s e c = true) : BoolSt s e c :=
  match memo with
  | .empty => .empty h
  | .tab t => .tab t h

@[inline] def BoolSt.andThen {s : Expr md → Nat → Bool}
    {e₁ e₂ : Expr md} {c₁ c₂ : Nat}
    (m : Squash (BoolSt s e₁ c₁))
    (onFail : s e₁ c₁ = false → s e₂ c₂ = false)
    (onTrue : s e₁ c₁ = true → TrueMemo s → Squash (BoolSt s e₂ c₂)) :
    Squash (BoolSt s e₂ c₂) :=
  m.lift fun
    | .fail h => Squash.mk (.fail (onFail h))
    | .empty h => onTrue h .empty
    | .tab t h => onTrue h (.tab t)

@[inline] def BoolSt.map {s : Expr md → Nat → Bool}
    {e₁ e₂ : Expr md} {c₁ c₂ : Nat}
    (m : Squash (BoolSt s e₁ c₁))
    (onFail : s e₁ c₁ = false → s e₂ c₂ = false)
    (onTrue : s e₁ c₁ = true → s e₂ c₂ = true) :
    Squash (BoolSt s e₂ c₂) :=
  m.lift fun
    | .fail h => Squash.mk (.fail (onFail h))
    | .empty h => Squash.mk (.empty (onTrue h))
    | .tab t h => Squash.mk (.tab t (onTrue h))

@[noinline] def BoolSt.record {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (st : BoolSt s e c) (hkey : UInt64) : BoolSt s e c :=
  match st with
  | .fail hf => .fail hf
  | .empty ht => .tab (FlatTrueTab.singleton hkey e c ht) ht
  | .tab t ht => .tab (t.insert hkey e c ht) ht

@[noinline, specialize md] def FlatTrueTab.probeHit {s : Expr md → Nat → Bool}
    (t : @& FlatTrueTab s) (hkey : UInt64) (e : @& Expr md) (c : Nat) :
    SamePtr (s e c = true) :=
  let idx := FlatTrueTab.probeIdx t.slots t.mask t.hmask hkey c (t.mask + 1) hkey.toUSize
  if hlt : idx ≤ t.mask then
    have hlt' : idx.toNat < t.slots.size := by
      have := USize.le_iff_toNat_le.mp hlt
      have := t.hmask
      omega
    match t.slots[idx]'hlt' with
    | .occ _ node depth eq =>
      if hd : depth = c then
        match ptrDecFast node e with
        | isTrue hn => .same (by rw [← hn, ← hd, eq])
        | isFalse _ => .diff
      else .diff
    | .empty => .diff
  else .diff

/-- Shared-node step over `TrueMemo`/`BoolSt`: on `.fail`, drops the table immediately
without inserting; on `true`, records the node in `FlatTrueTab` via `@[noinline] BoolSt.record`. -/
@[inline] def TrueMemo.shared {s : Expr md → Nat → Bool}
    (memo : TrueMemo s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (BoolSt s e c)) : Squash (BoolSt s e c) :=
  withAddr e fun addr =>
  let hkey := pkeyHash addr c
  match memo with
  | .empty =>
    Squash.lift (rec ()) fun st => Squash.mk (st.record hkey)
  | .tab t =>
    match t.probeHit hkey e c with
    | .same ht => Squash.mk (.tab t ht)
    | .diff => Squash.lift (rec ()) fun st => Squash.mk (st.record hkey)

/-- Extract the boolean decision from a `BoolSt` walk. -/
@[inline] def resBoolSt {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (st : Squash (BoolSt s e c)) : Bool :=
  Quotient.lift (fun
    | .fail _ => false
    | .empty _ => true
    | .tab _ _ => true)
    (fun p q _ => by
      rcases p with h1 | h1 | ⟨_, h1⟩ <;> rcases q with h2 | h2 | ⟨_, h2⟩ <;>
        first | rfl | exact absurd (h1.symm.trans h2) (by decide)) st

theorem resBoolSt_eq {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (st : Squash (BoolSt s e c)) : resBoolSt st = s e c := by
  induction st using Quotient.ind with
  | _ p =>
    cases p with
    | fail h => exact h.symm
    | empty h => exact h.symm
    | tab _ h => exact h.symm

/-- The decision of a `Bool` walk's result (the quotient lifts: the
decision is fixed by its subtype). -/
@[inline] def resBool {c : Bool} {M : Type} (s : Squash ({ r : Bool // r = c } × M)) : Bool :=
  Quotient.lift (fun p => p.1.1) (fun p q _ => by rw [p.1.2, q.1.2]) s

/-- What the decision of a `Bool` walk's result is: the value its
subtype names.  Whatever the exclusivity reads and the addresses were
along the way. -/
theorem resBool_eq {c : Bool} {M : Type} (s : Squash ({ r : Bool // r = c } × M)) :
    resBool s = c := by
  induction s using Quotient.ind with
  | _ p => exact p.1.2

/-! ## Scope queries -/

/-- The plain descent of `wscopedBC`: the reference the walk is
verified against (`wscopedBP_spec`, `IxCK/Kernel/Verify/Cached/OpsC.lean`,
is the equation to `Expr.wscopedB`).  The cursor is the node's second
argument, as it is for the substitution walks — it CHANGES at `fvar`,
where the annotation is entered at the variable's own index, so the
memo key must carry it. -/
def wscopedBP (e : Expr md) (d : Nat) : Bool :=
  if e.fvarB == 0 then true else
  match e with
  | .bvar .. | .sort .. | .const .. | .lit .. => true
  | .fvar idx ty .. => idx < d && wscopedBP ty idx
  | .app f a .. => wscopedBP f d && wscopedBP a d
  | .lam ty body _ .. | .forallE ty body _ .. => wscopedBP ty d && wscopedBP body d
  | .letE ty val body _ => wscopedBP ty d && wscopedBP val d && wscopedBP body d
  | .proj _ _ sub .. => wscopedBP sub d

theorem wscopedBP_cut {e : Expr md} {d : Nat} (h : (e.fvarB == 0) = true) :
    wscopedBP e d = true := by
  rw [wscopedBP.eq_def]; simp [h]

/-- The child step of `wscopedBXP`: the cutoff, the compound test, the
exclusivity read. -/
@[inline] def enterWSP (e : @& (Expr md)) (d : Nat) (memo : (MemoB (md := md)) wscopedBP)
    (rec : (hcut : (e.fvarB == 0) = false) → Squash (ResB wscopedBP e d)) :
    Squash (ResB wscopedBP e d) :=
  match hcut : e.fvarB == 0 with
  | true => Squash.mk (⟨true, (wscopedBP_cut hcut).symm⟩, memo)
  | false =>
    if !isCompoundF e then rec hcut
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e d fun _ => rec hcut

/-- The walk of `wscopedBC` (the node is past the cutoff: the wrapper
and `enterWSP` test it). -/
@[specialize md] def wscopedBXP (memo : (MemoB (md := md)) wscopedBP) (e : @& (Expr md)) (d : Nat)
    (hcut : (e.fvarB == 0) = false) : Squash (ResB wscopedBP e d) :=
  match e with
  | .bvar .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .sort .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .const .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .lit .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .fvar idx ty .. =>
    if hidx : idx < d then
      enterWSP ty idx memo (fun h => wscopedBXP memo ty idx h)
        |>.lift fun (⟨rt, ht⟩, memo) =>
      Squash.mk (⟨rt, by rw [wscopedBP]; simp [hcut, hidx, ← ht]⟩, memo)
    else
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, hidx]⟩, memo)
  | .app f a .. =>
    enterWSP f d memo (fun h => wscopedBXP memo f d h) |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterWSP a d memo (fun h => wscopedBXP memo a d h) |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [wscopedBP]; simp [hcut, ← hf, ← ha]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← hf]⟩, memo)
  | .lam ty body _ .. =>
    enterWSP ty d memo (fun h => wscopedBXP memo ty d h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterWSP body d memo (fun h => wscopedBXP memo body d h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [wscopedBP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht]⟩, memo)
  | .forallE ty body _ .. =>
    enterWSP ty d memo (fun h => wscopedBXP memo ty d h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterWSP body d memo (fun h => wscopedBXP memo body d h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [wscopedBP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht]⟩, memo)
  | .letE ty val body lmeta =>
    enterWSP ty d memo (fun h => wscopedBXP memo ty d h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterWSP val d memo (fun h => wscopedBXP memo val d h)
        |>.lift fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterWSP body d memo (fun h => wscopedBXP memo body d h)
          |>.lift fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [wscopedBP]; simp [hcut, ← ht, ← hv, ← hb]⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht, ← hv]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht]⟩, memo)
  | .proj _ _ sub .. =>
    enterWSP sub d memo (fun h => wscopedBXP memo sub d h) |>.lift fun (⟨rs, hs⟩, memo) =>
    Squash.mk (⟨rs, by rw [wscopedBP]; simp [hcut, ← hs]⟩, memo)

theorem wscopedBP_of_not_isCompoundF {e : Expr md} {d : Nat}
    (hc : (!isCompoundF e) = true) : wscopedBP e d = true := by
  cases e <;> simp_all [isCompoundF, wscopedBP]

private theorem wscopedBP_of_not_liveCompoundFVar0 {e : Expr md} {d : Nat}
    (hnl : isLiveCompoundFVar0 e = false) : wscopedBP e d = true := by
  cases e with
  | bvar _ | sort _ | const _ _ | lit _ => rw [wscopedBP]; split <;> rfl
  | fvar idx ty =>
    have h0 : fvarOfData (Expr.fvar idx ty).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact wscopedBP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | app f a =>
    have h0 : fvarOfData (Expr.app f a).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact wscopedBP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | lam ty b m =>
    have h0 : fvarOfData (Expr.lam ty b m).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact wscopedBP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | forallE ty b m =>
    have h0 : fvarOfData (Expr.forallE ty b m).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact wscopedBP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | letE ty v b l =>
    have h0 : fvarOfData (Expr.letE ty v b l).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact wscopedBP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | proj s i sub =>
    have h0 : fvarOfData (Expr.proj s i sub).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact wscopedBP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])

private theorem wscopedBP_fvar (idx : Nat) (ty : Expr md) (d : Nat) :
    wscopedBP (.fvar idx ty) d = (decide (idx < d) && wscopedBP ty idx) := by
  rw [wscopedBP.eq_def]; split
  · rename_i hcut; simp [fvarB_eq, fvarRange] at hcut
  · rfl

private theorem wscopedBP_app (f a : Expr md) (d : Nat) :
    wscopedBP (.app f a) d = (wscopedBP f d && wscopedBP a d) := by
  rw [wscopedBP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [wscopedBP_cut (by simp [fvarB_eq, hcut.1]), wscopedBP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem wscopedBP_lam (ty b : Expr md) (m : BinderMeta) (d : Nat) :
    wscopedBP (.lam ty b m) d = (wscopedBP ty d && wscopedBP b d) := by
  rw [wscopedBP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [wscopedBP_cut (by simp [fvarB_eq, hcut.1]), wscopedBP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem wscopedBP_forallE (ty b : Expr md) (m : BinderMeta) (d : Nat) :
    wscopedBP (.forallE ty b m) d = (wscopedBP ty d && wscopedBP b d) := by
  rw [wscopedBP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [wscopedBP_cut (by simp [fvarB_eq, hcut.1]), wscopedBP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem wscopedBP_letE (ty v b : Expr md) (l : LetMeta) (d : Nat) :
    wscopedBP (.letE ty v b l) d = (wscopedBP ty d && wscopedBP v d && wscopedBP b d) := by
  rw [wscopedBP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [wscopedBP_cut (by simp [fvarB_eq, hcut.1.1]),
      wscopedBP_cut (by simp [fvarB_eq, hcut.1.2]),
      wscopedBP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem wscopedBP_proj (s : Key md) (i : Nat) (sub : Expr md) (d : Nat) :
    wscopedBP (.proj s i sub) d = wscopedBP sub d := by
  rw [wscopedBP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange] at hcut
    exact (wscopedBP_cut (by simp [fvarB_eq, hcut])).symm
  · rfl

/-- Single-pass budgeted zero-memo/zero-`Prod` walk for `wscopedBC`. -/
@[specialize md] def tryWscopedB (e : @& Expr md) (d : Nat) (budget : UInt32) : TryBool :=
  match e with
  | .fvar idx ty =>
    if idx < d then
      if isLiveCompoundFVar0 ty then
        if budget == 0 then .bail else tryWscopedB ty idx (budget - 1)
      else .true
    else .false
  | .app f a =>
    let fLive := isLiveCompoundFVar0 f
    let aLive := isLiveCompoundFVar0 a
    if fLive then
      if aLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryWscopedB f d (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryWscopedB a d bs
      else
        if budget == 0 then .bail else tryWscopedB f d (budget - 1)
    else if aLive then
      if budget == 0 then .bail else tryWscopedB a d (budget - 1)
    else .true
  | .lam ty body _ | .forallE ty body _ =>
    let tLive := isLiveCompoundFVar0 ty
    let bLive := isLiveCompoundFVar0 body
    if bLive then
      if tLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryWscopedB body d (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryWscopedB ty d bs
      else
        if budget == 0 then .bail else tryWscopedB body d (budget - 1)
    else if tLive then
      if budget == 0 then .bail else tryWscopedB ty d (budget - 1)
    else .true
  | .letE ty val body _ =>
    let tLive := isLiveCompoundFVar0 ty
    let vLive := isLiveCompoundFVar0 val
    let bLive := isLiveCompoundFVar0 body
    if bLive then
      if vLive then
        if tLive then
          if budget < 3 then .bail
          else
            let bs := budgetSmall budget
            match tryWscopedB body d (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true =>
              let bs2 := budgetSmall bs
              match tryWscopedB val d (bs - bs2) with
              | .false => .false
              | .bail => .bail
              | .true => tryWscopedB ty d bs2
        else
          if budget < 2 then .bail
          else
            let bs := budgetSmall budget
            match tryWscopedB body d (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true => tryWscopedB val d bs
      else if tLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryWscopedB body d (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryWscopedB ty d bs
      else
        if budget == 0 then .bail else tryWscopedB body d (budget - 1)
    else if vLive then
      if tLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryWscopedB val d (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryWscopedB ty d bs
      else
        if budget == 0 then .bail else tryWscopedB val d (budget - 1)
    else if tLive then
      if budget == 0 then .bail else tryWscopedB ty d (budget - 1)
    else .true
  | .proj _ _ sub =>
    if isLiveCompoundFVar0 sub then
      if budget == 0 then .bail else tryWscopedB sub d (budget - 1)
    else .true
  | .bvar _ | .sort _ | .const _ _ | .lit _ => .true

private theorem tryWscopedB_spec (e : Expr md) :
    ∀ (d : Nat) (budget : UInt32), (tryWscopedB e d budget).Matches (wscopedBP e d) := by
  induction e with
  | fvar idx ty iht =>
    intro d budget
    rw [tryWscopedB, wscopedBP_fvar]
    by_cases hlt : idx < d
    · simp only [hlt, ↓reduceIte, decide_true, Bool.true_and]
      cases hty : isLiveCompoundFVar0 ty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact wscopedBP_of_not_liveCompoundFVar0 hty
      · simp only [↓reduceIte]
        split
        · trivial
        · exact iht idx (budget - 1)
    · simp [TryBool.Matches, hlt]
  | app f a ihf iha =>
    intro d budget
    rw [tryWscopedB, wscopedBP_app]
    cases hf : isLiveCompoundFVar0 f <;> cases ha : isLiveCompoundFVar0 a <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [wscopedBP_of_not_liveCompoundFVar0 hf, wscopedBP_of_not_liveCompoundFVar0 ha]; rfl
    · rw [wscopedBP_of_not_liveCompoundFVar0 hf, Bool.true_and]
      split <;> first | trivial | exact iha d (budget - 1)
    · rw [wscopedBP_of_not_liveCompoundFVar0 ha, Bool.and_true]
      split <;> first | trivial | exact ihf d (budget - 1)
    · split
      · trivial
      · exact tryBool_and_comb _ (ihf d (budget - budgetSmall budget)) (iha d (budgetSmall budget))
  | lam ty b m iht ihb =>
    intro d budget
    rw [tryWscopedB, wscopedBP_lam]
    cases hb : isLiveCompoundFVar0 b <;> cases ht : isLiveCompoundFVar0 ty <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, wscopedBP_of_not_liveCompoundFVar0 hb]; rfl
    · rw [wscopedBP_of_not_liveCompoundFVar0 hb, Bool.and_true]
      split <;> first | trivial | exact iht d (budget - 1)
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, Bool.true_and]
      split <;> first | trivial | exact ihb d (budget - 1)
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb d (budget - budgetSmall budget)) (iht d (budgetSmall budget))
  | forallE ty b m iht ihb =>
    intro d budget
    rw [tryWscopedB, wscopedBP_forallE]
    cases hb : isLiveCompoundFVar0 b <;> cases ht : isLiveCompoundFVar0 ty <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, wscopedBP_of_not_liveCompoundFVar0 hb]; rfl
    · rw [wscopedBP_of_not_liveCompoundFVar0 hb, Bool.and_true]
      split <;> first | trivial | exact iht d (budget - 1)
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, Bool.true_and]
      split <;> first | trivial | exact ihb d (budget - 1)
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb d (budget - budgetSmall budget)) (iht d (budgetSmall budget))
  | letE ty v b l iht ihv ihb =>
    intro d budget
    rw [tryWscopedB, wscopedBP_letE]
    cases hb : isLiveCompoundFVar0 b <;> cases hv : isLiveCompoundFVar0 v <;>
      cases ht : isLiveCompoundFVar0 ty <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, wscopedBP_of_not_liveCompoundFVar0 hv,
        wscopedBP_of_not_liveCompoundFVar0 hb]; rfl
    · rw [wscopedBP_of_not_liveCompoundFVar0 hv, wscopedBP_of_not_liveCompoundFVar0 hb,
        Bool.and_true, Bool.and_true]
      split <;> first | trivial | exact iht d (budget - 1)
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, wscopedBP_of_not_liveCompoundFVar0 hb,
        Bool.true_and, Bool.and_true]
      split <;> first | trivial | exact ihv d (budget - 1)
    · rw [wscopedBP_of_not_liveCompoundFVar0 hb, Bool.and_true]
      split
      · trivial
      · exact tryBool_and_comb_comm _ (ihv d (budget - budgetSmall budget))
          (iht d (budgetSmall budget))
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, wscopedBP_of_not_liveCompoundFVar0 hv,
        Bool.true_and, Bool.true_and]
      split <;> first | trivial | exact ihb d (budget - 1)
    · rw [wscopedBP_of_not_liveCompoundFVar0 hv, Bool.and_true]
      split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb d (budget - budgetSmall budget))
          (iht d (budgetSmall budget))
    · rw [wscopedBP_of_not_liveCompoundFVar0 ht, Bool.true_and]
      split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb d (budget - budgetSmall budget))
          (ihv d (budgetSmall budget))
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb d (budget - budgetSmall budget))
          (tryBool_and_comb_comm _ (ihv d (budgetSmall budget - budgetSmall (budgetSmall budget)))
            (iht d (budgetSmall (budgetSmall budget))))
  | proj s i sub ih =>
    intro d budget
    rw [tryWscopedB, wscopedBP_proj]
    cases hs : isLiveCompoundFVar0 sub <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact wscopedBP_of_not_liveCompoundFVar0 hs
    · split <;> first | trivial | exact ih d (budget - 1)
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro d budget
    simp only [tryWscopedB, TryBool.Matches]
    rw [wscopedBP]; split <;> rfl

/-- Child step of `wscopedBSt`: zero-`Prod` `BoolSt` + `FlatTrueTab`, using
O(1) unboxed `fvarOfData == 0` cutoff (zero `fvarRangeMemo`). -/
@[inline] def enterWSSt (e : @& Expr md) (d : Nat) (memo : TrueMemo (md := md) wscopedBP)
    (rec : (hcut : (e.fvarB == 0) = false) → Squash (BoolSt wscopedBP e d)) :
    Squash (BoolSt wscopedBP e d) :=
  if hc : !isCompoundF e then
    Squash.mk (BoolSt.ofMemo memo (wscopedBP_of_not_isCompoundF hc))
  else
    @dite _ ((e.fvarB == 0) = true) (fvarEqZeroDec e)
      (fun hcut => Squash.mk (BoolSt.ofMemo memo (wscopedBP_cut hcut)))
      (fun hcut =>
        let hcut' : (e.fvarB == 0) = false := Bool.eq_false_iff.mpr hcut
        withExcl e fun excl =>
          if excl then rec hcut' else memo.shared e d fun _ => rec hcut')

/-- Zero-`Prod` `BoolSt` DAG walk for `wscopedBC`. -/
@[specialize md] def wscopedBSt (memo : TrueMemo (md := md) wscopedBP) (e : @& Expr md) (d : Nat)
    (hcut : (e.fvarB == 0) = false) : Squash (BoolSt wscopedBP e d) :=
  match e with
  | .bvar .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .sort .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .const .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .lit .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .fvar idx ty .. =>
    if hidx : idx < d then
      BoolSt.map (enterWSSt ty idx memo (wscopedBSt memo ty idx))
        (fun ht => by rw [wscopedBP]; simp [hcut, hidx, ht])
        (fun ht => by rw [wscopedBP]; simp [hcut, hidx, ht])
    else
      Squash.mk (.fail (by rw [wscopedBP]; simp [hcut, hidx]))
  | .app f a .. =>
    BoolSt.andThen (enterWSSt f d memo (wscopedBSt memo f d))
      (fun hf => by rw [wscopedBP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterWSSt a d memo (wscopedBSt memo a d))
      (fun ha => by rw [wscopedBP]; simp [hcut, hf, ha])
      (fun ha => by rw [wscopedBP]; simp [hcut, hf, ha])
  | .lam ty body _ .. =>
    BoolSt.andThen (enterWSSt ty d memo (wscopedBSt memo ty d))
      (fun ht => by rw [wscopedBP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterWSSt body d memo (wscopedBSt memo body d))
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
  | .forallE ty body _ .. =>
    BoolSt.andThen (enterWSSt ty d memo (wscopedBSt memo ty d))
      (fun ht => by rw [wscopedBP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterWSSt body d memo (wscopedBSt memo body d))
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
  | .letE ty val body _ =>
    BoolSt.andThen (enterWSSt ty d memo (wscopedBSt memo ty d))
      (fun ht => by rw [wscopedBP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterWSSt val d memo (wscopedBSt memo val d))
      (fun hv => by rw [wscopedBP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterWSSt body d memo (wscopedBSt memo body d))
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterWSSt sub d memo (wscopedBSt memo sub d))
      (fun hs => by rw [wscopedBP]; simp [hcut, hs])
      (fun hs => by rw [wscopedBP]; simp [hcut, hs])

@[noinline] def wscopedBDispatch (e : @& Expr md) (d : Nat)
    (hcut : (e.fvarB == 0) = false) : Bool :=
  match tryWscopedB e d smallBoolWalkBudget with
  | .false => false
  | .true => true
  | .bail => resBoolSt (wscopedBSt .empty e d hcut)

theorem wscopedBDispatch_eq (e : Expr md) (d : Nat) (hcut : (e.fvarB == 0) = false) :
    wscopedBDispatch e d hcut = wscopedBP e d := by
  unfold wscopedBDispatch
  have h := tryWscopedB_spec e d smallBoolWalkBudget
  cases hr : tryWscopedB e d smallBoolWalkBudget <;> rw [hr] at h
  · exact h.symm
  · exact h.symm
  · exact resBoolSt_eq _

/-- The cached `Expr.wscopedB d`: O(1) unboxed `fvarOfData == 0` cutoff,
single-pass budgeted fast path, else zero-`Prod` `BoolSt` DAG walk. -/
@[inline] def wscopedBC (d : Nat) (e : @& Expr md) : Bool :=
  @dite _ ((e.fvarB == 0) = true) (fvarEqZeroDec e)
    (fun _ => true)
    (fun hcut => resBool (M := Unit) (Squash.mk
      (⟨wscopedBDispatch e d (Bool.eq_false_iff.mpr hcut),
        wscopedBDispatch_eq e d (Bool.eq_false_iff.mpr hcut)⟩, ())))

/-- Core of `fvarLeavesC` (memoized set accumulation).

**The one walk of the tree whose memo is not the `withExclusive`
idiom, and why** (task #319, which put that idiom in front of every
other traversal memo — the substitution walks, `Expr.beqGoX`, and the
`Bool`-valued walks above).  This memo is a visited SET, and its
entries are `Unit`: what an entry means is *"this node's leaves are
already in `acc`"* — a statement about the ACCUMULATOR, which changes
at every step, and about the walk's own descent path, not about the
node.  It is the verification's `SeenInv`
(`IxCK/Kernel/Verify/Cached/GuardsC.lean`): every key of `seen` either
has all its leaves in `acc` already or is *gray* (being processed).
An entry carrying no value cannot prove itself, so this memo needs a
table invariant — which is exactly what the idiom removes.

The self-proving alternative is an entry carrying the node's own leaf
list, `{ r : List (Nat × Expr) // r = Expr.fvarLeaves e }`, appended
at the parent.  That closes as a proof — it is the `Bool` walks'
shape with a list in place of the decision — but it is the wrong
ALGORITHM: `Expr.fvarLeaves` concatenates at every compound node
(`IxCK/Kernel/ExprOps.lean`), so a node's own list is the leaf
list of its TREE unfolding, and materialising one per entry is
precisely the blow-up the `seen` set exists to avoid (an `app e e`
ladder gives the root a list of `2^k` elements on `k` nodes; the
affine frontier's 3.9 · 10⁸-node unfolding of a 3 106-node DAG is the
real instance).  Weakening the subtype to a membership
characterization — all the one consumer, `leafMem`, needs — closes
just as easily and does not shrink the lists: siblings still
concatenate, and deduplicating at each node reintroduces a per-node
set, i.e. the table the entry was meant to replace.  So the
accumulator is the algorithm here, and the accumulator is what cannot
be carried in a type.  DESIGN.md, task #319, records this as the one
permitted exception and the open question behind it. -/
@[specialize md] def fvarLeavesGoC (acc : List (Nat × Expr md))
    (seen : Std.HashMap (Expr md) Unit) (e : Expr md) :
    List (Nat × Expr md) × Std.HashMap (Expr md) Unit :=
  @ite _ ((e.fvarB == 0) = true) (fvarEqZeroDec e) (acc, seen) <|
  match seen[e]? with
  | some _ => (acc, seen)
  | none =>
    let seen := seen.insert e ()
    match e with
    | .bvar .. | .sort .. | .const .. | .lit .. => (acc, seen)
    | .fvar idx ty .. => fvarLeavesGoC ((idx, ty) :: acc) seen ty
    | .app f a .. =>
      let (acc, seen) := fvarLeavesGoC acc seen f
      fvarLeavesGoC acc seen a
    | .lam ty body _ .. | .forallE ty body _ .. =>
      let (acc, seen) := fvarLeavesGoC acc seen ty
      fvarLeavesGoC acc seen body
    | .letE ty val body _ =>
      let (acc, seen) := fvarLeavesGoC acc seen ty
      let (acc, seen) := fvarLeavesGoC acc seen val
      fvarLeavesGoC acc seen body
    | .proj _ _ sub .. => fvarLeavesGoC acc seen sub

/-- The reachable `fvar` leaves (hereditarily through annotations). -/
@[specialize md] def fvarLeavesC (e : Expr md) : List (Nat × Expr md) :=
  (fvarLeavesGoC [] {} e).1

/-- Is `(idx, ty)` in the base leaf list?  Compares the annotation
with `Expr.beq` (pointer-first). -/
@[specialize md] def leafMem : List (Nat × Expr md) → Nat → Expr md → Bool
  | [], _, _ => false
  | (i, t) :: rest, idx, ty =>
    (i == idx && t == ty) || leafMem rest idx ty

/-- The plain descent of the leaf-subset walk: the reference the walk
is verified against (`leavesSubP_spec`,
`IxCK/Kernel/Verify/Cached/GuardsC.lean`, is the equation to the
`Expr`-level leaf-subset boolean).  `leafMem` is the membership
test (task #86). -/
def leavesSubP (bl : List (Nat × Expr md)) (e : Expr md) : Bool :=
  if e.fvarB == 0 then true else
  match e with
  | .bvar .. | .sort .. | .const .. | .lit .. => true
  | .fvar idx ty .. => leafMem bl idx ty && leavesSubP bl ty
  | .app f a .. => leavesSubP bl f && leavesSubP bl a
  | .lam ty body _ .. | .forallE ty body _ .. => leavesSubP bl ty && leavesSubP bl body
  | .letE ty val body _ =>
    leavesSubP bl ty && leavesSubP bl val && leavesSubP bl body
  | .proj _ _ sub .. => leavesSubP bl sub

theorem leavesSubP_cut {bl : List (Nat × Expr md)} {e : Expr md} (h : (e.fvarB == 0) = true) :
    leavesSubP bl e = true := by
  rw [leavesSubP.eq_def]; simp [h]

/-- The child step of `leavesSubXP`: the cutoff, the compound test,
the exclusivity read. -/
@[inline] def enterLSub (bl : @& List (Nat × Expr md)) (e : @& (Expr md))
    (memo : MemoB0 (leavesSubP bl))
    (rec : (hcut : (e.fvarB == 0) = false) → Squash (ResB0 (leavesSubP bl) e)) :
    Squash (ResB0 (leavesSubP bl) e) :=
  match hcut : e.fvarB == 0 with
  | true => Squash.mk (⟨true, (leavesSubP_cut hcut).symm⟩, memo)
  | false =>
    if !isCompoundF e then rec hcut
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e fun _ => rec hcut

/-- The leaf-subset walk (the node is past the cutoff: `leavesSubC`
and `enterLSub` test it). -/
@[specialize md] def leavesSubXP (bl : @& List (Nat × Expr md)) (memo : MemoB0 (leavesSubP bl))
    (e : @& (Expr md)) (hcut : (e.fvarB == 0) = false) : Squash (ResB0 (leavesSubP bl) e) :=
  match e with
  | .bvar .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .sort .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .const .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .lit .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .fvar idx ty .. =>
    if hlm : leafMem bl idx ty = true then
      enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h)
        |>.lift fun (⟨rt, ht⟩, memo) =>
      Squash.mk (⟨rt, by rw [leavesSubP]; simp [hcut, hlm, ← ht]⟩, memo)
    else
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, hlm]⟩, memo)
  | .app f a .. =>
    enterLSub bl f memo (fun h => leavesSubXP bl memo f h) |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterLSub bl a memo (fun h => leavesSubXP bl memo a h) |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [leavesSubP]; simp [hcut, ← hf, ← ha]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← hf]⟩, memo)
  | .lam ty body _ .. =>
    enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLSub bl body memo (fun h => leavesSubXP bl memo body h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [leavesSubP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht]⟩, memo)
  | .forallE ty body _ .. =>
    enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLSub bl body memo (fun h => leavesSubXP bl memo body h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [leavesSubP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht]⟩, memo)
  | .letE ty val body lmeta =>
    enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLSub bl val memo (fun h => leavesSubXP bl memo val h)
        |>.lift fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterLSub bl body memo (fun h => leavesSubXP bl memo body h)
          |>.lift fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [leavesSubP]; simp [hcut, ← ht, ← hv, ← hb]⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht, ← hv]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht]⟩, memo)
  | .proj _ _ sub .. =>
    enterLSub bl sub memo (fun h => leavesSubXP bl memo sub h) |>.lift fun (⟨rs, hs⟩, memo) =>
    Squash.mk (⟨rs, by rw [leavesSubP]; simp [hcut, ← hs]⟩, memo)

theorem leavesSubP_of_not_isCompoundF {bl : List (Nat × Expr md)} {e : Expr md}
    (hc : (!isCompoundF e) = true) : leavesSubP bl e = true := by
  cases e <;> simp_all [isCompoundF, leavesSubP]

private theorem leavesSubP_of_not_liveCompoundFVar0 {bl : List (Nat × Expr md)} {e : Expr md}
    (hnl : isLiveCompoundFVar0 e = false) : leavesSubP bl e = true := by
  cases e with
  | bvar _ | sort _ | const _ _ | lit _ => rw [leavesSubP]; split <;> rfl
  | fvar idx ty =>
    have h0 : fvarOfData (Expr.fvar idx ty).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact leavesSubP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | app f a =>
    have h0 : fvarOfData (Expr.app f a).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact leavesSubP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | lam ty b m =>
    have h0 : fvarOfData (Expr.lam ty b m).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact leavesSubP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | forallE ty b m =>
    have h0 : fvarOfData (Expr.forallE ty b m).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact leavesSubP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | letE ty v b l =>
    have h0 : fvarOfData (Expr.letE ty v b l).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact leavesSubP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])
  | proj s i sub =>
    have h0 : fvarOfData (Expr.proj s i sub).data = 0 := by simpa [isLiveCompoundFVar0] using hnl
    exact leavesSubP_cut (by rw [← fvarB_eq_zero_iff]; simp [h0])

private theorem leavesSubP_fvar (bl : List (Nat × Expr md)) (idx : Nat) (ty : Expr md) :
    leavesSubP bl (.fvar idx ty) = (leafMem bl idx ty && leavesSubP bl ty) := by
  rw [leavesSubP.eq_def]; split
  · rename_i hcut; simp [fvarB_eq, fvarRange] at hcut
  · rfl

private theorem leavesSubP_app (bl : List (Nat × Expr md)) (f a : Expr md) :
    leavesSubP bl (.app f a) = (leavesSubP bl f && leavesSubP bl a) := by
  rw [leavesSubP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [leavesSubP_cut (by simp [fvarB_eq, hcut.1]), leavesSubP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem leavesSubP_lam (bl : List (Nat × Expr md)) (ty b : Expr md) (m : BinderMeta) :
    leavesSubP bl (.lam ty b m) = (leavesSubP bl ty && leavesSubP bl b) := by
  rw [leavesSubP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [leavesSubP_cut (by simp [fvarB_eq, hcut.1]), leavesSubP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem leavesSubP_forallE (bl : List (Nat × Expr md)) (ty b : Expr md) (m : BinderMeta) :
    leavesSubP bl (.forallE ty b m) = (leavesSubP bl ty && leavesSubP bl b) := by
  rw [leavesSubP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [leavesSubP_cut (by simp [fvarB_eq, hcut.1]), leavesSubP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem leavesSubP_letE (bl : List (Nat × Expr md)) (ty v b : Expr md) (l : LetMeta) :
    leavesSubP bl (.letE ty v b l) = (leavesSubP bl ty && leavesSubP bl v && leavesSubP bl b) := by
  rw [leavesSubP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange, Nat.max_eq_zero_iff] at hcut
    rw [leavesSubP_cut (by simp [fvarB_eq, hcut.1.1]),
      leavesSubP_cut (by simp [fvarB_eq, hcut.1.2]),
      leavesSubP_cut (by simp [fvarB_eq, hcut.2])]; rfl
  · rfl

private theorem leavesSubP_proj (bl : List (Nat × Expr md)) (s : Key md) (i : Nat) (sub : Expr md) :
    leavesSubP bl (.proj s i sub) = leavesSubP bl sub := by
  rw [leavesSubP.eq_def]; split
  · rename_i hcut; simp only [beq_iff_eq, fvarB_eq, fvarRange] at hcut
    exact (leavesSubP_cut (by simp [fvarB_eq, hcut])).symm
  · rfl

/-- Single-pass budgeted zero-memo/zero-`Prod` walk for `leavesSubC`. -/
@[specialize md] def tryLeavesSub (bl : @& List (Nat × Expr md)) (e : @& Expr md)
    (budget : UInt32) : TryBool :=
  match e with
  | .fvar idx ty =>
    if leafMem bl idx ty then
      if isLiveCompoundFVar0 ty then
        if budget == 0 then .bail else tryLeavesSub bl ty (budget - 1)
      else .true
    else .false
  | .app f a =>
    let fLive := isLiveCompoundFVar0 f
    let aLive := isLiveCompoundFVar0 a
    if fLive then
      if aLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryLeavesSub bl f (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryLeavesSub bl a bs
      else
        if budget == 0 then .bail else tryLeavesSub bl f (budget - 1)
    else if aLive then
      if budget == 0 then .bail else tryLeavesSub bl a (budget - 1)
    else .true
  | .lam ty body _ | .forallE ty body _ =>
    let tLive := isLiveCompoundFVar0 ty
    let bLive := isLiveCompoundFVar0 body
    if bLive then
      if tLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryLeavesSub bl body (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryLeavesSub bl ty bs
      else
        if budget == 0 then .bail else tryLeavesSub bl body (budget - 1)
    else if tLive then
      if budget == 0 then .bail else tryLeavesSub bl ty (budget - 1)
    else .true
  | .letE ty val body _ =>
    let tLive := isLiveCompoundFVar0 ty
    let vLive := isLiveCompoundFVar0 val
    let bLive := isLiveCompoundFVar0 body
    if bLive then
      if vLive then
        if tLive then
          if budget < 3 then .bail
          else
            let bs := budgetSmall budget
            match tryLeavesSub bl body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true =>
              let bs2 := budgetSmall bs
              match tryLeavesSub bl val (bs - bs2) with
              | .false => .false
              | .bail => .bail
              | .true => tryLeavesSub bl ty bs2
        else
          if budget < 2 then .bail
          else
            let bs := budgetSmall budget
            match tryLeavesSub bl body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true => tryLeavesSub bl val bs
      else if tLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryLeavesSub bl body (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryLeavesSub bl ty bs
      else
        if budget == 0 then .bail else tryLeavesSub bl body (budget - 1)
    else if vLive then
      if tLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryLeavesSub bl val (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryLeavesSub bl ty bs
      else
        if budget == 0 then .bail else tryLeavesSub bl val (budget - 1)
    else if tLive then
      if budget == 0 then .bail else tryLeavesSub bl ty (budget - 1)
    else .true
  | .proj _ _ sub =>
    if isLiveCompoundFVar0 sub then
      if budget == 0 then .bail else tryLeavesSub bl sub (budget - 1)
    else .true
  | .bvar _ | .sort _ | .const _ _ | .lit _ => .true

private theorem tryLeavesSub_spec (bl : List (Nat × Expr md)) (e : Expr md) :
    ∀ (budget : UInt32), (tryLeavesSub bl e budget).Matches (leavesSubP bl e) := by
  induction e with
  | fvar idx ty iht =>
    intro budget
    rw [tryLeavesSub, leavesSubP_fvar]
    cases hlm : leafMem bl idx ty
    · simp [TryBool.Matches]
    · simp only [↓reduceIte, Bool.true_and]
      cases hty : isLiveCompoundFVar0 ty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact leavesSubP_of_not_liveCompoundFVar0 hty
      · simp only [↓reduceIte]
        split
        · trivial
        · exact iht (budget - 1)
  | app f a ihf iha =>
    intro budget
    rw [tryLeavesSub, leavesSubP_app]
    cases hf : isLiveCompoundFVar0 f <;> cases ha : isLiveCompoundFVar0 a <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [leavesSubP_of_not_liveCompoundFVar0 hf, leavesSubP_of_not_liveCompoundFVar0 ha]; rfl
    · rw [leavesSubP_of_not_liveCompoundFVar0 hf, Bool.true_and]
      split <;> first | trivial | exact iha (budget - 1)
    · rw [leavesSubP_of_not_liveCompoundFVar0 ha, Bool.and_true]
      split <;> first | trivial | exact ihf (budget - 1)
    · split
      · trivial
      · exact tryBool_and_comb _ (ihf (budget - budgetSmall budget)) (iha (budgetSmall budget))
  | lam ty b m iht ihb =>
    intro budget
    rw [tryLeavesSub, leavesSubP_lam]
    cases hb : isLiveCompoundFVar0 b <;> cases ht : isLiveCompoundFVar0 ty <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, leavesSubP_of_not_liveCompoundFVar0 hb]; rfl
    · rw [leavesSubP_of_not_liveCompoundFVar0 hb, Bool.and_true]
      split <;> first | trivial | exact iht (budget - 1)
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, Bool.true_and]
      split <;> first | trivial | exact ihb (budget - 1)
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget))
  | forallE ty b m iht ihb =>
    intro budget
    rw [tryLeavesSub, leavesSubP_forallE]
    cases hb : isLiveCompoundFVar0 b <;> cases ht : isLiveCompoundFVar0 ty <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, leavesSubP_of_not_liveCompoundFVar0 hb]; rfl
    · rw [leavesSubP_of_not_liveCompoundFVar0 hb, Bool.and_true]
      split <;> first | trivial | exact iht (budget - 1)
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, Bool.true_and]
      split <;> first | trivial | exact ihb (budget - 1)
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget))
  | letE ty v b l iht ihv ihb =>
    intro budget
    rw [tryLeavesSub, leavesSubP_letE]
    cases hb : isLiveCompoundFVar0 b <;> cases hv : isLiveCompoundFVar0 v <;>
      cases ht : isLiveCompoundFVar0 ty <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, leavesSubP_of_not_liveCompoundFVar0 hv,
        leavesSubP_of_not_liveCompoundFVar0 hb]; rfl
    · rw [leavesSubP_of_not_liveCompoundFVar0 hv, leavesSubP_of_not_liveCompoundFVar0 hb,
        Bool.and_true, Bool.and_true]
      split <;> first | trivial | exact iht (budget - 1)
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, leavesSubP_of_not_liveCompoundFVar0 hb,
        Bool.true_and, Bool.and_true]
      split <;> first | trivial | exact ihv (budget - 1)
    · rw [leavesSubP_of_not_liveCompoundFVar0 hb, Bool.and_true]
      split
      · trivial
      · exact tryBool_and_comb_comm _ (ihv (budget - budgetSmall budget))
          (iht (budgetSmall budget))
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, leavesSubP_of_not_liveCompoundFVar0 hv,
        Bool.true_and, Bool.true_and]
      split <;> first | trivial | exact ihb (budget - 1)
    · rw [leavesSubP_of_not_liveCompoundFVar0 hv, Bool.and_true]
      split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget))
          (iht (budgetSmall budget))
    · rw [leavesSubP_of_not_liveCompoundFVar0 ht, Bool.true_and]
      split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget))
          (ihv (budgetSmall budget))
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget))
          (tryBool_and_comb_comm _ (ihv (budgetSmall budget - budgetSmall (budgetSmall budget)))
            (iht (budgetSmall (budgetSmall budget))))
  | proj s i sub ih =>
    intro budget
    rw [tryLeavesSub, leavesSubP_proj]
    cases hs : isLiveCompoundFVar0 sub <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact leavesSubP_of_not_liveCompoundFVar0 hs
    · split <;> first | trivial | exact ih (budget - 1)
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro budget
    simp only [tryLeavesSub, TryBool.Matches]
    rw [leavesSubP]; split <;> rfl

/-- Child step of `leavesSubSt`: zero-`Prod` `BoolSt` + `FlatTrueTab`, using
O(1) unboxed `fvarOfData == 0` cutoff (zero `fvarRangeMemo`). -/
@[inline] def enterLSubSt (bl : @& List (Nat × Expr md)) (e : @& Expr md)
    (memo : TrueMemo (fun e _ => leavesSubP bl e))
    (rec : (hcut : (e.fvarB == 0) = false) →
      Squash (BoolSt (fun e _ => leavesSubP bl e) e 0)) :
    Squash (BoolSt (fun e _ => leavesSubP bl e) e 0) :=
  if hc : !isCompoundF e then
    Squash.mk (BoolSt.ofMemo memo (leavesSubP_of_not_isCompoundF hc))
  else
    @dite _ ((e.fvarB == 0) = true) (fvarEqZeroDec e)
      (fun hcut => Squash.mk (BoolSt.ofMemo memo (leavesSubP_cut hcut)))
      (fun hcut =>
        let hcut' : (e.fvarB == 0) = false := Bool.eq_false_iff.mpr hcut
        withExcl e fun excl =>
          if excl then rec hcut' else memo.shared e 0 fun _ => rec hcut')

/-- Zero-`Prod` `BoolSt` DAG walk for `leavesSubC`. -/
@[specialize md] def leavesSubSt (bl : @& List (Nat × Expr md))
    (memo : TrueMemo (fun e _ => leavesSubP bl e)) (e : @& Expr md)
    (hcut : (e.fvarB == 0) = false) :
    Squash (BoolSt (fun e _ => leavesSubP bl e) e 0) :=
  match e with
  | .bvar .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .sort .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .const .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .lit .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .fvar idx ty .. =>
    if hlm : leafMem bl idx ty = true then
      BoolSt.map (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
        (fun ht => by rw [leavesSubP]; simp [hcut, hlm, ht])
        (fun ht => by rw [leavesSubP]; simp [hcut, hlm, ht])
    else
      Squash.mk (.fail (by rw [leavesSubP]; simp [hcut, hlm]))
  | .app f a .. =>
    BoolSt.andThen (enterLSubSt bl f memo (leavesSubSt bl memo f))
      (fun hf => by rw [leavesSubP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterLSubSt bl a memo (leavesSubSt bl memo a))
      (fun ha => by rw [leavesSubP]; simp [hcut, hf, ha])
      (fun ha => by rw [leavesSubP]; simp [hcut, hf, ha])
  | .lam ty body _ .. =>
    BoolSt.andThen (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
      (fun ht => by rw [leavesSubP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterLSubSt bl body memo (leavesSubSt bl memo body))
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
  | .forallE ty body _ .. =>
    BoolSt.andThen (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
      (fun ht => by rw [leavesSubP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterLSubSt bl body memo (leavesSubSt bl memo body))
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
  | .letE ty val body _ =>
    BoolSt.andThen (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
      (fun ht => by rw [leavesSubP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLSubSt bl val memo (leavesSubSt bl memo val))
      (fun hv => by rw [leavesSubP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterLSubSt bl body memo (leavesSubSt bl memo body))
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterLSubSt bl sub memo (leavesSubSt bl memo sub))
      (fun hs => by rw [leavesSubP]; simp [hcut, hs])
      (fun hs => by rw [leavesSubP]; simp [hcut, hs])

@[noinline] def leavesSubDispatch (bl : @& List (Nat × Expr md)) (e : @& Expr md)
    (hcut : (e.fvarB == 0) = false) : Bool :=
  match tryLeavesSub bl e smallBoolWalkBudget with
  | .false => false
  | .true => true
  | .bail => resBoolSt (leavesSubSt bl .empty e hcut)

theorem leavesSubDispatch_eq (bl : List (Nat × Expr md)) (e : Expr md)
    (hcut : (e.fvarB == 0) = false) :
    leavesSubDispatch bl e hcut = leavesSubP bl e := by
  unfold leavesSubDispatch
  have h := tryLeavesSub_spec bl e smallBoolWalkBudget
  cases hr : tryLeavesSub bl e smallBoolWalkBudget <;> rw [hr] at h
  · exact h.symm
  · exact h.symm
  · exact resBoolSt_eq _

/-- The cached leaf-subset test: O(1) unboxed `fvarOfData == 0` cutoff,
single-pass budgeted fast path, else zero-`Prod` `BoolSt` DAG walk. -/
@[inline] def leavesSubC (bl : @& List (Nat × Expr md)) (e : @& Expr md) : Bool :=
  @dite _ ((e.fvarB == 0) = true) (fvarEqZeroDec e)
    (fun _ => true)
    (fun hcut => resBool (M := Unit) (Squash.mk
      (⟨leavesSubDispatch bl e (Bool.eq_false_iff.mpr hcut),
        leavesSubDispatch_eq bl e (Bool.eq_false_iff.mpr hcut)⟩, ())))

/-- The fabrication leaf guard: every `fvar` leaf of `fab` is one of
`base` (short-circuits on `fvar`-free fabrications, `O(1)` off the
cached range). -/
@[specialize md] def leafGuard (fab base : Expr md) : Bool :=
  !fab.hasFvar || leavesSubC (fvarLeavesC base) fab

/-! ## Telescope operations -/

/-- The `instantiate1C` chain of `Expr.instSpine`. -/
@[specialize md] def instSpineChainC : List (Expr md) → Nat → Expr md → Expr md
  | [], _, e => e
  | a :: as, t, e => instSpineChainC as (t - 1) (instantiate1C e a t)

/-- The cached `Expr.instSpine` (bulk when the spine spans the
telescope context, the chain otherwise). -/
@[specialize md] def instSpineC (args : List (Expr md)) (t : Nat) (e : Expr md) : Expr md :=
  if args.length = t + 1 then instantiateRev e args.toArray 0
  else instSpineChainC args t e

/-- Core of `piResidual` (bulk form, task #50).

Not structural: the `bvar` arm re-enters on the same argument list with
the accumulator flushed.  Measure `(as.length, acc.length)` — the
`forallE` arm consumes an argument, the `bvar` arm keeps the arguments
and empties a nonempty accumulator. -/
@[specialize md] def piResidualAcc : List (Expr md) → Expr md → List (Expr md) → Option (Expr md)
  | acc, e, [] => some (instantiateListC e acc 0)
  | acc, e, a :: as =>
    match e with
    | .forallE _ b _ .. => piResidualAcc (a :: acc) b as
    | .bvar .. =>
      match acc with
      | [] => none
      | _ :: _ => piResidualAcc [] (instantiateListC e acc 0) (a :: as)
    | _ => none
termination_by acc _ as => (as.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp +arith +decide)
    | (apply Prod.Lex.left; simp +arith +decide)

@[inherit_doc piResidualAcc, specialize md] def piResidual (e : Expr md) (args : List (Expr md)) : Option (Expr md) :=
  piResidualAcc [] e args

/-! ## Level-parameter definedness (the parsed-index driver's guard) -/

/-- The plain descent of `allLevelParamsDefinedC`: the reference the
walk is verified against (`allLevelParamsDefinedP_spec`,
`IxCK/Kernel/Verify/Cached/GuardsC.lean`, is the equation to
`Expr.allLevelParamsDefined`).  The cutoff: a node without a level
parameter is `true` without traversal. -/
def allLevelParamsDefinedP (params : List LevelParam) (e : Expr md) : Bool :=
  if e.hasLP then
    match e with
    | .bvar .. | .lit .. => true
    | .sort u .. => Level.allParamsDefined params u
    | .const _ us .. => us.all (Level.allParamsDefined params)
    | .fvar _ ty .. => allLevelParamsDefinedP params ty
    | .app f a .. =>
      allLevelParamsDefinedP params f && allLevelParamsDefinedP params a
    | .lam ty body m .. | .forallE ty body m .. =>
      allLevelParamsDefinedP params ty && allLevelParamsDefinedP params body
        && m.pw.paramsDefined params
    | .letE ty val body _ =>
      allLevelParamsDefinedP params ty && allLevelParamsDefinedP params val
        && allLevelParamsDefinedP params body
    | .proj _ _ sub .. => allLevelParamsDefinedP params sub
  else true

theorem allLevelParamsDefinedP_cut {params : List LevelParam} {e : Expr md}
    (h : ¬ e.hasLP = true) : allLevelParamsDefinedP params e = true := by
  rw [allLevelParamsDefinedP.eq_def]; simp [h]

/-- Non-compound child of `allLevelParamsDefinedXP` handled inline without pair allocation. -/
@[inline] def leafLPD (params : @& List LevelParam) (e : @& (Expr md))
    (hcut : e.hasLP = true) (hc : (!isCompoundF e) = true) :
    { r : Bool // r = allLevelParamsDefinedP params e } :=
  match e with
  | .bvar .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .lit .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .sort u .. => ⟨Level.allParamsDefined params u, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .const _ us .. =>
    ⟨us.all (Level.allParamsDefined params), by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by simp [isCompoundF])

/-- The child step of `allLevelParamsDefinedXP`: the cutoff, the
compound test, the exclusivity read. -/
@[inline] def enterLPD (params : @& List LevelParam) (e : @& (Expr md))
    (memo : (MemoB0 (md := md)) (allLevelParamsDefinedP params))
    (rec : (hcut : e.hasLP = true) →
      Squash (ResB0 (allLevelParamsDefinedP params) e)) :
    Squash (ResB0 (allLevelParamsDefinedP params) e) :=
  if hcut : e.hasLP = true then
    (if hc : !isCompoundF e then Squash.mk (leafLPD params e hcut hc, memo)
     else withExcl e fun excl =>
       if excl then rec hcut else memo.shared e fun _ => rec hcut)
  else Squash.mk (⟨true, (allLevelParamsDefinedP_cut hcut).symm⟩, memo)

/-- The walk of `allLevelParamsDefinedC` (the node is past the
cutoff: the wrapper and `enterLPD` test it). -/
@[specialize md] def allLevelParamsDefinedXP (params : @& List LevelParam)
    (memo : (MemoB0 (md := md)) (allLevelParamsDefinedP params)) (e : @& (Expr md))
    (hcut : e.hasLP = true) :
    Squash (ResB0 (allLevelParamsDefinedP params) e) :=
  match e with
  | .fvar _ ty .. =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    Squash.mk (⟨rt, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .app f a .. =>
    enterLPD params f memo (allLevelParamsDefinedXP params memo f)
      |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterLPD params a memo (allLevelParamsDefinedXP params memo a)
        |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [allLevelParamsDefinedP]; simp [hcut, ← hf, ← ha]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← hf]⟩, memo)
  | .lam ty body m .. =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLPD params body memo (allLevelParamsDefinedXP params memo body)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb && m.pw.paramsDefined params,
        by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .forallE ty body m .. =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLPD params body memo (allLevelParamsDefinedXP params memo body)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb && m.pw.paramsDefined params,
        by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .letE ty val body lmeta =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLPD params val memo (allLevelParamsDefinedXP params memo val)
        |>.lift fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterLPD params body memo (allLevelParamsDefinedXP params memo body)
          |>.lift fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hv, ← hb]⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hv]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .proj _ _ sub .. =>
    enterLPD params sub memo (allLevelParamsDefinedXP params memo sub)
      |>.lift fun (⟨rs, hs⟩, memo) =>
    Squash.mk (⟨rs, by rw [allLevelParamsDefinedP]; simp [hcut, ← hs]⟩, memo)
  | .bvar i => Squash.mk (leafLPD params (.bvar i) hcut rfl, memo)
  | .lit l => Squash.mk (leafLPD params (.lit l) hcut rfl, memo)
  | .sort u => Squash.mk (leafLPD params (.sort u) hcut rfl, memo)
  | .const n us => Squash.mk (leafLPD params (.const n us) hcut rfl, memo)

/-- Check whether `ps = [i, i + 1, ..., i + len - 1]`, returning `some (i + len)` if so.
In particular `paramsRangeLen? params 0 = some k` iff `params = [0, 1, ..., k - 1]`
(true for 100% of `.anon` declarations). -/
def paramsRangeLen? : @& List LevelParam → Nat → Option Nat
  | [], k => some k
  | p :: ps, k => if p == k then paramsRangeLen? ps (k + 1) else none

/-- Boolean check that `ps = [i, i + 1, ..., i + ps.length - 1]`. -/
@[inline] def paramsIsRange (ps : @& List LevelParam) (i : Nat) : Bool :=
  (paramsRangeLen? ps i).isSome

private theorem paramsRangeLen?_le : ∀ (ps : List LevelParam) (lo hi : Nat),
    paramsRangeLen? ps lo = some hi → lo ≤ hi
  | [], lo, hi, h => by simp [paramsRangeLen?] at h; omega
  | p :: ps, lo, hi, h => by
    rw [paramsRangeLen?] at h
    split at h
    · have := paramsRangeLen?_le ps (lo + 1) hi h; omega
    · cases h

private theorem paramsRangeLen?_mem : ∀ (ps : List LevelParam) (lo hi : Nat),
    paramsRangeLen? ps lo = some hi →
    ∀ (p : Nat), ps.contains p = decide (lo ≤ p ∧ p < hi)
  | [], lo, hi, h, p => by
    simp only [paramsRangeLen?, Option.some.injEq] at h
    subst h
    simp
  | a :: ps, lo, hi, h, p => by
    rw [paramsRangeLen?] at h
    split at h
    · rename_i heq
      have halo : a = lo := by simpa using heq
      subst halo
      have hle := paramsRangeLen?_le ps (a + 1) hi h
      have ih := paramsRangeLen?_mem ps (a + 1) hi h p
      rw [List.contains_cons, ih]
      by_cases hpa : p = a
      · subst hpa
        have hlt : p < hi := by omega
        simp [hlt]
      · have hpa' : (p == a) = false := by simpa [beq_eq_false_iff_ne] using hpa
        rw [hpa', Bool.false_or]
        by_cases hlt : a + 1 ≤ p ∧ p < hi
        · have hlt' : a ≤ p ∧ p < hi := ⟨Nat.le_of_succ_le hlt.1, hlt.2⟩
          simp [hlt, hlt']
        · have hlt' : ¬ (a ≤ p ∧ p < hi) := fun ⟨h1, h2⟩ =>
            hlt ⟨Nat.lt_of_le_of_ne h1 (Ne.symm hpa), h2⟩
          simp [hlt, hlt']
    · cases h

private theorem paramsRangeLen?_zero_contains {params : List LevelParam} {k : Nat}
    (h : paramsRangeLen? params 0 = some k) (p : LevelParam) :
    params.contains p = decide (p < k) := by
  rw [paramsRangeLen?_mem params 0 k h p]
  simp

private theorem allParamsDefined_of_not_hasParamData (params : List LevelParam) :
    ∀ u : Level, u.hasParamData = false → Level.allParamsDefined params u = true
  | .zero, _ => rfl
  | .param _, h => Bool.noConfusion h
  | .succ a, h => allParamsDefined_of_not_hasParamData params a h
  | .max a b, h => by
    have hab : a.hasParamData = false ∧ b.hasParamData = false := by
      simpa [Level.hasParamData] using h
    simp only [Level.allParamsDefined,
      allParamsDefined_of_not_hasParamData params a hab.1,
      allParamsDefined_of_not_hasParamData params b hab.2, Bool.and_self]
  | .imax a b, h => by
    have hab : a.hasParamData = false ∧ b.hasParamData = false := by
      simpa [Level.hasParamData] using h
    simp only [Level.allParamsDefined,
      allParamsDefined_of_not_hasParamData params a hab.1,
      allParamsDefined_of_not_hasParamData params b hab.2, Bool.and_self]

/-- O(1)-per-parameter level definedness when `params = [0, 1, ..., k - 1]`,
with an O(1) `!u.hasParamData` cutoff for closed ground levels. -/
def levelAllParamsLt (k : Nat) (u : @& Level) : Bool :=
  if !u.hasParamData then true else
  match u with
  | .zero => true
  | .succ a => levelAllParamsLt k a
  | .max a b | .imax a b => levelAllParamsLt k a && levelAllParamsLt k b
  | .param n => decide (n < k)

theorem levelAllParamsLt_eq {params : List LevelParam} {k : Nat}
    (h : paramsRangeLen? params 0 = some k) :
    ∀ u : Level, levelAllParamsLt k u = Level.allParamsDefined params u
  | .zero => rfl
  | .param n => by
    simp only [levelAllParamsLt, Level.hasParamData, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Level.allParamsDefined, paramsRangeLen?_zero_contains h]
  | .succ a => by
    rw [levelAllParamsLt]
    split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.succ a) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsLt_eq h a]
  | .max a b => by
    rw [levelAllParamsLt]
    split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.max a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsLt_eq h a, levelAllParamsLt_eq h b]
  | .imax a b => by
    rw [levelAllParamsLt]
    split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.imax a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsLt_eq h a, levelAllParamsLt_eq h b]

/-- Zero-closure list check for `levelAllParamsLt`. -/
def levelsAllParamsLt (k : Nat) : @& List Level → Bool
  | [] => true
  | u :: us => levelAllParamsLt k u && levelsAllParamsLt k us

theorem levelsAllParamsLt_eq {params : List LevelParam} {k : Nat}
    (h : paramsRangeLen? params 0 = some k) :
    ∀ us : List Level, levelsAllParamsLt k us = us.all (Level.allParamsDefined params)
  | [] => rfl
  | u :: us => by
    rw [levelsAllParamsLt, List.all_cons, levelAllParamsLt_eq h u, levelsAllParamsLt_eq h us]

/-- General level definedness with O(1) `!u.hasParamData` cutoff. -/
def levelAllParamsDef (params : @& List LevelParam) (u : @& Level) : Bool :=
  if !u.hasParamData then true else
  match u with
  | .zero => true
  | .succ a => levelAllParamsDef params a
  | .max a b | .imax a b => levelAllParamsDef params a && levelAllParamsDef params b
  | .param n => params.contains n

theorem levelAllParamsDef_eq (params : List LevelParam) :
    ∀ u : Level, levelAllParamsDef params u = Level.allParamsDefined params u
  | .zero => rfl
  | .param n => by simp [levelAllParamsDef, Level.hasParamData, Level.allParamsDefined]
  | .succ a => by
    rw [levelAllParamsDef]; split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.succ a) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsDef_eq params a]
  | .max a b => by
    rw [levelAllParamsDef]; split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.max a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsDef_eq params a, levelAllParamsDef_eq params b]
  | .imax a b => by
    rw [levelAllParamsDef]; split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.imax a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsDef_eq params a, levelAllParamsDef_eq params b]

/-- Zero-closure list check for `levelAllParamsDef`. -/
def levelsAllParamsDef (params : @& List LevelParam) : @& List Level → Bool
  | [] => true
  | u :: us => levelAllParamsDef params u && levelsAllParamsDef params us

theorem levelsAllParamsDef_eq (params : List LevelParam) :
    ∀ us : List Level, levelsAllParamsDef params us = us.all (Level.allParamsDefined params)
  | [] => rfl
  | u :: us => by
    rw [levelsAllParamsDef, List.all_cons, levelAllParamsDef_eq params u,
      levelsAllParamsDef_eq params us]

private theorem pw_paramsDefined_of_not_hasParams (params : List LevelParam) (pw : PropWhen)
    (h : pw.hasParams = false) : pw.paramsDefined params = true := by
  revert h
  refine pw.casesZ (motive := fun w => w.hasParams = false → w.paramsDefined params = true)
    (fun _ => by simp) (fun ps h => ?_)
  rw [PropWhen.hasParams_ifAllZero] at h
  have he : ps = [] := List.isEmpty_iff.mp (by simpa using h)
  subst he; simp

@[inline] def pwParamsDefinedFast (params : @& List LevelParam) (pw : @& PropWhen) : Bool :=
  if !pw.hasParams then true else pw.paramsDefined params

theorem pwParamsDefinedFast_eq (params : List LevelParam) (pw : PropWhen) :
    pwParamsDefinedFast params pw = pw.paramsDefined params := by
  unfold pwParamsDefinedFast
  cases h : pw.hasParams
  · simp [pw_paramsDefined_of_not_hasParams params pw h]
  · simp

private theorem tryBool_of_leaf_and {b1 b2 : Bool} (k : TryBool) (hk : k.Matches b2) :
    (if !b1 then TryBool.false else k).Matches (b1 && b2) := by
  cases b1
  · simp [TryBool.Matches]
  · simpa using hk

private theorem tryBool_of_leaf_and_comm {b1 b2 : Bool} (k : TryBool) (hk : k.Matches b1) :
    (if !b2 then TryBool.false else k).Matches (b1 && b2) := by
  rw [Bool.and_comm]
  exact tryBool_of_leaf_and k hk

private theorem tryBool_of_bool (b : Bool) :
    (if b then TryBool.true else TryBool.false).Matches b := by
  cases b <;> rfl

private theorem allLevelParamsDefinedP_fvar (params : List LevelParam) (idx : Nat) (ty : Expr md) :
    allLevelParamsDefinedP params (.fvar idx ty) = allLevelParamsDefinedP params ty := by
  rw [allLevelParamsDefinedP.eq_def]; split
  · rfl
  · rename_i hcut; simp only [hasLP_fvar] at hcut
    exact (allLevelParamsDefinedP_cut hcut).symm

private theorem allLevelParamsDefinedP_app (params : List LevelParam) (f a : Expr md) :
    allLevelParamsDefinedP params (.app f a) =
      (allLevelParamsDefinedP params f && allLevelParamsDefinedP params a) := by
  rw [allLevelParamsDefinedP.eq_def]; split
  · rfl
  · rename_i hcut; simp only [hasLP_app, Bool.or_eq_true, not_or] at hcut
    rw [allLevelParamsDefinedP_cut hcut.1, allLevelParamsDefinedP_cut hcut.2]; rfl

private theorem allLevelParamsDefinedP_lam (params : List LevelParam) (ty b : Expr md) (m : BinderMeta) :
    allLevelParamsDefinedP params (.lam ty b m) =
      (allLevelParamsDefinedP params ty && allLevelParamsDefinedP params b && m.pw.paramsDefined params) := by
  rw [allLevelParamsDefinedP.eq_def]; split
  · rfl
  · rename_i hcut; simp only [hasLP_lam, Bool.or_eq_true, not_or] at hcut
    have hpw : m.pw.hasParams = false := Bool.eq_false_iff.mpr hcut.2
    rw [allLevelParamsDefinedP_cut hcut.1.1, allLevelParamsDefinedP_cut hcut.1.2,
      pw_paramsDefined_of_not_hasParams params m.pw hpw]; rfl

private theorem allLevelParamsDefinedP_forallE (params : List LevelParam) (ty b : Expr md) (m : BinderMeta) :
    allLevelParamsDefinedP params (.forallE ty b m) =
      (allLevelParamsDefinedP params ty && allLevelParamsDefinedP params b && m.pw.paramsDefined params) := by
  rw [allLevelParamsDefinedP.eq_def]; split
  · rfl
  · rename_i hcut; simp only [hasLP_forallE, Bool.or_eq_true, not_or] at hcut
    have hpw : m.pw.hasParams = false := Bool.eq_false_iff.mpr hcut.2
    rw [allLevelParamsDefinedP_cut hcut.1.1, allLevelParamsDefinedP_cut hcut.1.2,
      pw_paramsDefined_of_not_hasParams params m.pw hpw]; rfl

private theorem allLevelParamsDefinedP_letE (params : List LevelParam) (ty v b : Expr md) (l : LetMeta) :
    allLevelParamsDefinedP params (.letE ty v b l) =
      (allLevelParamsDefinedP params ty && allLevelParamsDefinedP params v && allLevelParamsDefinedP params b) := by
  rw [allLevelParamsDefinedP.eq_def]; split
  · rfl
  · rename_i hcut; simp only [hasLP_letE, Bool.or_eq_true, not_or] at hcut
    rw [allLevelParamsDefinedP_cut hcut.1.1, allLevelParamsDefinedP_cut hcut.1.2,
      allLevelParamsDefinedP_cut hcut.2]; rfl

private theorem allLevelParamsDefinedP_proj (params : List LevelParam) (s : Key md) (i : Nat) (sub : Expr md) :
    allLevelParamsDefinedP params (.proj s i sub) = allLevelParamsDefinedP params sub := by
  rw [allLevelParamsDefinedP.eq_def]; split
  · rfl
  · rename_i hcut; simp only [hasLP_proj] at hcut
    exact (allLevelParamsDefinedP_cut hcut).symm

/-- Non-recursive or closed child evaluation for `tryAllLevelParamsDefinedLt`. -/
def leafOrClosedLPDLt (k : Nat) (e : @& Expr md) : Bool :=
  match e with
  | .sort u => if e.hasLP then levelAllParamsLt k u else true
  | .const _ us => if e.hasLP then levelsAllParamsLt k us else true
  | _ => true

private theorem leafOrClosedLPDLt_eq {params : List LevelParam} {k : Nat}
    (hr : paramsRangeLen? params 0 = some k) (e : Expr md)
    (hnl : isLiveCompoundLP e = false) :
    leafOrClosedLPDLt k e = allLevelParamsDefinedP params e := by
  cases e with
  | sort u =>
    simp only [leafOrClosedLPDLt]; rw [allLevelParamsDefinedP.eq_def]; split
    · exact levelAllParamsLt_eq hr u
    · rfl
  | const _ us =>
    simp only [leafOrClosedLPDLt]; rw [allLevelParamsDefinedP.eq_def]; split
    · exact levelsAllParamsLt_eq hr us
    · rfl
  | bvar _ | lit _ =>
    simp only [leafOrClosedLPDLt]; rw [allLevelParamsDefinedP.eq_def]; split <;> rfl
  | fvar _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    simp only [leafOrClosedLPDLt]
    exact (allLevelParamsDefinedP_cut (by simp [hasLP_eq_false_of_not_liveCompoundLP trivial hnl])).symm

/-- Single-pass budgeted zero-memo/zero-`Prod` walk for `allLevelParamsDefinedC`
when `params = [0..k-1]`. -/
@[specialize md] def tryAllLevelParamsDefinedLt (params : @& List LevelParam) (k : Nat)
    (e : @& Expr md) (budget : UInt32) : TryBool :=
  match e with
  | .sort u => if e.hasLP then (if levelAllParamsLt k u then .true else .false) else .true
  | .const _ us => if e.hasLP then (if levelsAllParamsLt k us then .true else .false) else .true
  | .fvar _ ty =>
    if isLiveCompoundLP ty then
      if budget == 0 then .bail else tryAllLevelParamsDefinedLt params k ty (budget - 1)
    else if leafOrClosedLPDLt k ty then .true else .false
  | .app f a =>
    let fLive := isLiveCompoundLP f
    let aLive := isLiveCompoundLP a
    if fLive then
      if aLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryAllLevelParamsDefinedLt params k f (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryAllLevelParamsDefinedLt params k a bs
      else
        if !leafOrClosedLPDLt k a then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefinedLt params k f (budget - 1)
    else if aLive then
      if !leafOrClosedLPDLt k f then .false
      else if budget == 0 then .bail
      else tryAllLevelParamsDefinedLt params k a (budget - 1)
    else
      if leafOrClosedLPDLt k f && leafOrClosedLPDLt k a then .true else .false
  | .lam ty body m | .forallE ty body m =>
    if !pwParamsDefinedFast params m.pw then .false
    else
      let tLive := isLiveCompoundLP ty
      let bLive := isLiveCompoundLP body
      if bLive then
        if tLive then
          if budget < 2 then .bail
          else
            let bs := budgetSmall budget
            match tryAllLevelParamsDefinedLt params k body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true => tryAllLevelParamsDefinedLt params k ty bs
        else
          if !leafOrClosedLPDLt k ty then .false
          else if budget == 0 then .bail
          else tryAllLevelParamsDefinedLt params k body (budget - 1)
      else if tLive then
        if !leafOrClosedLPDLt k body then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefinedLt params k ty (budget - 1)
      else
        if leafOrClosedLPDLt k ty && leafOrClosedLPDLt k body then .true else .false
  | .letE ty val body _ =>
    let tLive := isLiveCompoundLP ty
    let vLive := isLiveCompoundLP val
    let bLive := isLiveCompoundLP body
    if bLive then
      if vLive then
        if tLive then
          if budget < 3 then .bail
          else
            let bs := budgetSmall budget
            match tryAllLevelParamsDefinedLt params k body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true =>
              let bs2 := budgetSmall bs
              match tryAllLevelParamsDefinedLt params k val (bs - bs2) with
              | .false => .false
              | .bail => .bail
              | .true => tryAllLevelParamsDefinedLt params k ty bs2
        else
          if !leafOrClosedLPDLt k ty then .false
          else if budget < 2 then .bail
          else
            let bs := budgetSmall budget
            match tryAllLevelParamsDefinedLt params k body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true => tryAllLevelParamsDefinedLt params k val bs
      else if tLive then
        if !leafOrClosedLPDLt k val then .false
        else if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryAllLevelParamsDefinedLt params k body (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryAllLevelParamsDefinedLt params k ty bs
      else
        if !(leafOrClosedLPDLt k ty && leafOrClosedLPDLt k val) then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefinedLt params k body (budget - 1)
    else if vLive then
      if tLive then
        if !leafOrClosedLPDLt k body then .false
        else if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryAllLevelParamsDefinedLt params k val (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryAllLevelParamsDefinedLt params k ty bs
      else
        if !(leafOrClosedLPDLt k ty && leafOrClosedLPDLt k body) then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefinedLt params k val (budget - 1)
    else if tLive then
      if !(leafOrClosedLPDLt k val && leafOrClosedLPDLt k body) then .false
      else if budget == 0 then .bail
      else tryAllLevelParamsDefinedLt params k ty (budget - 1)
    else
      if leafOrClosedLPDLt k ty && leafOrClosedLPDLt k val && leafOrClosedLPDLt k body then .true else .false
  | .proj _ _ sub =>
    if isLiveCompoundLP sub then
      if budget == 0 then .bail else tryAllLevelParamsDefinedLt params k sub (budget - 1)
    else if leafOrClosedLPDLt k sub then .true else .false
  | .bvar _ | .lit _ => .true

private theorem tryAllLevelParamsDefinedLt_spec {params : List LevelParam} {k : Nat}
    (hr : paramsRangeLen? params 0 = some k) (e : Expr md) :
    ∀ (budget : UInt32),
      (tryAllLevelParamsDefinedLt params k e budget).Matches (allLevelParamsDefinedP params e) := by
  induction e with
  | sort u =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP.eq_def]
    split
    · dsimp only; rw [← levelAllParamsLt_eq hr u]; exact tryBool_of_bool _
    · rfl
  | const _ us =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP.eq_def]
    split
    · dsimp only; rw [← levelsAllParamsLt_eq hr us]; exact tryBool_of_bool _
    · rfl
  | bvar _ | lit _ =>
    intro budget
    simp only [tryAllLevelParamsDefinedLt, TryBool.Matches]
    rw [allLevelParamsDefinedP.eq_def]; split <;> rfl
  | fvar idx ty iht =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP_fvar]
    cases hty : isLiveCompoundLP ty <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPDLt_eq hr ty hty]; exact tryBool_of_bool _
    · split <;> first | trivial | exact iht (budget - 1)
  | app f a ihf iha =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP_app]
    cases hf : isLiveCompoundLP f <;> cases ha : isLiveCompoundLP a <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPDLt_eq hr f hf, ← leafOrClosedLPDLt_eq hr a ha]; exact tryBool_of_bool _
    · rw [← leafOrClosedLPDLt_eq hr f hf]
      exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact iha (budget - 1))
    · rw [← leafOrClosedLPDLt_eq hr a ha]
      exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact ihf (budget - 1))
    · split
      · trivial
      · exact tryBool_and_comb _ (ihf (budget - budgetSmall budget)) (iha (budgetSmall budget))
  | lam ty b m iht ihb =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP_lam, ← pwParamsDefinedFast_eq]
    cases hpw : pwParamsDefinedFast params m.pw
    · simp [TryBool.Matches]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      cases hb : isLiveCompoundLP b <;> cases ht : isLiveCompoundLP ty <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [← leafOrClosedLPDLt_eq hr ty ht, ← leafOrClosedLPDLt_eq hr b hb]; exact tryBool_of_bool _
      · rw [← leafOrClosedLPDLt_eq hr b hb]
        exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact iht (budget - 1))
      · rw [← leafOrClosedLPDLt_eq hr ty ht]
        exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihb (budget - 1))
      · split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget))
  | forallE ty b m iht ihb =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP_forallE, ← pwParamsDefinedFast_eq]
    cases hpw : pwParamsDefinedFast params m.pw
    · simp [TryBool.Matches]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      cases hb : isLiveCompoundLP b <;> cases ht : isLiveCompoundLP ty <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [← leafOrClosedLPDLt_eq hr ty ht, ← leafOrClosedLPDLt_eq hr b hb]; exact tryBool_of_bool _
      · rw [← leafOrClosedLPDLt_eq hr b hb]
        exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact iht (budget - 1))
      · rw [← leafOrClosedLPDLt_eq hr ty ht]
        exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihb (budget - 1))
      · split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget))
  | letE ty v b l iht ihv ihb =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP_letE]
    cases hb : isLiveCompoundLP b <;> cases hv : isLiveCompoundLP v <;>
      cases ht : isLiveCompoundLP ty <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPDLt_eq hr ty ht, ← leafOrClosedLPDLt_eq hr v hv,
        ← leafOrClosedLPDLt_eq hr b hb]; exact tryBool_of_bool _
    · rw [← leafOrClosedLPDLt_eq hr v hv, ← leafOrClosedLPDLt_eq hr b hb, Bool.and_assoc]
      exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact iht (budget - 1))
    · rw [← leafOrClosedLPDLt_eq hr ty ht, ← leafOrClosedLPDLt_eq hr b hb,
        show (leafOrClosedLPDLt k ty && allLevelParamsDefinedP params v && leafOrClosedLPDLt k b) =
          ((leafOrClosedLPDLt k ty && leafOrClosedLPDLt k b) && allLevelParamsDefinedP params v) by
          cases leafOrClosedLPDLt k ty <;> cases leafOrClosedLPDLt k b <;> simp]
      exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihv (budget - 1))
    · rw [← leafOrClosedLPDLt_eq hr b hb]
      exact tryBool_of_leaf_and_comm _ (by
        split
        · trivial
        · exact tryBool_and_comb_comm _ (ihv (budget - budgetSmall budget)) (iht (budgetSmall budget)))
    · rw [← leafOrClosedLPDLt_eq hr ty ht, ← leafOrClosedLPDLt_eq hr v hv]
      exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihb (budget - 1))
    · rw [← leafOrClosedLPDLt_eq hr v hv,
        show (allLevelParamsDefinedP params ty && leafOrClosedLPDLt k v && allLevelParamsDefinedP params b) =
          (leafOrClosedLPDLt k v && (allLevelParamsDefinedP params ty && allLevelParamsDefinedP params b)) by
          cases leafOrClosedLPDLt k v <;> simp]
      exact tryBool_of_leaf_and _ (by
        split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget)))
    · rw [← leafOrClosedLPDLt_eq hr ty ht, Bool.and_assoc]
      exact tryBool_of_leaf_and _ (by
        split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (ihv (budgetSmall budget)))
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget))
          (tryBool_and_comb_comm _ (ihv (budgetSmall budget - budgetSmall (budgetSmall budget)))
            (iht (budgetSmall (budgetSmall budget))))
  | proj s i sub ih =>
    intro budget
    rw [tryAllLevelParamsDefinedLt, allLevelParamsDefinedP_proj]
    cases hs : isLiveCompoundLP sub <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPDLt_eq hr sub hs]; exact tryBool_of_bool _
    · split <;> first | trivial | exact ih (budget - 1)

/-- Non-recursive or closed child evaluation for `tryAllLevelParamsDefined`. -/
def leafOrClosedLPD (params : @& List LevelParam) (e : @& Expr md) : Bool :=
  match e with
  | .sort u => if e.hasLP then levelAllParamsDef params u else true
  | .const _ us => if e.hasLP then levelsAllParamsDef params us else true
  | _ => true

private theorem leafOrClosedLPD_eq (params : List LevelParam) (e : Expr md)
    (hnl : isLiveCompoundLP e = false) :
    leafOrClosedLPD params e = allLevelParamsDefinedP params e := by
  cases e with
  | sort u =>
    simp only [leafOrClosedLPD]; rw [allLevelParamsDefinedP.eq_def]; split
    · exact levelAllParamsDef_eq params u
    · rfl
  | const _ us =>
    simp only [leafOrClosedLPD]; rw [allLevelParamsDefinedP.eq_def]; split
    · exact levelsAllParamsDef_eq params us
    · rfl
  | bvar _ | lit _ =>
    simp only [leafOrClosedLPD]; rw [allLevelParamsDefinedP.eq_def]; split <;> rfl
  | fvar _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    simp only [leafOrClosedLPD]
    exact (allLevelParamsDefinedP_cut (by simp [hasLP_eq_false_of_not_liveCompoundLP trivial hnl])).symm

/-- Single-pass budgeted zero-memo/zero-`Prod` walk for `allLevelParamsDefinedC`
(general `params`). -/
@[specialize md] def tryAllLevelParamsDefined (params : @& List LevelParam)
    (e : @& Expr md) (budget : UInt32) : TryBool :=
  match e with
  | .sort u => if e.hasLP then (if levelAllParamsDef params u then .true else .false) else .true
  | .const _ us => if e.hasLP then (if levelsAllParamsDef params us then .true else .false) else .true
  | .fvar _ ty =>
    if isLiveCompoundLP ty then
      if budget == 0 then .bail else tryAllLevelParamsDefined params ty (budget - 1)
    else if leafOrClosedLPD params ty then .true else .false
  | .app f a =>
    let fLive := isLiveCompoundLP f
    let aLive := isLiveCompoundLP a
    if fLive then
      if aLive then
        if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryAllLevelParamsDefined params f (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryAllLevelParamsDefined params a bs
      else
        if !leafOrClosedLPD params a then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefined params f (budget - 1)
    else if aLive then
      if !leafOrClosedLPD params f then .false
      else if budget == 0 then .bail
      else tryAllLevelParamsDefined params a (budget - 1)
    else
      if leafOrClosedLPD params f && leafOrClosedLPD params a then .true else .false
  | .lam ty body m | .forallE ty body m =>
    if !pwParamsDefinedFast params m.pw then .false
    else
      let tLive := isLiveCompoundLP ty
      let bLive := isLiveCompoundLP body
      if bLive then
        if tLive then
          if budget < 2 then .bail
          else
            let bs := budgetSmall budget
            match tryAllLevelParamsDefined params body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true => tryAllLevelParamsDefined params ty bs
        else
          if !leafOrClosedLPD params ty then .false
          else if budget == 0 then .bail
          else tryAllLevelParamsDefined params body (budget - 1)
      else if tLive then
        if !leafOrClosedLPD params body then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefined params ty (budget - 1)
      else
        if leafOrClosedLPD params ty && leafOrClosedLPD params body then .true else .false
  | .letE ty val body _ =>
    let tLive := isLiveCompoundLP ty
    let vLive := isLiveCompoundLP val
    let bLive := isLiveCompoundLP body
    if bLive then
      if vLive then
        if tLive then
          if budget < 3 then .bail
          else
            let bs := budgetSmall budget
            match tryAllLevelParamsDefined params body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true =>
              let bs2 := budgetSmall bs
              match tryAllLevelParamsDefined params val (bs - bs2) with
              | .false => .false
              | .bail => .bail
              | .true => tryAllLevelParamsDefined params ty bs2
        else
          if !leafOrClosedLPD params ty then .false
          else if budget < 2 then .bail
          else
            let bs := budgetSmall budget
            match tryAllLevelParamsDefined params body (budget - bs) with
            | .false => .false
            | .bail => .bail
            | .true => tryAllLevelParamsDefined params val bs
      else if tLive then
        if !leafOrClosedLPD params val then .false
        else if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryAllLevelParamsDefined params body (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryAllLevelParamsDefined params ty bs
      else
        if !(leafOrClosedLPD params ty && leafOrClosedLPD params val) then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefined params body (budget - 1)
    else if vLive then
      if tLive then
        if !leafOrClosedLPD params body then .false
        else if budget < 2 then .bail
        else
          let bs := budgetSmall budget
          match tryAllLevelParamsDefined params val (budget - bs) with
          | .false => .false
          | .bail => .bail
          | .true => tryAllLevelParamsDefined params ty bs
      else
        if !(leafOrClosedLPD params ty && leafOrClosedLPD params body) then .false
        else if budget == 0 then .bail
        else tryAllLevelParamsDefined params val (budget - 1)
    else if tLive then
      if !(leafOrClosedLPD params val && leafOrClosedLPD params body) then .false
      else if budget == 0 then .bail
      else tryAllLevelParamsDefined params ty (budget - 1)
    else
      if leafOrClosedLPD params ty && leafOrClosedLPD params val && leafOrClosedLPD params body then .true else .false
  | .proj _ _ sub =>
    if isLiveCompoundLP sub then
      if budget == 0 then .bail else tryAllLevelParamsDefined params sub (budget - 1)
    else if leafOrClosedLPD params sub then .true else .false
  | .bvar _ | .lit _ => .true

private theorem tryAllLevelParamsDefined_spec (params : List LevelParam) (e : Expr md) :
    ∀ (budget : UInt32),
      (tryAllLevelParamsDefined params e budget).Matches (allLevelParamsDefinedP params e) := by
  induction e with
  | sort u =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP.eq_def]
    split
    · dsimp only; rw [← levelAllParamsDef_eq params u]; exact tryBool_of_bool _
    · rfl
  | const _ us =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP.eq_def]
    split
    · dsimp only; rw [← levelsAllParamsDef_eq params us]; exact tryBool_of_bool _
    · rfl
  | bvar _ | lit _ =>
    intro budget
    simp only [tryAllLevelParamsDefined, TryBool.Matches]
    rw [allLevelParamsDefinedP.eq_def]; split <;> rfl
  | fvar idx ty iht =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP_fvar]
    cases hty : isLiveCompoundLP ty <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPD_eq params ty hty]; exact tryBool_of_bool _
    · split <;> first | trivial | exact iht (budget - 1)
  | app f a ihf iha =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP_app]
    cases hf : isLiveCompoundLP f <;> cases ha : isLiveCompoundLP a <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPD_eq params f hf, ← leafOrClosedLPD_eq params a ha]; exact tryBool_of_bool _
    · rw [← leafOrClosedLPD_eq params f hf]
      exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact iha (budget - 1))
    · rw [← leafOrClosedLPD_eq params a ha]
      exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact ihf (budget - 1))
    · split
      · trivial
      · exact tryBool_and_comb _ (ihf (budget - budgetSmall budget)) (iha (budgetSmall budget))
  | lam ty b m iht ihb =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP_lam, ← pwParamsDefinedFast_eq]
    cases hpw : pwParamsDefinedFast params m.pw
    · simp [TryBool.Matches]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      cases hb : isLiveCompoundLP b <;> cases ht : isLiveCompoundLP ty <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [← leafOrClosedLPD_eq params ty ht, ← leafOrClosedLPD_eq params b hb]; exact tryBool_of_bool _
      · rw [← leafOrClosedLPD_eq params b hb]
        exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact iht (budget - 1))
      · rw [← leafOrClosedLPD_eq params ty ht]
        exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihb (budget - 1))
      · split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget))
  | forallE ty b m iht ihb =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP_forallE, ← pwParamsDefinedFast_eq]
    cases hpw : pwParamsDefinedFast params m.pw
    · simp [TryBool.Matches]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      cases hb : isLiveCompoundLP b <;> cases ht : isLiveCompoundLP ty <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [← leafOrClosedLPD_eq params ty ht, ← leafOrClosedLPD_eq params b hb]; exact tryBool_of_bool _
      · rw [← leafOrClosedLPD_eq params b hb]
        exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact iht (budget - 1))
      · rw [← leafOrClosedLPD_eq params ty ht]
        exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihb (budget - 1))
      · split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget))
  | letE ty v b l iht ihv ihb =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP_letE]
    cases hb : isLiveCompoundLP b <;> cases hv : isLiveCompoundLP v <;>
      cases ht : isLiveCompoundLP ty <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPD_eq params ty ht, ← leafOrClosedLPD_eq params v hv,
        ← leafOrClosedLPD_eq params b hb]; exact tryBool_of_bool _
    · rw [← leafOrClosedLPD_eq params v hv, ← leafOrClosedLPD_eq params b hb, Bool.and_assoc]
      exact tryBool_of_leaf_and_comm _ (by split <;> first | trivial | exact iht (budget - 1))
    · rw [← leafOrClosedLPD_eq params ty ht, ← leafOrClosedLPD_eq params b hb,
        show (leafOrClosedLPD params ty && allLevelParamsDefinedP params v && leafOrClosedLPD params b) =
          ((leafOrClosedLPD params ty && leafOrClosedLPD params b) && allLevelParamsDefinedP params v) by
          cases leafOrClosedLPD params ty <;> cases leafOrClosedLPD params b <;> simp]
      exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihv (budget - 1))
    · rw [← leafOrClosedLPD_eq params b hb]
      exact tryBool_of_leaf_and_comm _ (by
        split
        · trivial
        · exact tryBool_and_comb_comm _ (ihv (budget - budgetSmall budget)) (iht (budgetSmall budget)))
    · rw [← leafOrClosedLPD_eq params ty ht, ← leafOrClosedLPD_eq params v hv]
      exact tryBool_of_leaf_and _ (by split <;> first | trivial | exact ihb (budget - 1))
    · rw [← leafOrClosedLPD_eq params v hv,
        show (allLevelParamsDefinedP params ty && leafOrClosedLPD params v && allLevelParamsDefinedP params b) =
          (leafOrClosedLPD params v && (allLevelParamsDefinedP params ty && allLevelParamsDefinedP params b)) by
          cases leafOrClosedLPD params v <;> simp]
      exact tryBool_of_leaf_and _ (by
        split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (iht (budgetSmall budget)))
    · rw [← leafOrClosedLPD_eq params ty ht, Bool.and_assoc]
      exact tryBool_of_leaf_and _ (by
        split
        · trivial
        · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget)) (ihv (budgetSmall budget)))
    · split
      · trivial
      · exact tryBool_and_comb_comm _ (ihb (budget - budgetSmall budget))
          (tryBool_and_comb_comm _ (ihv (budgetSmall budget - budgetSmall (budgetSmall budget)))
            (iht (budgetSmall (budgetSmall budget))))
  | proj s i sub ih =>
    intro budget
    rw [tryAllLevelParamsDefined, allLevelParamsDefinedP_proj]
    cases hs : isLiveCompoundLP sub <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [← leafOrClosedLPD_eq params sub hs]; exact tryBool_of_bool _
    · split <;> first | trivial | exact ih (budget - 1)

/-- Non-compound child of `allLevelParamsDefinedLtSt` using O(1) `n < k`. -/
@[inline] def leafLPDLt (params : @& List LevelParam) (k : Nat)
    (hrange : paramsRangeLen? params 0 = some k) (e : @& Expr md)
    (hcut : e.hasLP = true) (hc : (!isCompoundF e) = true) :
    { r : Bool // r = allLevelParamsDefinedP params e } :=
  match e with
  | .bvar .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .lit .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .sort u .. =>
    ⟨levelAllParamsLt k u, by rw [allLevelParamsDefinedP]; simp [hcut, levelAllParamsLt_eq hrange]⟩
  | .const _ us .. =>
    ⟨levelsAllParamsLt k us, by rw [allLevelParamsDefinedP]; simp [hcut, levelsAllParamsLt_eq hrange]⟩
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by simp [isCompoundF])

@[inline] def enterLPDLtSt (params : @& List LevelParam) (k : Nat)
    (hrange : paramsRangeLen? params 0 = some k) (e : @& Expr md)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e))
    (rec : (hcut : e.hasLP = true) →
      Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0)) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  if hcut : e.hasLP = true then
    if hc : !isCompoundF e then
      match leafLPDLt params k hrange e hcut hc with
      | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
      | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e 0 fun _ => rec hcut
  else Squash.mk (BoolSt.ofMemo memo (allLevelParamsDefinedP_cut hcut))

/-- Zero-`Prod` `BoolSt` DAG walk for `allLevelParamsDefinedC` when `params = [0..k-1]`. -/
@[specialize md] def allLevelParamsDefinedLtSt (params : @& List LevelParam) (k : Nat)
    (hrange : paramsRangeLen? params 0 = some k)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e)) (e : @& Expr md)
    (hcut : e.hasLP = true) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  match e with
  | .fvar _ ty .. =>
    BoolSt.map (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
  | .app f a .. =>
    BoolSt.andThen (enterLPDLtSt params k hrange f memo (allLevelParamsDefinedLtSt params k hrange memo f))
      (fun hf => by rw [allLevelParamsDefinedP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterLPDLtSt params k hrange a memo (allLevelParamsDefinedLtSt params k hrange memo a))
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
  | .lam ty body m .. =>
    BoolSt.andThen (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDLtSt params k hrange body memo (allLevelParamsDefinedLtSt params k hrange memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .forallE ty body m .. =>
    BoolSt.andThen (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDLtSt params k hrange body memo (allLevelParamsDefinedLtSt params k hrange memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .letE ty val body _ =>
    BoolSt.andThen (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDLtSt params k hrange val memo (allLevelParamsDefinedLtSt params k hrange memo val))
      (fun hv => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterLPDLtSt params k hrange body memo (allLevelParamsDefinedLtSt params k hrange memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterLPDLtSt params k hrange sub memo (allLevelParamsDefinedLtSt params k hrange memo sub))
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
  | .bvar i =>
    match leafLPDLt params k hrange (.bvar i) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .lit l =>
    match leafLPDLt params k hrange (.lit l) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .sort u =>
    match leafLPDLt params k hrange (.sort u) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .const n us =>
    match leafLPDLt params k hrange (.const n us) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)

@[inline] def enterLPDSt (params : @& List LevelParam) (e : @& Expr md)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e))
    (rec : (hcut : e.hasLP = true) →
      Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0)) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  if hcut : e.hasLP = true then
    if hc : !isCompoundF e then
      match leafLPD params e hcut hc with
      | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
      | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e 0 fun _ => rec hcut
  else Squash.mk (BoolSt.ofMemo memo (allLevelParamsDefinedP_cut hcut))

/-- Zero-`Prod` `BoolSt` DAG walk for `allLevelParamsDefinedC` (general `params`). -/
@[specialize md] def allLevelParamsDefinedSt (params : @& List LevelParam)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e)) (e : @& Expr md)
    (hcut : e.hasLP = true) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  match e with
  | .fvar _ ty .. =>
    BoolSt.map (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
  | .app f a .. =>
    BoolSt.andThen (enterLPDSt params f memo (allLevelParamsDefinedSt params memo f))
      (fun hf => by rw [allLevelParamsDefinedP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterLPDSt params a memo (allLevelParamsDefinedSt params memo a))
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
  | .lam ty body m .. =>
    BoolSt.andThen (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDSt params body memo (allLevelParamsDefinedSt params memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .forallE ty body m .. =>
    BoolSt.andThen (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDSt params body memo (allLevelParamsDefinedSt params memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .letE ty val body _ =>
    BoolSt.andThen (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDSt params val memo (allLevelParamsDefinedSt params memo val))
      (fun hv => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterLPDSt params body memo (allLevelParamsDefinedSt params memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterLPDSt params sub memo (allLevelParamsDefinedSt params memo sub))
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
  | .bvar i =>
    match leafLPD params (.bvar i) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .lit l =>
    match leafLPD params (.lit l) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .sort u =>
    match leafLPD params (.sort u) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .const n us =>
    match leafLPD params (.const n us) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)

@[noinline] def allLevelParamsDefinedDispatch (params : @& List LevelParam)
    (e : @& Expr md) (hcut : e.hasLP = true) : Bool :=
  match hrange : paramsRangeLen? params 0 with
  | some k =>
    match e with
    | .sort u => levelAllParamsLt k u
    | .const _ us => levelsAllParamsLt k us
    | e' =>
      match tryAllLevelParamsDefinedLt params k e' smallBoolWalkBudget with
      | .false => false
      | .true => true
      | .bail => resBoolSt (allLevelParamsDefinedLtSt params k hrange .empty e' hcut)
  | none =>
    match e with
    | .sort u => levelAllParamsDef params u
    | .const _ us => levelsAllParamsDef params us
    | e' =>
      match tryAllLevelParamsDefined params e' smallBoolWalkBudget with
      | .false => false
      | .true => true
      | .bail => resBoolSt (allLevelParamsDefinedSt params .empty e' hcut)

private theorem tryBoolDispatch_eq {r : TryBool} {b fb : Bool} :
    r.Matches b → fb = b →
    (match r with | .false => false | .true => true | .bail => fb) = b := by
  cases r with
  | false => intro h _; exact h.symm
  | true => intro h _; exact h.symm
  | bail => intro _ hfb; exact hfb

theorem allLevelParamsDefinedDispatch_eq (params : List LevelParam) (e : Expr md)
    (hcut : e.hasLP = true) :
    allLevelParamsDefinedDispatch params e hcut = allLevelParamsDefinedP params e := by
  unfold allLevelParamsDefinedDispatch
  split
  · rename_i k hrange
    cases e with
    | sort u =>
      dsimp only
      rw [allLevelParamsDefinedP, ite_eq_left hcut, levelAllParamsLt_eq hrange]
    | const _ us =>
      dsimp only
      rw [allLevelParamsDefinedP, ite_eq_left hcut, levelsAllParamsLt_eq hrange]
    | bvar _ | lit _ => simp at hcut
    | _ =>
      dsimp only
      refine tryBoolDispatch_eq ?_ (resBoolSt_eq _)
      exact tryAllLevelParamsDefinedLt_spec hrange _ smallBoolWalkBudget
  · cases e with
    | sort u =>
      dsimp only
      rw [allLevelParamsDefinedP, ite_eq_left hcut, levelAllParamsDef_eq params]
    | const _ us =>
      dsimp only
      rw [allLevelParamsDefinedP, ite_eq_left hcut, levelsAllParamsDef_eq params]
    | bvar _ | lit _ => simp at hcut
    | _ =>
      dsimp only
      refine tryBoolDispatch_eq ?_ (resBoolSt_eq _)
      exact tryAllLevelParamsDefined_spec params _ smallBoolWalkBudget

/-- The cached `Expr.allLevelParamsDefined params`: cutoff, O(1) `[0..k-1]` range
fast path, single-pass budgeted fast path, else zero-`Prod` `BoolSt` DAG walk. -/
@[inline] def allLevelParamsDefinedC (params : @& List LevelParam) (e : @& Expr md) : Bool :=
  if hcut : e.hasLP = true then
    resBool (M := Unit) (Squash.mk (⟨allLevelParamsDefinedDispatch params e hcut,
      allLevelParamsDefinedDispatch_eq params e hcut⟩, ()))
  else true

end Ix.Kernel.Expr
