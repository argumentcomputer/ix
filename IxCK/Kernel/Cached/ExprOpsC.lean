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

/-- The nodes a `Bool` memo entry can save a descent of: the compound
nodes, and `fvar` — every walk of this section descends into the
ANNOTATION, so the cached fvar range does not decide an `fvar` node. -/
@[inline] def isCompoundF : Expr md → Bool
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. | .fvar .. => true
  | _ => false

/-- 1-instruction tag check (`tag != 0`): equivalent to `isCompound` whenever
`!(bvarOfData e.data ≤ d)` (since `.fvar`/`.sort`/`.const`/`.lit` have `bvarOfData == 0`). -/
@[inline] def isNotBVar : @& Expr md → Bool
  | .bvar _ => false
  | _ => true

/-- 1-instruction tag check (`tag != 1`): equivalent to `isCompound` whenever
`!(fvarOfData e.data ≤ d)` (since `.bvar`/`.sort`/`.const`/`.lit` have `fvarOfData == 0`). -/
@[inline] def isNotFVar : @& Expr md → Bool
  | .fvar _ _ => false
  | _ => true

/-- 2-tag check (`tag != 2 && tag != 3`): equivalent to `isCompoundF` whenever `e.hasLP = true`. -/
@[inline] def isNotSortOrConst : @& Expr md → Bool
  | .sort _ | .const _ _ => false
  | _ => true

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

/-- Full-avalanche 64-bit hash of `(addr, c)` with unboxed `UInt64` cursor. -/
@[inline] def pkeyHashU (addr : USize) (cU : UInt64) : UInt64 :=
  let x := (addr.toUInt64 >>> 3) ^^^ (cU * 0x9e3779b97f4a7c15)
  let x := x * 0xbf58476d1ce4e5b9
  x ^^^ (x >>> 32) ^^^ (x >>> 16)

/-- Full-avalanche 64-bit hash of `(addr, c)` with uniform entropy in the high
and low bits for power-of-2 bitmask open addressing. -/
@[inline] def pkeyHash (addr : USize) (c : Nat) : UInt64 :=
  pkeyHashU addr (UInt64.ofNat c)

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

/-! ### Unboxed fixnum slot packing for dense-indexed flat tables

Python-`dict` / Rust-`IndexMap` layout:
- `slots : Array Nat`: power-of-2 hash table where scalar `0` = empty and every
  occupied slot is an unboxed tagged fixnum `< 2^62` (zero `m_rc`, zero
  `lean_dec_ref_cold` / `lean_del_core_other` on table drop).
- `nodes` (and `vals` for `FlatTab`): dense `Array.push`-only arrays of length
  `count` with **zero `dummyExpr` padding** and **zero `get!`**.
- Rehash allocates ONLY a fresh scalar `slots : Array Nat` and scatters non-zero
  packed scalars without ever touching, copying, or RC-bumping `nodes` or `vals`. -/

theorem uint64_and_1048575 (x : UInt64) : (x &&& 1048575).toNat = x.toNat % 1048576 := by
  rw [UInt64.toNat_and]
  have h1 : (1048575 : UInt64).toNat = 2 ^ 20 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

theorem uint64_and_1 (x : UInt64) : (x &&& 1).toNat = x.toNat % 2 := by
  rw [UInt64.toNat_and]
  have h1 : (1 : UInt64).toNat = 2 ^ 1 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

theorem uint64_shr_20 (x : UInt64) : (x >>> 20).toNat = x.toNat / 1048576 := by
  rw [UInt64.toNat_shiftRight]
  have h : (20 : UInt64).toNat % 64 = 20 := by decide
  rw [h, Nat.shiftRight_eq_div_pow]

theorem uint64_shr_21 (x : UInt64) : (x >>> 21).toNat = x.toNat / 2097152 := by
  rw [UInt64.toNat_shiftRight]
  have h : (21 : UInt64).toNat % 64 = 21 := by decide
  rw [h, Nat.shiftRight_eq_div_pow]

/-- Pack top 26 bits of `hkey` + 16-bit depth `cU` (`cU < 65536`) into a 42-bit
`UInt64` metadata word (`< 2^42`). Bucket start index is `(meta20U >>> 16).toUSize`. -/
@[inline] def packFlatMetaU (hkey : UInt64) (cU : UInt64) : UInt64 :=
  ((hkey >>> 38) <<< 16) + cU

/-- Pack 42-bit `meta20U` + 20-bit dense `(dIdx + 1)` (`dIdx < 1048575`) into a
62-bit `UInt64` (`< 2^62`, always `≠ 0` and unboxed as `Nat`). -/
@[inline] def packFlatSlotU (meta20U : UInt64) (dIdxU : UInt64) : UInt64 :=
  (meta20U <<< 20) + (dIdxU + 1)

/-- Dense array index encoded in a `FlatTab` / `FlatTrueTab` slot (erased in `Prop`). -/
@[inline] def flatSlotIdx (slot : Nat) : Nat := (slot % 1048576) - 1

/-- Depth encoded in a `FlatTab` / `FlatTrueTab` slot (erased in `Prop`). -/
@[inline] def flatSlotDepth (slot : Nat) : Nat := (slot / 1048576) % 65536

/-- 42-bit metadata word encoded in a `FlatTab` / `FlatTrueTab` slot (erased in `Prop`). -/
@[inline] def flatSlotMeta (slot : Nat) : Nat := slot / 1048576

theorem packFlatMetaU_toNat {hkey cU : UInt64} (hc : cU.toNat < 65536) :
    (packFlatMetaU hkey cU).toNat = (hkey >>> 38).toNat * 65536 + cU.toNat := by
  have hh : (hkey >>> 38).toNat < 2 ^ 26 := by
    rw [UInt64.toNat_shiftRight]
    have hlt := hkey.toNat_lt
    have : (38 : UInt64).toNat % 64 = 38 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
    omega
  have hsl : ((hkey >>> 38) <<< 16).toNat = (hkey >>> 38).toNat * 65536 := by
    rw [UInt64.toNat_shiftLeft]
    have : (16 : UInt64).toNat % 64 = 16 := by decide
    rw [this, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  unfold packFlatMetaU
  rw [UInt64.toNat_add, hsl, Nat.mod_eq_of_lt (by omega)]

theorem packFlatMetaU_lt {hkey cU : UInt64} (hc : cU.toNat < 65536) :
    (packFlatMetaU hkey cU).toNat < 2 ^ 42 := by
  have hh : (hkey >>> 38).toNat < 2 ^ 26 := by
    rw [UInt64.toNat_shiftRight]
    have hlt := hkey.toNat_lt
    have : (38 : UInt64).toNat % 64 = 38 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
    omega
  rw [packFlatMetaU_toNat hc]; omega

theorem packFlatMetaU_depth {hkey cU : UInt64} (hc : cU.toNat < 65536) :
    (packFlatMetaU hkey cU).toNat % 65536 = cU.toNat := by
  rw [packFlatMetaU_toNat hc]; omega

theorem packFlatSlotU_toNat {meta20U dIdxU : UInt64}
    (hm : meta20U.toNat < 2 ^ 42) (hd : dIdxU.toNat < 1048575) :
    (packFlatSlotU meta20U dIdxU).toNat = meta20U.toNat * 1048576 + (dIdxU.toNat + 1) := by
  have hsl : (meta20U <<< 20).toNat = meta20U.toNat * 1048576 := by
    rw [UInt64.toNat_shiftLeft]
    have : (20 : UInt64).toNat % 64 = 20 := by decide
    rw [this, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hinc : (dIdxU + 1).toNat = dIdxU.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  unfold packFlatSlotU
  rw [UInt64.toNat_add, hsl, hinc, Nat.mod_eq_of_lt (by omega)]

/-- Dense-indexed flat open-addressed substitution memo table (Python-`dict` /
Rust-`IndexMap` layout):
- `slots : Array Nat`: power-of-2 hash table of unboxed `< 2^62` scalars (`0` = empty;
  occupied = `26b hash | 16b depth | 20b (denseIdx + 1)`)
- `nodes`, `vals : Array (Expr md)`: dense `Array.push`-only arrays (`size = count`),
  ZERO `dummyExpr` padding, ZERO `get!`, untouched on rehash. -/
structure FlatTab (s : Expr md → Nat → Expr md) where
  slots : Array Nat
  nodes : Array (Expr md)
  vals : Array (Expr md)
  mask : USize
  hmask : mask.toNat + 1 = slots.size
  hmaskLt : mask.toNat + 1 < USize.size
  hvals : vals.size = nodes.size
  hinv : ∀ (i : Nat) (hi : i < slots.size), slots[i] ≠ 0 →
    slots[i] < 4611686018427387904 ∧
    0 < slots[i] % 1048576 ∧
    flatSlotIdx slots[i] < nodes.size ∧
    ∀ (hd : flatSlotIdx slots[i] < nodes.size),
      vals[flatSlotIdx slots[i]]'(hvals ▸ hd) =
        s (nodes[flatSlotIdx slots[i]]'hd) (flatSlotDepth slots[i])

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

theorem bvarB_eq_of_bvarOfData_lt {e : Expr md}
    (hns : bvarOfData e.data < 32767) : e.bvarB = (bvarOfData e.data).toNat := by
  have hlt : e.bvarBRaw < 32767 := UInt64.lt_iff_toNat_lt.mp hns
  have hne : (e.bvarBRaw == satRange) = false := by
    simp only [beq_eq_false_iff_ne, satRange]; omega
  show (if e.bvarBRaw == satRange then bvarBoundMemo e else e.bvarBRaw) = (bvarOfData e.data).toNat
  rw [hne]; rfl

theorem uint64_add_one_toNat_lt32 {d : UInt64} (hd : d < 4294967295) :
    (d + 1).toNat = d.toNat + 1 := by
  have hlt : d.toNat < 4294967295 := by
    have := UInt64.lt_iff_toNat_lt.mp hd
    have h4 : (4294967295 : UInt64).toNat = 4294967295 := by decide
    omega
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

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

/-- Cold-path `UInt64` saturation fallback for `bvarLeDecU` (avoids `uint64_to_nat` in hot callers). -/
@[noinline, specialize md] def bvarLeSlowU (e : @& Expr md) (d : UInt64) : Decidable (e.bvarB ≤ d.toNat) :=
  bvarLeSlow e d.toNat

/-- Unboxed `UInt64` cursor version of `bvarLeDec`: 2 register comparisons (`raw < 32767`
and `raw ≤ d`), works for all `d : UInt64` with zero `Nat` conversion on unsaturated nodes. -/
@[inline, specialize md] def bvarLeDecU (e : @& Expr md) (d : UInt64) : Decidable (e.bvarB ≤ d.toNat) :=
  let raw := bvarOfData e.data
  if hns : raw < 32767 then
    if hle : raw ≤ d then
      isTrue (by rw [bvarB_eq_of_bvarOfData_lt hns]; exact UInt64.le_iff_toNat_le.mp hle)
    else
      isFalse (by rw [bvarB_eq_of_bvarOfData_lt hns]; intro h; exact hle (UInt64.le_iff_toNat_le.mpr h))
  else
    bvarLeSlowU e d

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

/-- Unboxed `UInt64` cursor version of `fvarLeDec`: single `UInt64` comparison when `dU < 32767`. -/
@[inline, specialize md] def fvarLeDecU (e : @& Expr md) (dU : UInt64) (hd : dU.toNat < 32767) :
    Decidable (e.fvarB ≤ dU.toNat) :=
  if hle : fvarOfData e.data ≤ dU then
    isTrue ((fvarB_le_iff_of_lt hd).mp hle)
  else
    isFalse (fun h => hle ((fvarB_le_iff_of_lt hd).mpr h))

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

/-- Zero-alloc pointer-only equality check for 1 child. On pointer mismatch (`pa != pa'`)
it jumps straight to `onDiff ()` without calling structural equality; on pointer match
(`pa == pa'`) `dec` hits its `withPtrEq` fast path in 1 instruction. -/
@[inline] def reusePtr1 {α γ : Type} {y : γ}
    (a a' : @& α) (dec : (x z : @& α) → Decidable (x = z))
    (onSame : a' = a → { r : γ // r = y }) (onDiff : Unit → { r : γ // r = y }) :
    { r : γ // r = y } :=
  have eqSub : ∀ (p q : { r : γ // r = y }), p = q :=
    fun ⟨_, h₁⟩ ⟨_, h₂⟩ => Subtype.ext (h₁.trans h₂.symm)
  withPtrAddr a (fun pa =>
    withPtrAddr a' (fun pa' =>
      if pa == pa' then
        match dec a' a with
        | isTrue h => onSame h
        | isFalse _ => onDiff ()
      else onDiff ())
    (fun _ _ => eqSub _ _))
  (fun _ _ => eqSub _ _)

/-- Zero-alloc pointer-only equality check for 2 children (flat `&&` condition avoids
nested `onDiff` duplication in LCNF/C). -/
@[inline] def reusePtr2 {α₁ α₂ γ : Type} {y : γ}
    (a a' : @& α₁) (b b' : @& α₂)
    (dec₁ : (x z : @& α₁) → Decidable (x = z))
    (dec₂ : (x z : @& α₂) → Decidable (x = z))
    (onSame : a' = a → b' = b → { r : γ // r = y }) (onDiff : Unit → { r : γ // r = y }) :
    { r : γ // r = y } :=
  have eqSub : ∀ (p q : { r : γ // r = y }), p = q :=
    fun ⟨_, h₁⟩ ⟨_, h₂⟩ => Subtype.ext (h₁.trans h₂.symm)
  withPtrAddr a (fun pa =>
    withPtrAddr a' (fun pa' =>
      withPtrAddr b (fun pb =>
        withPtrAddr b' (fun pb' =>
          if pa == pa' && pb == pb' then
            match dec₁ a' a, dec₂ b' b with
            | isTrue h₁, isTrue h₂ => onSame h₁ h₂
            | _, _ => onDiff ()
          else onDiff ())
        (fun _ _ => eqSub _ _))
      (fun _ _ => eqSub _ _))
    (fun _ _ => eqSub _ _))
  (fun _ _ => eqSub _ _)

/-- Zero-alloc pointer-only equality check for 3 children (flat `&&` condition avoids
nested `onDiff` duplication in LCNF/C). -/
@[inline] def reusePtr3 {α₁ α₂ α₃ γ : Type} {y : γ}
    (a a' : @& α₁) (b b' : @& α₂) (c c' : @& α₃)
    (dec₁ : (x z : @& α₁) → Decidable (x = z))
    (dec₂ : (x z : @& α₂) → Decidable (x = z))
    (dec₃ : (x z : @& α₃) → Decidable (x = z))
    (onSame : a' = a → b' = b → c' = c → { r : γ // r = y })
    (onDiff : Unit → { r : γ // r = y }) : { r : γ // r = y } :=
  have eqSub : ∀ (p q : { r : γ // r = y }), p = q :=
    fun ⟨_, h₁⟩ ⟨_, h₂⟩ => Subtype.ext (h₁.trans h₂.symm)
  withPtrAddr a (fun pa =>
    withPtrAddr a' (fun pa' =>
      withPtrAddr b (fun pb =>
        withPtrAddr b' (fun pb' =>
          withPtrAddr c (fun pc =>
            withPtrAddr c' (fun pc' =>
              if pa == pa' && pb == pb' && pc == pc' then
                match dec₁ a' a, dec₂ b' b, dec₃ c' c with
                | isTrue h₁, isTrue h₂, isTrue h₃ => onSame h₁ h₂ h₃
                | _, _, _ => onDiff ()
              else onDiff ())
            (fun _ _ => eqSub _ _))
          (fun _ _ => eqSub _ _))
        (fun _ _ => eqSub _ _))
      (fun _ _ => eqSub _ _))
    (fun _ _ => eqSub _ _))
  (fun _ _ => eqSub _ _)

/-- Pointer-preserving `Level.subst.go`: returns `orig` (zero alloc, same pointer!)
when `n ∉ ks` OR when `n` maps to `.param n` (partial identity substitution), and
returns `v` directly (zero `.param` reallocation) otherwise. -/
def levelSubstGoReuse (ks : @& List LevelParam) (us : @& List Level)
    (orig : @& Level) (n : LevelParam) (horig : orig = .param n) :
    { r : Level // r = Level.subst.go ks us n } :=
  match ks, us with
  | k :: ks, v :: us =>
    if hk : k = n then
      match hv : v with
      | .param m =>
        if hm : m = n then
          ⟨orig, by rw [Level.subst.go, ite_eq_left hk, horig, hm]⟩
        else
          ⟨v, by rw [Level.subst.go, ite_eq_left hk, hv]⟩
      | _ => ⟨v, by rw [Level.subst.go, ite_eq_left hk, hv]⟩
    else
      let ⟨r, hr⟩ := levelSubstGoReuse ks us orig n horig
      ⟨r, by rw [Level.subst.go, ite_eq_right hk, hr]⟩
  | [], _ => ⟨orig, by rw [horig]; rfl⟩
  | _ :: _, [] => ⟨orig, by rw [horig]; rfl⟩

/-- Pointer-preserving `Level.subst`: O(1) ground cutoff via `hasParamData`,
zero-alloc identity reuse on `.param`, and pointer-equality reuse on compound levels. -/
def levelSubstReuse (ks : @& List LevelParam) (us : @& List Level) (u : @& Level) :
    { r : Level // r = Level.subst ks us u } :=
  if h : u.hasParamData then
    match hu : u with
    | .zero => ⟨u, by rw [hu]; rfl⟩
    | .param n => levelSubstGoReuse ks us u n hu
    | .succ a =>
      let ⟨a', ha⟩ := levelSubstReuse ks us a
      reusePtr1 a a' ptrDecLevelFast
        (fun hae => ⟨u, by rw [hu, Level.subst, ← ha, hae]⟩)
        (fun _ => ⟨.succ a', by rw [Level.subst, ha]⟩)
    | .max a b =>
      let ⟨a', ha⟩ := levelSubstReuse ks us a
      let ⟨b', hb⟩ := levelSubstReuse ks us b
      reusePtr2 a a' b b' ptrDecLevelFast ptrDecLevelFast
        (fun hae hbe => ⟨u, by rw [hu, Level.subst, ← ha, ← hb, hae, hbe]⟩)
        (fun _ => ⟨.max a' b', by rw [Level.subst, ha, hb]⟩)
    | .imax a b =>
      let ⟨a', ha⟩ := levelSubstReuse ks us a
      let ⟨b', hb⟩ := levelSubstReuse ks us b
      reusePtr2 a a' b b' ptrDecLevelFast ptrDecLevelFast
        (fun hae hbe => ⟨u, by rw [hu, Level.subst, ← ha, ← hb, hae, hbe]⟩)
        (fun _ => ⟨.imax a' b', by rw [Level.subst, ha, hb]⟩)
  else
    ⟨u, by rw [← levelSubstFast_eq]; unfold levelSubstFast; simp [h]⟩

/-- Pointer-preserving `List.map (Level.subst ks us)`: returns the original list
pointer with zero `List.cons` allocation when all elements are pointer-unchanged,
with a direct 1-element fast arm for single-universe constants. -/
def levelsSubstReuse (ks : @& List LevelParam) (us : @& List Level) (vs : @& List Level) :
    { rs : List Level // rs = vs.map (Level.subst ks us) } :=
  match hv : vs with
  | [] => ⟨[], rfl⟩
  | [v] =>
    let ⟨v', hv'⟩ := levelSubstReuse ks us v
    reusePtr1 v v' ptrDecLevelFast
      (fun hve => ⟨vs, by rw [hv, List.map_cons, List.map_nil, ← hv', hve]⟩)
      (fun _ => ⟨[v'], by rw [List.map_cons, List.map_nil, hv']⟩)
  | v :: rest =>
    let ⟨v', hv'⟩ := levelSubstReuse ks us v
    let ⟨rest', hr'⟩ := levelsSubstReuse ks us rest
    reusePtr2 v v' rest rest' ptrDecLevelFast ptrDecLevelsFast
      (fun hve hre => ⟨vs, by rw [hv, List.map_cons, ← hv', ← hr', hve, hre]⟩)
      (fun _ => ⟨v' :: rest', by rw [List.map_cons, hv', hr']⟩)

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

/-- Allocate a fresh 32-element zeroed scalar slot array for `FlatBTab`/`FlatTrueTab.singleton`. -/
@[inline] def mkZeroSlots32 (rt : UInt64) :
    { a : Array Nat // a.size = 32 ∧ ∀ (i : Nat) (hi : i < a.size), a[i] = 0 } :=
  let cap := 32 + (rt ^^^ rt).toNat
  have hcap : cap = 32 := by simp [cap]
  ⟨Array.replicate cap 0, by simp [hcap], fun i hi => by simp⟩

/-- Allocate a fresh RC=1 zeroed scalar slot array of length `cap` and write `val` at
`idx` in place. Being `@[noinline]` with runtime `idx`/`val` prevents Lean's `ExtractClosed`
from lifting `Array.replicate` to a persistent `lean_obj_once` closed term (eliminating
`lean_copy_array` on every `FlatTab.singleton`). -/
@[noinline] def mkZeroSlotsWith1 (cap : Nat) (idx : USize) (hlt : idx.toNat < cap) (val : Nat) :
    { a : Array Nat // a.size = cap ∧
      ∀ (i : Nat) (hi : i < a.size), a[i] = if i = idx.toNat then val else 0 } :=
  let a := Array.replicate cap 0
  have haSz : a.size = cap := by simp [a]
  let a' := a.uset idx val (by omega)
  ⟨a', by simp [a', haSz], fun i hi => by
    by_cases h : idx.toNat = i
    · subst h; simp [a', a]
    · have hne : i ≠ idx.toNat := Ne.symm h
      simp [a', a, Array.getElem_set, h, hne]⟩

/-- Allocate a fresh RC=1 dense 1-element `Array (Expr md)` with explicit capacity
`cap` (pass distinct capacities 16 and 17 for `nodes` and `vals` so LCNF CSE cannot
merge them into a shared RC=2 array!). -/
@[inline] def mkDense1 (cap : Nat) (x : Expr md) :
    { a : Array (Expr md) // a.size = 1 ∧ ∀ (h : 0 < a.size), a[0]'h = x } :=
  let a := (Array.emptyWithCapacity (α := Expr md) cap).push x
  ⟨a, by simp [a], fun _ => by simp [a]⟩

/-- Linear-probing empty-slot finder over scalar `slots : Array Nat`: returns
first slot `≤ mask` containing `0`, or `mask + 1` if full. -/
def probeEmptyIdx (slots : @& Array Nat) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (fuel : USize) (idx : USize) : USize :=
  if hf : fuel == 0 then mask + 1
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    if slots.uget idx' hlt == 0 then idx'
    else probeEmptyIdx slots mask hmask (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

/-- Pure scalar rehash shared by `FlatTab`, `FlatBTab`, and `FlatTrueTab`: scatters
non-zero packed scalars from `oldSlots` into fresh `newSlots` in place without
ever touching, copying, or RC-bumping `nodes` or `vals`. -/
def rehashSlotsGo (shift : UInt64) (oldSlots : @& Array Nat) (oldCap : USize)
    (holdCap : oldCap.toNat = oldSlots.size) (i : USize)
    (newSlots : Array Nat) (newMask : USize) (hnm : newMask.toNat + 1 = newSlots.size)
    (hsrc : ∀ (j : Nat) (hj : j < newSlots.size), newSlots[j] ≠ 0 →
      ∃ (k : Nat) (hk : k < oldSlots.size), newSlots[j] = oldSlots[k]) :
    { arr : Array Nat // arr.size = newSlots.size ∧
      ∀ (j : Nat) (hj : j < arr.size), arr[j] ≠ 0 →
        ∃ (k : Nat) (hk : k < oldSlots.size), arr[j] = oldSlots[k] } :=
  if h : i < oldCap then
    have hlt : i.toNat < oldSlots.size := by
      have := USize.lt_iff_toNat_lt.mp h; omega
    have hinc : (i + 1).toNat = i.toNat + 1 := usize_add_one_toNat h
    let t := oldSlots.uget i hlt
    if h0 : t == 0 then
      rehashSlotsGo shift oldSlots oldCap holdCap (i + 1) newSlots newMask hnm hsrc
    else
      let startIdx := (UInt64.ofNat t >>> shift).toUSize
      let dstIdx := probeEmptyIdx newSlots newMask hnm (newMask + 1) startIdx
      if hd : dstIdx ≤ newMask then
        have hltD : dstIdx.toNat < newSlots.size := by
          have := USize.le_iff_toNat_le.mp hd; omega
        let newSlots' := newSlots.uset dstIdx t hltD
        have hnm' : newMask.toNat + 1 = newSlots'.size := by simp [newSlots', hnm]
        have hsrc' : ∀ (j : Nat) (hj : j < newSlots'.size), newSlots'[j] ≠ 0 →
            ∃ (k : Nat) (hk : k < oldSlots.size), newSlots'[j] = oldSlots[k] := by
          intro j hj hne
          have hj0 : j < newSlots.size := by simpa [newSlots', Array.uset] using hj
          by_cases hjeq : dstIdx.toNat = j
          · subst hjeq
            exact ⟨i.toNat, hlt, by simp [newSlots', t, Array.uget]⟩
          · have hne0 : newSlots[j]'hj0 ≠ 0 := by
              simpa [newSlots', Array.uset, Array.getElem_set, hjeq] using hne
            have ⟨k, hk, heq⟩ := hsrc j hj0 hne0
            exact ⟨k, hk, by simpa [newSlots', Array.uset, Array.getElem_set, hjeq] using heq⟩
        let ⟨arr, hsz, hmem⟩ :=
          rehashSlotsGo shift oldSlots oldCap holdCap (i + 1) newSlots' newMask hnm' hsrc'
        ⟨arr, by simp [hsz, newSlots'], hmem⟩
      else
        rehashSlotsGo shift oldSlots oldCap holdCap (i + 1) newSlots newMask hnm hsrc
  else
    ⟨newSlots, rfl, hsrc⟩
termination_by oldCap.toNat - i.toNat
decreasing_by
  all_goals (have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Initial dense-indexed `FlatTab` of 64 scalar slots and capacity-32/33 dense
`nodes`/`vals` containing one entry (ZERO `dummyExpr`, ZERO closed-term CSE).
Allocated only on the 3rd distinct shared compound node via `FastMemo.insertU`. -/
@[inline] def FlatTab.singleton {s : Expr md → Nat → Expr md}
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node val : Expr md)
    (eq : val = s node (meta20U.toNat % 65536)) : FlatTab s :=
  let slotU := packFlatSlotU meta20U 0
  let idx : USize := (meta20U >>> 16).toUSize &&& 63
  have h63 : (63 : USize).toNat = 63 := usize_toNat_ofNat_lt (by decide)
  have hltS : idx.toNat < 64 := by
    have hle : idx.toNat ≤ (63 : USize).toNat := usize_land_le (meta20U >>> 16).toUSize 63
    omega
  let ⟨slots, hszS, hgetS⟩ := mkZeroSlotsWith1 64 idx hltS slotU.toNat
  let ⟨nodes, hszN, hgetN⟩ := mkDense1 32 node
  let ⟨vals, hszV, hgetV⟩ := mkDense1 33 val
  have hslot : slotU.toNat = meta20U.toNat * 1048576 + 1 := by
    simpa using packFlatSlotU_toNat hm (dIdxU := 0) (by decide)
  { slots := slots
    nodes := nodes
    vals := vals
    mask := 63
    hmask := by simp [hszS, h63]
    hmaskLt := by have := usize_size_ge; omega
    hvals := by omega
    hinv := fun i hi hne => by
      have hsi := hgetS i hi
      by_cases hj : i = idx.toNat
      · rw [ite_eq_left hj] at hsi
        rw [hsi]
        refine ⟨by omega, by omega, by unfold flatSlotIdx; omega, fun hd => ?_⟩
        have hidx0 : flatSlotIdx slotU.toNat = 0 := by unfold flatSlotIdx; omega
        have hdep : flatSlotDepth slotU.toNat = meta20U.toNat % 65536 := by
          unfold flatSlotDepth; omega
        simp only [hidx0, hdep, hgetN, hgetV, eq]
      · rw [ite_eq_right hj] at hsi
        exact absurd hsi hne }

/-- Append a new `(node, val)` entry to dense `nodes`/`vals` and write its packed
scalar slot into `slots` in place (reusing `t`). -/
@[inline] def FlatTab.putNew {s : Expr md → Nat → Expr md} (t : FlatTab s)
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node val : Expr md)
    (eq : val = s node (meta20U.toNat % 65536)) (startIdx : USize)
    (hdCap : t.nodes.size < 1048575) : FlatTab s :=
  let ⟨slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv⟩ := t
  have hdCap' : nodes.size < 1048575 := hdCap
  let idx := probeEmptyIdx slots mask hmask (mask + 1) startIdx
  if hlt : idx ≤ mask then
    have hltS : idx.toNat < slots.size := by
      have := USize.le_iff_toNat_le.mp hlt; omega
    let dIdx := nodes.size
    let dIdxU := UInt64.ofNat dIdx
    have hdU : dIdxU.toNat = dIdx := by
      simp only [dIdxU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : dIdx < 2 ^ 64)]
    let slotU := packFlatSlotU meta20U dIdxU
    have hslot : slotU.toNat = meta20U.toNat * 1048576 + (dIdx + 1) := by
      rw [packFlatSlotU_toNat hm (by omega), hdU]
    let slots' := slots.uset idx slotU.toNat hltS
    let nodes' := nodes.push node
    let vals' := vals.push val
    { slots := slots'
      nodes := nodes'
      vals := vals'
      mask := mask
      hmask := by simp [slots', hmask]
      hmaskLt := hmaskLt
      hvals := by simp [nodes', vals', hvals]
      hinv := fun i hi hne => by
        have hi0 : i < slots.size := by simpa [slots', Array.uset] using hi
        by_cases hj : idx.toNat = i
        · subst hj
          have hsi : slots'[idx.toNat]'hi = slotU.toNat := by simp [slots']
          rw [hsi]
          have hidxEq : flatSlotIdx slotU.toNat = dIdx := by unfold flatSlotIdx; omega
          have hdepEq : flatSlotDepth slotU.toNat = meta20U.toNat % 65536 := by
            unfold flatSlotDepth; omega
          refine ⟨by omega, by omega, by simp [nodes', hidxEq, dIdx], fun hd => ?_⟩
          simp only [nodes', vals', hidxEq, hdepEq, dIdx]
          have hveq : (vals.push val)[nodes.size]'(by simp [hvals]) = val := by
            simpa [hvals] using Array.getElem_push_eq (xs := vals) (x := val)
          rw [hveq, Array.getElem_push_eq (xs := nodes)]
          exact eq
        · have hsi : slots'[i]'hi = slots[i]'hi0 := by
            simp [slots', Array.getElem_set, hj]
          rw [hsi] at hne ⊢
          have ⟨h62, hmod, hdLt, hvEq⟩ := hinv i hi0 hne
          refine ⟨h62, hmod, by simp [nodes']; omega, fun hd => ?_⟩
          simp only [nodes', vals']
          rw [Array.getElem_push_lt hdLt, Array.getElem_push_lt (hvals ▸ hdLt)]
          exact hvEq hdLt }
  else
    { slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv }

/-- Cold path of `FlatTab.insert`: doubles ONLY the scalar `slots : Array Nat`
(leaving dense `nodes` and `vals` completely untouched during rehash!), then appends
the new entry. -/
@[noinline] def FlatTab.growAndInsert {s : Expr md → Nat → Expr md} (t : FlatTab s)
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node val : Expr md)
    (eq : val = s node (meta20U.toNat % 65536)) (startIdx : USize)
    (hdCap : t.nodes.size < 1048575) : FlatTab s :=
  let ⟨slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv⟩ := t
  if hcap : mask < 268435456 then
    let newCap := slots.size * 2
    have hmlt : mask.toNat < 268435456 := by
      have h1 := USize.lt_iff_toNat_lt.mp hcap
      have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
      omega
    let oldCap : USize := mask + 1
    have holdCap : oldCap.toNat = slots.size := by
      simp only [oldCap, USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hmaskLt]
      exact hmask
    let newMask : USize := USize.ofNat (newCap - 1)
    have hnm : newMask.toNat + 1 = newCap := by
      have hlt2 : newCap - 1 < 2 ^ 32 := by omega
      rw [usize_toNat_ofNat_lt hlt2]; omega
    have hnmLt : newMask.toNat + 1 < USize.size := by
      have hge := usize_size_ge; omega
    let newSlots0 : Array Nat := Array.replicate newCap 0
    have hnm0 : newMask.toNat + 1 = newSlots0.size := by simp [newSlots0, hnm]
    let ⟨newSlots, hszNew, hmemNew⟩ :=
      rehashSlotsGo 36 slots oldCap holdCap 0 newSlots0 newMask hnm0
        (fun j hj hne => by simp [newSlots0, Array.getElem_replicate] at hne)
    let t1 : FlatTab s :=
      { slots := newSlots
        nodes := nodes
        vals := vals
        mask := newMask
        hmask := by simp [hszNew, newSlots0, hnm]
        hmaskLt := hnmLt
        hvals := hvals
        hinv := fun j hj hne => by
          obtain ⟨k, hk, heq⟩ := hmemNew j hj hne
          rw [heq] at hne ⊢
          exact hinv k hk hne }
    t1.putNew meta20U hm node val eq startIdx hdCap
  else
    ({ slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv } : FlatTab s).putNew
      meta20U hm node val eq startIdx hdCap

/-- Insert into dense-indexed `FlatTab`, doubling scalar `slots` at exact 50% load
(`nodes.size ≥ (mask + 1) >>> 1`). Destructures `t` once at entry for zero redundant
RC ops and uses unboxed `USize` load-factor comparison. -/
def FlatTab.insert {s : Expr md → Nat → Expr md} (t : FlatTab s)
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node val : Expr md)
    (eq : val = s node (meta20U.toNat % 65536)) : FlatTab s :=
  let ⟨slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv⟩ := t
  if hdCap : nodes.size < 1048575 then
    let startIdx := (meta20U >>> 16).toUSize
    if nodes.size.toUSize ≥ ((mask + 1) >>> 1) then
      ({ slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv } : FlatTab s).growAndInsert
        meta20U hm node val eq startIdx hdCap
    else
      ({ slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv } : FlatTab s).putNew
        meta20U hm node val eq startIdx hdCap
  else { slots, nodes, vals, mask, hmask, hmaskLt, hvals, hinv }

/-- The flat open-addressed dense-indexed substitution memo table. -/
abbrev HTab (s : Expr md → Nat → Expr md) := FlatTab s

/-- The pointer-keyed memo: absent until the first shared compound
node. -/
abbrev MemoXP (s : Expr md → Nat → Expr md) := Option (HTab s)

/-- A pointer-keyed walk's result: the term, fixed by its proof,
beside the memo. -/
abbrev ResXP (s : Expr md → Nat → Expr md) (e : Expr md) (c : Nat) :=
  { r : (Expr md) // r = s e c } × MemoXP s

/-- Record an entry in the dense-indexed flat table (or create a fresh 16-slot
table on first shared node). `@[noinline]` keeps `*XP` walks compact. -/
@[noinline] def MemoXP.insertFlatU {s : Expr md → Nat → Expr md} (memo : MemoXP s)
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node val : Expr md)
    (eq : val = s node (meta20U.toNat % 65536)) : MemoXP s :=
  match memo with
  | none => some (FlatTab.singleton meta20U hm node val eq)
  | some m => some (m.insert meta20U hm node val eq)

/-- Compatibility wrapper for `MemoXP.insertFlat`. -/
@[inline] def MemoXP.insertFlat {s : Expr md → Nat → Expr md} (memo : MemoXP s)
    (hkey : UInt64) (node val : Expr md) (c : Nat) (eq : val = s node c) : MemoXP s :=
  if hc : c < 65536 then
    let cU := UInt64.ofNat c
    have hcu : cU.toNat = c := by
      simp only [cU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    let meta20U := packFlatMetaU hkey cU
    memo.insertFlatU meta20U (packFlatMetaU_lt (by omega)) node val
      (by rw [packFlatMetaU_depth (by omega), hcu]; exact eq)
  else memo

/-- Compatibility wrapper for `MemoXP.insert`. -/
@[inline] def MemoXP.insert {s : Expr md → Nat → Expr md} (memo : MemoXP s) (key : Nat)
    (p : PEnt s) : MemoXP s :=
  memo.insertFlat (hash64 (UInt64.ofNat key)) p.node p.val p.depth p.eq

/-- Zero-alloc dense-indexed probe on `FlatTab`: scans pure scalar `m.slots`, validates
`m.nodes[dIdx]` via `ptrDecFast`, and continues on 26-bit hash collisions. Returns bare
unboxed `dIdx : USize` (`< 1048575` on hit, `1048575` on miss — ZERO `Option` alloc!). -/
@[noinline, specialize md] def FlatTab.probeHitGo {s : Expr md → Nat → Expr md}
    (m : @& FlatTab s) (meta20U : UInt64) (e : @& Expr md) (c : Nat)
    (hc : meta20U.toNat % 65536 = c) (fuel : USize) (idx : USize) :
    { dIdx : USize // ∀ (_h : dIdx < 1048575),
      dIdx.toNat < m.vals.size ∧
      ∀ (hlt : dIdx.toNat < m.vals.size), m.vals[dIdx.toNat]'hlt = s e c } :=
  have hmiss : ¬ ((1048575 : USize) < 1048575) := by
    intro h; exact Nat.lt_irrefl _ (USize.lt_iff_toNat_lt.mp h)
  if hf : fuel == 0 then ⟨1048575, fun h => absurd h hmiss⟩
  else
    let idx' := idx &&& m.mask
    have hltS : idx'.toNat < m.slots.size := by
      have : idx'.toNat ≤ m.mask.toNat := usize_land_le idx m.mask
      have := m.hmask; omega
    let t := m.slots.uget idx' hltS
    if h0 : t == 0 then ⟨1048575, fun h => absurd h hmiss⟩
    else
      have hne : m.slots[idx'.toNat]'hltS ≠ 0 := by
        intro heq; simp [t, Array.uget, heq] at h0
      have ⟨hlt62, hmodPos, hdLtN, hvalEq⟩ := m.hinv idx'.toNat hltS hne
      let tU := UInt64.ofNat t
      have htU : tU.toNat = m.slots[idx'.toNat]'hltS := by
        simp only [tU, t, Array.uget, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      if hm : (tU >>> 20) == meta20U then
        have hmetaEq : flatSlotMeta (m.slots[idx'.toNat]'hltS) = meta20U.toNat := by
          have hbe : tU >>> 20 = meta20U := beq_iff_eq.mp hm
          have h1 := uint64_shr_20 tU
          rw [hbe, htU] at h1
          exact h1.symm
        have hdepthEq : flatSlotDepth (m.slots[idx'.toNat]'hltS) = c := by
          unfold flatSlotDepth; unfold flatSlotMeta at hmetaEq; rw [hmetaEq, hc]
        let dIdxU64 : UInt64 := (tU &&& 1048575) - 1
        let dIdx : USize := dIdxU64.toUSize
        have hdIdxEq : dIdx.toNat = flatSlotIdx (m.slots[idx'.toNat]'hltS) := by
          have hand : (tU &&& 1048575).toNat = (m.slots[idx'.toNat]'hltS) % 1048576 := by
            rw [uint64_and_1048575, htU]
          have hsub : dIdxU64.toNat = (m.slots[idx'.toNat]'hltS) % 1048576 - 1 := by
            have h1 : (1 : UInt64).toNat = 1 := UInt64.toNat_one
            have hle : (1 : UInt64) ≤ (tU &&& 1048575) := UInt64.le_iff_toNat_le.mpr (by omega)
            rw [show dIdxU64 = (tU &&& 1048575) - 1 from rfl, UInt64.toNat_sub_of_le _ _ hle, hand, h1]
          have hlt32 : dIdxU64.toNat < 2 ^ 32 := by omega
          have hsz := usize_size_ge
          simp only [dIdx, UInt64.toUSize, USize.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega : dIdxU64.toNat < USize.size)]
          exact hsub
        have hdLtN' : dIdx.toNat < m.nodes.size := hdIdxEq ▸ hdLtN
        let node := m.nodes.uget dIdx hdLtN'
        match ptrDecFast node e with
        | isTrue hn =>
          ⟨dIdx, fun _ =>
            ⟨m.hvals ▸ hdLtN', fun hltV => by
              have hnodeEq : m.nodes[flatSlotIdx (m.slots[idx'.toNat]'hltS)]'hdLtN = e := by
                have : m.nodes[dIdx.toNat]'hdLtN' = e := by simpa [node, Array.uget] using hn
                simpa [hdIdxEq] using this
              have hv := hvalEq hdLtN
              rw [hnodeEq, hdepthEq] at hv
              simpa [hdIdxEq] using hv⟩⟩
        | isFalse _ =>
          m.probeHitGo meta20U e c hc (fuel - 1) (idx' + 1)
      else
        m.probeHitGo meta20U e c hc (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  all_goals exact usize_sub_one_lt (by intro h0'; subst h0'; simp at hf)

/-- Unboxed-cursor shared-node step over dense-indexed `FlatTab` (`cU : UInt64`):
passes pure unboxed `meta20U : UInt64` on probe (zero `uint64_to_nat`, zero `Option` alloc). -/
@[inline] def MemoXP.sharedU {s : Expr md → Nat → Expr md} (memo : MemoXP s)
    (e : @& Expr md) (cU : UInt64)
    (rec : Unit → Squash (ResXP s e cU.toNat)) : Squash (ResXP s e cU.toNat) :=
  if hc : cU < 65536 then
    have hcN : cU.toNat < 65536 := by
      have := UInt64.lt_iff_toNat_lt.mp hc
      have h6 : (65536 : UInt64).toNat = 65536 := by decide
      omega
    withAddr e fun addr =>
    let hkey := pkeyHashU addr cU
    let meta20U := packFlatMetaU hkey cU
    have hmLt : meta20U.toNat < 2 ^ 42 := packFlatMetaU_lt hcN
    have hcd : meta20U.toNat % 65536 = cU.toNat := packFlatMetaU_depth hcN
    match memo with
    | none =>
      Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
        Squash.mk (⟨r, hr⟩, memo.insertFlatU meta20U hmLt e r (by rw [hcd]; exact hr))
    | some m =>
      let ⟨dIdx, hhit⟩ := m.probeHitGo meta20U e cU.toNat hcd (m.mask + 1) (meta20U >>> 16).toUSize
      if hlt : dIdx < 1048575 then
        let ⟨hltV, hvalEq⟩ := hhit hlt
        Squash.mk (⟨m.vals.uget dIdx hltV, by simpa [Array.uget] using hvalEq hltV⟩, some m)
      else
        Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
          Squash.mk (⟨r, hr⟩, memo.insertFlatU meta20U hmLt e r (by rw [hcd]; exact hr))
  else rec ()

/-- The shared-node step over dense-indexed `FlatTab` (`c : Nat`). -/
@[inline] def MemoXP.shared {s : Expr md → Nat → Expr md} (memo : MemoXP s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (ResXP s e c)) : Squash (ResXP s e c) :=
  if hc : c < 65536 then
    let cU := UInt64.ofNat c
    have hcu : cU.toNat = c := by
      simp only [cU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    hcu ▸ MemoXP.sharedU memo e cU (hcu.symm ▸ rec)
  else rec ()

/-- The cursor-free instance (`instLevelParams`): the cursored memo at
cursor `0`. -/
abbrev MemoXP0 (s : Expr md → Expr md) := MemoXP (fun e _ => s e)

abbrev ResXP0 (s : Expr md → Expr md) (e : Expr md) := { r : (Expr md) // r = s e } × MemoXP0 s

@[inline] def MemoXP0.shared {s : Expr md → Expr md} (memo : MemoXP0 s) (e : @& Expr md)
    (rec : Unit → Squash (ResXP0 s e)) : Squash (ResXP0 s e) :=
  MemoXP.sharedU (s := fun e _ => s e) memo e 0 rec

/-- Helper: `cU.toUInt32.toNat = cU.toNat` whenever `cU.toNat < 65536`. -/
theorem uint64_toUInt32_toNat_of_lt {x : UInt64} (h : x.toNat < 65536) :
    x.toUInt32.toNat = x.toNat := by
  simp only [UInt64.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)]

/-- Outlined table probe by raw pointer address + unboxed `c32 : UInt32`: keeps
`pkeyHashU` + `packFlatMetaU` + `probeHitGo` out of inlined `*XPU` entry steps. -/
@[noinline, specialize md] def FlatTab.probeByAddrU {s : Expr md → Nat → Expr md}
    (m : @& FlatTab s) (addr : USize) (c32 : UInt32) (hc32 : c32.toNat < 65536)
    (e : @& Expr md) :
    { dIdx : USize // ∀ (_h : dIdx < 1048575),
      dIdx.toNat < m.vals.size ∧
      ∀ (hlt : dIdx.toNat < m.vals.size), m.vals[dIdx.toNat]'hlt = s e c32.toNat } :=
  let cU := c32.toUInt64
  have hcN : cU.toNat < 65536 := by
    have hcu : cU.toNat = c32.toNat := UInt32.toNat_toUInt64 c32
    omega
  let hkey := pkeyHashU addr cU
  let meta20U := packFlatMetaU hkey cU
  have hcd : meta20U.toNat % 65536 = c32.toNat := by
    rw [packFlatMetaU_depth hcN, UInt32.toNat_toUInt64]
  m.probeHitGo meta20U e c32.toNat hcd (m.mask + 1) (meta20U >>> 16).toUSize

/-- Compact inline memo for substitution and level-instantiation DAG walks:
- `.empty`: unboxed scalar `lean_box(0)` (0 alloc).
- `.one`: 1 inline entry (40B, ZERO arrays, ZERO hashing on probe).
- `.two`: 2 inline entries (64B = 1 cache line, ZERO arrays, ZERO hashing on probe).
- `.table`: dense-indexed `FlatTab` (64 slots, 32/33 dense), allocated ONLY on the
  3rd distinct shared compound node. -/
inductive FastMemo (s : Expr md → Nat → Expr md) where
  | empty
  | one (pa : USize) (c : UInt32) (hc : c.toNat < 65536)
        (node val : Expr md) (eq : val = s node c.toNat)
  | two (pa1 : USize) (c1 : UInt32) (hc1 : c1.toNat < 65536)
        (n1 v1 : Expr md) (eq1 : v1 = s n1 c1.toNat)
        (pa2 : USize) (c2 : UInt32) (hc2 : c2.toNat < 65536)
        (n2 v2 : Expr md) (eq2 : v2 = s n2 c2.toNat)
  | table (t : FlatTab s)

/-- Walk result carried beside `FastMemo`. -/
abbrev ResXPI (s : Expr md → Nat → Expr md) (e : Expr md) (c : Nat) :=
  { r : (Expr md) // r = s e c } × FastMemo s

/-- Outlined insert/promotion for `FastMemo`: `.empty → .one → .two → .table`
(promoting `.two` into a fresh 64-slot / 32-33 dense `FlatTab` on the 3rd entry). -/
@[noinline] def FastMemo.insertU {s : Expr md → Nat → Expr md} (memo : FastMemo s)
    (addr : USize) (c32 : UInt32) (hc32 : c32.toNat < 65536)
    (node val : Expr md) (eq : val = s node c32.toNat) : FastMemo s :=
  match memo with
  | .empty => .one addr c32 hc32 node val eq
  | .one pa1 c1 hc1 n1 v1 eq1 =>
    .two pa1 c1 hc1 n1 v1 eq1 addr c32 hc32 node val eq
  | .two pa1 c1 hc1 n1 v1 eq1 pa2 c2 hc2 n2 v2 eq2 =>
    let c1U := c1.toUInt64
    have hc1N : c1U.toNat < 65536 := by rw [UInt32.toNat_toUInt64]; exact hc1
    let m1 := packFlatMetaU (pkeyHashU pa1 c1U) c1U
    let t1 := FlatTab.singleton m1 (packFlatMetaU_lt hc1N) n1 v1
      (by rw [packFlatMetaU_depth hc1N, UInt32.toNat_toUInt64]; exact eq1)
    let c2U := c2.toUInt64
    have hc2N : c2U.toNat < 65536 := by rw [UInt32.toNat_toUInt64]; exact hc2
    let m2 := packFlatMetaU (pkeyHashU pa2 c2U) c2U
    let t2 := t1.insert m2 (packFlatMetaU_lt hc2N) n2 v2
      (by rw [packFlatMetaU_depth hc2N, UInt32.toNat_toUInt64]; exact eq2)
    let c3U := c32.toUInt64
    have hc3N : c3U.toNat < 65536 := by rw [UInt32.toNat_toUInt64]; exact hc32
    let m3 := packFlatMetaU (pkeyHashU addr c3U) c3U
    .table (t2.insert m3 (packFlatMetaU_lt hc3N) node val
      (by rw [packFlatMetaU_depth hc3N, UInt32.toNat_toUInt64]; exact eq))
  | .table t =>
    let cU := c32.toUInt64
    have hcN : cU.toNat < 65536 := by rw [UInt32.toNat_toUInt64]; exact hc32
    let meta20U := packFlatMetaU (pkeyHashU addr cU) cU
    .table (t.insert meta20U (packFlatMetaU_lt hcN) node val
      (by rw [packFlatMetaU_depth hcN, UInt32.toNat_toUInt64]; exact eq))

/-- Inline zero-box probe on `FastMemo`: `.empty` misses immediately; `.one` and `.two`
compare `(pa, c32)` directly without hashing or array access; `.table` calls outlined
`FlatTab.probeByAddrU`. -/
@[inline] def FastMemo.withProbeU {s : Expr md → Nat → Expr md} {α : Type}
    (memo : @& FastMemo s) (addr : USize) (c32 : UInt32) (hc32 : c32.toNat < 65536)
    (e : @& Expr md)
    (onHit : { r : Expr md // r = s e c32.toNat } → α)
    (onMiss : Unit → α) : α :=
  match memo with
  | .empty => onMiss ()
  | .one pa1 c1 _ n1 v1 eq1 =>
    if hm : pa1 == addr && c1 == c32 then
      match ptrDecFast n1 e with
      | isTrue hne =>
        onHit ⟨v1, by
          have hc1 : c1 = c32 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).2
          subst hne; subst hc1; exact eq1⟩
      | isFalse _ => onMiss ()
    else onMiss ()
  | .two pa1 c1 _ n1 v1 eq1 pa2 c2 _ n2 v2 eq2 =>
    if hm1 : pa1 == addr && c1 == c32 then
      match ptrDecFast n1 e with
      | isTrue hne =>
        onHit ⟨v1, by
          have hc1 : c1 = c32 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm1).2
          subst hne; subst hc1; exact eq1⟩
      | isFalse _ => onMiss ()
    else if hm2 : pa2 == addr && c2 == c32 then
      match ptrDecFast n2 e with
      | isTrue hne =>
        onHit ⟨v2, by
          have hc2 : c2 = c32 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm2).2
          subst hne; subst hc2; exact eq2⟩
      | isFalse _ => onMiss ()
    else onMiss ()
  | .table t =>
    let ⟨dIdx, hhit⟩ := t.probeByAddrU addr c32 hc32 e
    if hlt : dIdx < 1048575 then
      let ⟨hltV, hvalEq⟩ := hhit hlt
      onHit ⟨t.vals.uget dIdx hltV, by simpa [Array.uget] using hvalEq hltV⟩
    else onMiss ()

/-- Unboxed-cursor shared-node step over `FastMemo` (`cU : UInt64`). -/
@[inline] def FastMemo.sharedU {s : Expr md → Nat → Expr md} (memo : FastMemo s)
    (e : @& Expr md) (cU : UInt64)
    (rec : Unit → Squash (ResXPI s e cU.toNat)) : Squash (ResXPI s e cU.toNat) :=
  if hc : cU < 65536 then
    have hcN : cU.toNat < 65536 := by
      have := UInt64.lt_iff_toNat_lt.mp hc
      have h6 : (65536 : UInt64).toNat = 65536 := by decide
      omega
    let c32 : UInt32 := cU.toUInt32
    have hcEq : c32.toNat = cU.toNat := uint64_toUInt32_toNat_of_lt hcN
    have hc32 : c32.toNat < 65536 := hcEq ▸ hcN
    withAddr e fun addr =>
    FastMemo.withProbeU memo addr c32 hc32 e
      (fun ⟨r, hr⟩ => Squash.mk (⟨r, hcEq ▸ hr⟩, memo))
      (fun _ => Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
        Squash.mk (⟨r, hr⟩, memo.insertU addr c32 hc32 e r (hcEq.symm ▸ hr)))
  else rec ()

/-- Boxed-cursor shared-node step over `FastMemo` (`c : Nat`). -/
@[inline] def FastMemo.shared {s : Expr md → Nat → Expr md} (memo : FastMemo s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (ResXPI s e c)) : Squash (ResXPI s e c) :=
  if hc : c < 65536 then
    let cU := UInt64.ofNat c
    have hcu : cU.toNat = c := by
      simp only [cU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    hcu ▸ FastMemo.sharedU memo e cU (hcu.symm ▸ rec)
  else rec ()

/-- Cursor-free `FastMemo` (`instLevelParams`). -/
abbrev FastMemo0 (s : Expr md → Expr md) := FastMemo (fun e _ => s e)

abbrev ResXPI0 (s : Expr md → Expr md) (e : Expr md) := { r : (Expr md) // r = s e } × FastMemo0 s

@[inline] def FastMemo0.shared {s : Expr md → Expr md} (memo : FastMemo0 s) (e : @& Expr md)
    (rec : Unit → Squash (ResXPI0 s e)) : Squash (ResXPI0 s e) :=
  FastMemo.sharedU (s := fun e _ => s e) memo e 0 rec


/-! ### Single-pass `branchFuel`-to-`*XPU` helpers

All 7 `Expr`-rebuilding walks (`instantiate1Lift`, `instantiate1`, `instantiateList`,
`instantiateRev`, `abstract1`, `abstractRange`, `instLevelParams`) run single-pass
direct descents with an unboxed branching fuel (`branchFuelInit := 4`, at most
`2^4 = 16` branching leaves):
- Linear spines (only 1 live child) NEVER decrement `fuel` and skip closed siblings
  without a recursive call.
- Branching subtrees (`≥ 2` live children) decrement `fuel`, and at `fuel == 0` hand
  off ONLY the current subtree directly to `*XPU` (keeping all already-walked spine
  work with zero speculative allocations and zero double-walk pre-scan!). -/

/-- Initial branching fuel for single-pass `*FastU` direct walks (`2^4 = 16` branching leaves). -/
@[inline] def branchFuelInit : UInt32 := 1

/-- Default compound-node budget for zero-alloc single-pass `TryBool` walks. -/
def smallBoolWalkBudget : UInt32 := 24

theorem uint64_add_one_lt_32767 {d : UInt64} (hd : d < 32766) :
    (d + 1).toNat = d.toNat + 1 ∧ (d + 1).toNat < 32767 := by
  have hlt : d.toNat < 32766 := by
    have := UInt64.lt_iff_toNat_lt.mp hd
    have h3 : (32766 : UInt64).toNat = 32766 := by decide
    omega
  have hadd : (d + 1).toNat = d.toNat + 1 := uint64_add_one_toNat (by omega)
  exact ⟨hadd, by omega⟩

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

/-- Cold fallback when binder depth ever reaches `2^32 - 1`. -/
@[noinline] def fallbackLiftXP (v : Expr md) (memo : FastMemo (instantiate1LiftP v))
    (e : Expr md) (d : Nat) : Squash (ResXPI (instantiate1LiftP v) e d) :=
  Squash.mk (⟨instantiate1LiftP v e d, rfl⟩, memo)

/-- Non-compound child of `instantiate1LiftXPU`: returns `e` by reference without
reading `e.data` on atoms; fast `dU == 0` path for `.bvar`. -/
@[inline] def leafLiftPU (v : @& Expr md) (e : @& Expr md) (dU : UInt64)
    (hc : isCompound e = false) : { r : Expr md // r = instantiate1LiftP v e dU.toNat } :=
  match h : e with
  | .bvar i =>
    if hd0 : dU == 0 then
      have hdn : dU.toNat = 0 := by have hdeq : dU = 0 := beq_iff_eq.mp hd0; subst hdeq; rfl
      ⟨if i == 0 then v else Expr.mkBvar (i - 1), by
        subst h
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
        rw [hdn, instantiate1LiftP]; simp only [hcut, ↓reduceIte]
        by_cases hi0 : i = 0
        · subst hi0; simp [liftLooseBVars_zero]
        · have hgt : i > 0 := by omega
          have hbeq : (i == 0) = false := beq_false_of_ne hi0
          simp [hi0, hbeq, hgt]⟩
    else
      let d := dU.toNat
      if hi : i < d then
        ⟨e, by subst h; exact (instantiate1LiftP_cut (by simp [bvarB_eq, bvarBound]; omega)).symm⟩
      else
        ⟨if i = d then Expr.liftLooseBVars d 0 v else Expr.mkBvar (i - 1), by
          subst h; dsimp only [d] at hi ⊢
          have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ dU.toNat := by simp [bvarB_eq, bvarBound]; omega
          rw [instantiate1LiftP]; simp only [hcut, ↓reduceIte]
          by_cases hid : i = dU.toNat
          · simp [hid]
          · have hgt : i > dU.toNat := by omega
            simp [hid, hgt]⟩
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (instantiate1LiftP_cut (by simp [bvarB_eq, bvarBound])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- Outlined `.bvar` worker for `instantiate1LiftXPUCore` (1 hot copy in L1i cache). -/
@[noinline, specialize md] def leafLiftBVar (v : @& Expr md) (e : @& Expr md) (dU : UInt64)
    (hc : isCompound e = false) : { r : Expr md // r = instantiate1LiftP v e dU.toNat } :=
  leafLiftPU v e dU hc

/-- Unboxed child step of `instantiate1LiftXPUCore`: single `bvarLeDecU` cutoff catches all
atoms, bound bvars, and closed compound nodes; live `.bvar`s call `@[noinline] leafLiftBVar`
with zero `Prod` allocation (keeping `instantiate1LiftXPUCore` ultra-compact in L1i cache). -/
@[inline] def enterLiftPU (v : @& (Expr md)) (e : @& (Expr md)) (dU : UInt64)
    (memo : FastMemo (instantiate1LiftP v))
    (rec : (hcut : ¬ e.bvarB ≤ dU.toNat) → Squash (ResXPI (instantiate1LiftP v) e dU.toNat)) :
    Squash (ResXPI (instantiate1LiftP v) e dU.toNat) :=
  @dite _ (e.bvarB ≤ dU.toNat) (bvarLeDecU e dU)
    (fun hcut => Squash.mk (⟨e, (instantiate1LiftP_cut hcut).symm⟩, memo))
    (fun hcut =>
      match h : e with
      | .bvar _ => Squash.mk (h ▸ leafLiftBVar v e dU (by rw [h]; rfl), memo)
      | _ => rec hcut)

mutual

/-- Entry of `instantiate1LiftXPU`: checks `withExcl` + `FastMemo.sharedU` ONCE instead
of duplicating memo code across all child call sites. -/
@[noinline, specialize md] def instantiate1LiftXPU (v : @& (Expr md)) (memo : FastMemo (instantiate1LiftP v))
    (e : @& (Expr md)) (dU : UInt64) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (instantiate1LiftP v) e dU.toNat) :=
  withExcl e fun excl =>
    if excl then instantiate1LiftXPUCore v memo e dU hcut
    else memo.sharedU e dU fun _ => instantiate1LiftXPUCore v memo e dU hcut
termination_by (sizeOf e, (1 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (by omega)

/-- Structural body of `instantiate1LiftXPU`: fits compactly in L1i cache. -/
@[noinline, specialize md] def instantiate1LiftXPUCore (v : @& (Expr md)) (memo : FastMemo (instantiate1LiftP v))
    (e : @& (Expr md)) (dU : UInt64) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (instantiate1LiftP v) e dU.toNat) :=
  match h : e with
  | .app f a =>
    enterLiftPU v f dU memo (instantiate1LiftXPU v memo f dU) |>.lift fun (⟨f', hf⟩, memo) =>
    enterLiftPU v a dU memo (instantiate1LiftXPU v memo a dU) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [instantiate1LiftP_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterLiftPU v ty dU memo (instantiate1LiftXPU v memo ty dU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterLiftPU v body (dU + 1) memo (instantiate1LiftXPU v memo body (dU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLam ty' b' m, by rw [instantiate1LiftP_lam, ht, hb, hd1]⟩, memo)
    else h ▸ fallbackLiftXP v memo e dU.toNat
  | .forallE ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterLiftPU v ty dU memo (instantiate1LiftXPU v memo ty dU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterLiftPU v body (dU + 1) memo (instantiate1LiftXPU v memo body (dU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkForallE ty' b' m, by rw [instantiate1LiftP_forallE, ht, hb, hd1]⟩, memo)
    else h ▸ fallbackLiftXP v memo e dU.toNat
  | .letE ty val body lmeta =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterLiftPU v ty dU memo (instantiate1LiftXPU v memo ty dU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterLiftPU v val dU memo (instantiate1LiftXPU v memo val dU) |>.lift fun (⟨v', hv⟩, memo) =>
      enterLiftPU v body (dU + 1) memo (instantiate1LiftXPU v memo body (dU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [instantiate1LiftP_letE, ht, hv, hb, hd1]⟩, memo)
    else h ▸ fallbackLiftXP v memo e dU.toNat
  | .proj sn i sub =>
    enterLiftPU v sub dU memo (instantiate1LiftXPU v memo sub dU) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [instantiate1LiftP_proj, hs]⟩, memo)
  | .bvar _ => Squash.mk (h ▸ leafLiftBVar v e dU (by rw [h]; rfl), memo)
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (instantiate1LiftP_cut (by rw [h]; simp [bvarB_eq, bvarBound])).symm⟩, memo)
termination_by (sizeOf e, (0 : Nat))
decreasing_by
  all_goals apply Prod.Lex.left; simp +arith +decide

end

/-- The walk of `instantiate1LiftC` (delegates to unboxed `instantiate1LiftXPU`). -/
@[inline] def instantiate1LiftXP (v : @& (Expr md)) (memo : FastMemo (instantiate1LiftP v))
    (e : @& (Expr md)) (d : Nat) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXPI (instantiate1LiftP v) e d) :=
  if hd : d < 4294967295 then
    let dU := UInt64.ofNat d
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    hdu ▸ instantiate1LiftXPU v memo e dU (hdu.symm ▸ hcut)
  else fallbackLiftXP v memo e d

/-- Cold handoff from `instantiate1LiftFastU` when `fuel == 0` or `d ≥ 32766`:
outlined so the hot direct walk fits compactly in L1i cache. -/
@[noinline, specialize md] def handoff1LiftXPU (v : @& Expr md) (e : @& Expr md)
    (d : UInt64) : Expr md :=
  @dite _ (e.bvarB ≤ d.toNat) (bvarLeDecU e d)
    (fun _ => e)
    (fun hcut => resTerm (instantiate1LiftXPU v .empty e d hcut))

private theorem handoff1LiftXPU_eq (v e : Expr md) (d : UInt64) :
    handoff1LiftXPU v e d = instantiate1LiftP v e d.toNat := by
  unfold handoff1LiftXPU; split
  · rename_i hcut; exact (instantiate1LiftP_cut hcut).symm
  · exact resTerm_eq _

/-- Single-pass `branchFuel`-to-`instantiate1LiftXPU` direct descent: zero pre-scan,
skips closed siblings without recursion, linear spines never decrement `fuel`, and
`fuel == 0` on 2-live nodes hands the current subtree straight to `instantiate1LiftXPU`. -/
@[specialize md] def instantiate1LiftFastU (v : @& Expr md) (e : @& Expr md)
    (d : UInt64) (fuel : UInt32) : Expr md :=
  match e with
  | .bvar i =>
    if d == 0 then
      if i == 0 then v else Expr.mkBvar (i - 1)
    else
      let dNat := d.toNat
      if i < dNat then e else if i = dNat then Expr.liftLooseBVars dNat 0 v else Expr.mkBvar (i - 1)
  | .app f a =>
    let bf := bvarOfData f.data
    let ba := bvarOfData a.data
    if bf ≤ d then
      if ba ≤ d then e
      else mkApp f (instantiate1LiftFastU v a d fuel)
    else if ba ≤ d then
      mkApp (instantiate1LiftFastU v f d fuel) a
    else
      let bothC := isNotBVar a && isNotBVar f
      if bothC && fuel == 0 then handoff1LiftXPU v e d
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkApp (instantiate1LiftFastU v f d fuel') (instantiate1LiftFastU v a d fuel')
  | .lam ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkLam ty (instantiate1LiftFastU v body d1 fuel) m
      else if bb ≤ d1 then
        mkLam (instantiate1LiftFastU v ty d fuel) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoff1LiftXPU v e d
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkLam (instantiate1LiftFastU v ty d fuel') (instantiate1LiftFastU v body d1 fuel') m
    else handoff1LiftXPU v e d
  | .forallE ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkForallE ty (instantiate1LiftFastU v body d1 fuel) m
      else if bb ≤ d1 then
        mkForallE (instantiate1LiftFastU v ty d fuel) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoff1LiftXPU v e d
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkForallE (instantiate1LiftFastU v ty d fuel') (instantiate1LiftFastU v body d1 fuel') m
    else handoff1LiftXPU v e d
  | .letE ty val body lmeta =>
    if d < 32766 then
      let d1 := d + 1
      let tyC := bvarOfData ty.data ≤ d
      let vC := bvarOfData val.data ≤ d
      let bC := bvarOfData body.data ≤ d1
      if tyC && vC && bC then e
      else
        let tyLC := !tyC && isNotBVar ty
        let vLC := !vC && isNotBVar val
        let bLC := !bC && isNotBVar body
        let multi := (tyLC && vLC) || (tyLC && bLC) || (vLC && bLC)
        if multi && fuel == 0 then handoff1LiftXPU v e d
        else
          let fuel' := if multi then fuel - 1 else fuel
          let ty' := if tyC then ty else instantiate1LiftFastU v ty d fuel'
          let v' := if vC then val else instantiate1LiftFastU v val d fuel'
          let b' := if bC then body else instantiate1LiftFastU v body d1 fuel'
          mkLetE ty' v' b' lmeta
    else handoff1LiftXPU v e d
  | .proj sn i sub =>
    if bvarOfData sub.data ≤ d then e
    else mkProj sn i (instantiate1LiftFastU v sub d fuel)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e

private theorem instantiate1LiftFastU_eq (v : Expr md) :
    ∀ (e : Expr md) (d : UInt64) (fuel : UInt32),
      d.toNat < 32767 →
      instantiate1LiftFastU v e d fuel = instantiate1LiftP v e d.toNat := by
  intro e
  induction e with
  | bvar i =>
    intro d fuel _
    rw [instantiate1LiftFastU, instantiate1LiftP.eq_def]
    by_cases hd0 : d == 0
    · have hdn : d.toNat = 0 := by
        have hdeq : d = 0 := beq_iff_eq.mp hd0; subst hdeq; rfl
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
    intro d fuel hd
    rw [instantiate1LiftFastU]; dsimp only
    split
    · rename_i hlf
      have hcf := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hlf)
      split
      · rename_i hla
        have hca := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hla)
        rw [instantiate1LiftP_app, hcf, hca]; rfl
      · rw [instantiate1LiftP_app, hcf, iha d fuel hd]
    · split
      · rename_i hla
        have hca := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hla)
        rw [instantiate1LiftP_app, hca, ihf d fuel hd]
      · split
        · exact handoff1LiftXPU_eq ..
        · rw [instantiate1LiftP_app, ihf d _ hd, iha d _ hd]
  | lam ty body m iht ihb =>
    intro d fuel hd
    rw [instantiate1LiftFastU]
    split
    · rename_i hd1
      have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
      dsimp only; split
      · rename_i hlt
        have hct := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hlt)
        split
        · rename_i hlb
          have hcb := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1LiftP_lam, hct, ← hadd, hcb]; rfl
        · rw [instantiate1LiftP_lam, hct, ← hadd, ihb (d + 1) fuel hlt1]
      · split
        · rename_i hlb
          have hcb := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1LiftP_lam, ← hadd, hcb, iht d fuel hd]
        · split
          · exact handoff1LiftXPU_eq ..
          · rw [instantiate1LiftP_lam, iht d _ hd, ← hadd, ihb (d + 1) _ hlt1]
    · exact handoff1LiftXPU_eq ..
  | forallE ty body m iht ihb =>
    intro d fuel hd
    rw [instantiate1LiftFastU]
    split
    · rename_i hd1
      have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
      dsimp only; split
      · rename_i hlt
        have hct := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hlt)
        split
        · rename_i hlb
          have hcb := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1LiftP_forallE, hct, ← hadd, hcb]; rfl
        · rw [instantiate1LiftP_forallE, hct, ← hadd, ihb (d + 1) fuel hlt1]
      · split
        · rename_i hlb
          have hcb := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1LiftP_forallE, ← hadd, hcb, iht d fuel hd]
        · split
          · exact handoff1LiftXPU_eq ..
          · rw [instantiate1LiftP_forallE, iht d _ hd, ← hadd, ihb (d + 1) _ hlt1]
    · exact handoff1LiftXPU_eq ..
  | letE ty val body lmeta iht ihv ihb =>
    intro d fuel hd
    rw [instantiate1LiftFastU]
    split
    · rename_i hd1
      have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
      dsimp only; split
      · rename_i hall
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        have hct := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hall.1.1)
        have hcv := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hall.1.2)
        have hcb := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hall.2)
        rw [instantiate1LiftP_letE, hct, hcv, ← hadd, hcb]; rfl
      · split
        · exact handoff1LiftXPU_eq ..
        · rw [instantiate1LiftP_letE, ← hadd]
          have ht : ∀ f', (if bvarOfData ty.data ≤ d then ty
              else instantiate1LiftFastU v ty d f') = instantiate1LiftP v ty d.toNat := by
            intro f'; split
            · rename_i h; exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le hd h)).symm
            · exact iht d f' hd
          have hv : ∀ f', (if bvarOfData val.data ≤ d then val
              else instantiate1LiftFastU v val d f') = instantiate1LiftP v val d.toNat := by
            intro f'; split
            · rename_i h; exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le hd h)).symm
            · exact ihv d f' hd
          have hb : ∀ f', (if bvarOfData body.data ≤ d + 1 then body
              else instantiate1LiftFastU v body (d + 1) f') = instantiate1LiftP v body (d + 1).toNat := by
            intro f'; split
            · rename_i h; exact (instantiate1LiftP_cut (bvarB_le_of_bvarOfData_le hlt1 h)).symm
            · exact ihb (d + 1) f' hlt1
          rw [ht, hv, hb]
    · exact handoff1LiftXPU_eq ..
  | proj sn i sub ih =>
    intro d fuel hd
    rw [instantiate1LiftFastU]
    split
    · rename_i hls
      have hcs := instantiate1LiftP_cut (v := v) (bvarB_le_of_bvarOfData_le hd hls)
      rw [instantiate1LiftP_proj, hcs]; rfl
    · rw [instantiate1LiftP_proj, ih d fuel hd]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d fuel _
    rw [instantiate1LiftFastU]
    exact (instantiate1LiftP_cut (by simp [bvarB_eq, bvarBound])).symm

@[noinline] def instantiate1LiftDispatch (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ =>
    if i = d then Expr.liftLooseBVars d 0 v else Expr.mkBvar (i - 1)
  | e, hcut =>
    if d < 32767 then
      instantiate1LiftFastU v e (UInt64.ofNat d) branchFuelInit
    else
      resTerm (instantiate1LiftXP v .empty e d hcut)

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
      simpa [hdu] using instantiate1LiftFastU_eq v _ (UInt64.ofNat d) branchFuelInit (by omega)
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

/-- Cold fallback when binder depth ever reaches `2^32 - 1`. -/
@[noinline] def fallback1XP (v : Expr md) (memo : FastMemo (instantiate1P v))
    (e : Expr md) (d : Nat) : Squash (ResXPI (instantiate1P v) e d) :=
  Squash.mk (⟨instantiate1P v e d, rfl⟩, memo)

/-- Non-compound child of `instantiate1XPU`: returns `e` by reference without
reading `e.data` on atoms; fast `dU == 0` path for `.bvar`. -/
@[inline] def leaf1PU (v : @& Expr md) (e : @& Expr md) (dU : UInt64)
    (hc : isCompound e = false) : { r : Expr md // r = instantiate1P v e dU.toNat } :=
  match h : e with
  | .bvar i =>
    if hd0 : dU == 0 then
      have hdn : dU.toNat = 0 := by have hdeq : dU = 0 := beq_iff_eq.mp hd0; subst hdeq; rfl
      ⟨if i == 0 then v else Expr.mkBvar (i - 1), by
        subst h
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
        rw [hdn, instantiate1P]; simp only [hcut, ↓reduceIte]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · have hgt : i > 0 := by omega
          have hbeq : (i == 0) = false := beq_false_of_ne hi0
          simp [hi0, hbeq, hgt]⟩
    else
      let d := dU.toNat
      if hi : i < d then
        ⟨e, by subst h; exact (instantiate1P_cut (by simp [bvarB_eq, bvarBound]; omega)).symm⟩
      else
        ⟨if i = d then v else Expr.mkBvar (i - 1), by
          subst h; dsimp only [d] at hi ⊢
          have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ dU.toNat := by simp [bvarB_eq, bvarBound]; omega
          rw [instantiate1P]; simp only [hcut, ↓reduceIte]
          by_cases hid : i = dU.toNat
          · simp [hid]
          · have hgt : i > dU.toNat := by omega
            simp [hid, hgt]⟩
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    ⟨e, by subst h; exact (instantiate1P_cut (by simp [bvarB_eq, bvarBound])).symm⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by subst h; simp [isCompound])

/-- Outlined `.bvar` worker for `instantiate1XPUCore` (1 hot copy in L1i cache). -/
@[noinline, specialize md] def leaf1BVar (v : @& Expr md) (e : @& Expr md) (dU : UInt64)
    (hc : isCompound e = false) : { r : Expr md // r = instantiate1P v e dU.toNat } :=
  leaf1PU v e dU hc

/-- Unboxed child step of `instantiate1XPUCore` at depth `dU`: single `bvarLeDecU` cutoff,
ultra-tiny inline `dU == 0 && i == 0` fast path returning `v` directly, and `@[noinline] leaf1BVar`
for other live `.bvar`s with zero `Prod` allocation. -/
@[inline] def enter1PU (v : @& (Expr md)) (e : @& (Expr md)) (dU : UInt64)
    (memo : FastMemo (instantiate1P v))
    (rec : (hcut : ¬ e.bvarB ≤ dU.toNat) → Squash (ResXPI (instantiate1P v) e dU.toNat)) :
    Squash (ResXPI (instantiate1P v) e dU.toNat) :=
  @dite _ (e.bvarB ≤ dU.toNat) (bvarLeDecU e dU)
    (fun hcut => Squash.mk (⟨e, (instantiate1P_cut hcut).symm⟩, memo))
    (fun hcut =>
      match h : e with
      | .bvar i =>
        if hfast : dU == 0 && i == 0 then
          have hdeq : dU = 0 := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hfast).1
          have hieq : i = 0 := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hfast).2
          Squash.mk (⟨v, by
            subst hdeq; subst hieq
            rw [UInt64.toNat_zero] at hcut; rw [UInt64.toNat_zero, instantiate1P]; simp [hcut]⟩, memo)
        else Squash.mk (h ▸ leaf1BVar v e dU (by rw [h]; rfl), memo)
      | _ => rec hcut)

/-- Binder-body child step of `instantiate1XPUCore` at depth `dU + 1 ≠ 0`: omits the
unreachable `dU == 0` check so `instantiate1XPUCore` stays compact in L1i cache. -/
@[inline] def enter1PUBody (v : @& (Expr md)) (e : @& (Expr md)) (dU : UInt64)
    (memo : FastMemo (instantiate1P v))
    (rec : (hcut : ¬ e.bvarB ≤ dU.toNat) → Squash (ResXPI (instantiate1P v) e dU.toNat)) :
    Squash (ResXPI (instantiate1P v) e dU.toNat) :=
  @dite _ (e.bvarB ≤ dU.toNat) (bvarLeDecU e dU)
    (fun hcut => Squash.mk (⟨e, (instantiate1P_cut hcut).symm⟩, memo))
    (fun hcut =>
      match h : e with
      | .bvar _ => Squash.mk (h ▸ leaf1BVar v e dU (by rw [h]; rfl), memo)
      | _ => rec hcut)

mutual

/-- Entry of `instantiate1XPU`: checks `withExcl` + `FastMemo.sharedU` ONCE. -/
@[noinline, specialize md] def instantiate1XPU (v : @& (Expr md)) (memo : FastMemo (instantiate1P v))
    (e : @& (Expr md)) (dU : UInt64) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (instantiate1P v) e dU.toNat) :=
  withExcl e fun excl =>
    if excl then instantiate1XPUCore v memo e dU hcut
    else memo.sharedU e dU fun _ => instantiate1XPUCore v memo e dU hcut
termination_by (sizeOf e, (1 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (by omega)

/-- Structural body of `instantiate1XPU`: fits compactly in L1i cache. -/
@[noinline, specialize md] def instantiate1XPUCore (v : @& (Expr md)) (memo : FastMemo (instantiate1P v))
    (e : @& (Expr md)) (dU : UInt64) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (instantiate1P v) e dU.toNat) :=
  match h : e with
  | .app f a =>
    enter1PU v f dU memo (instantiate1XPU v memo f dU) |>.lift fun (⟨f', hf⟩, memo) =>
    enter1PU v a dU memo (instantiate1XPU v memo a dU) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [instantiate1P_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enter1PU v ty dU memo (instantiate1XPU v memo ty dU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enter1PUBody v body (dU + 1) memo (instantiate1XPU v memo body (dU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLam ty' b' m, by rw [instantiate1P_lam, ht, hb, hd1]⟩, memo)
    else h ▸ fallback1XP v memo e dU.toNat
  | .forallE ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enter1PU v ty dU memo (instantiate1XPU v memo ty dU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enter1PUBody v body (dU + 1) memo (instantiate1XPU v memo body (dU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkForallE ty' b' m, by rw [instantiate1P_forallE, ht, hb, hd1]⟩, memo)
    else h ▸ fallback1XP v memo e dU.toNat
  | .letE ty val body lmeta =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enter1PUBody v ty dU memo (instantiate1XPU v memo ty dU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enter1PUBody v val dU memo (instantiate1XPU v memo val dU) |>.lift fun (⟨v', hv⟩, memo) =>
      enter1PUBody v body (dU + 1) memo (instantiate1XPU v memo body (dU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [instantiate1P_letE, ht, hv, hb, hd1]⟩, memo)
    else h ▸ fallback1XP v memo e dU.toNat
  | .proj sn i sub =>
    enter1PU v sub dU memo (instantiate1XPU v memo sub dU) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [instantiate1P_proj, hs]⟩, memo)
  | .bvar _ => Squash.mk (h ▸ leaf1BVar v e dU (by rw [h]; rfl), memo)
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (instantiate1P_cut (by rw [h]; simp [bvarB_eq, bvarBound])).symm⟩, memo)
termination_by (sizeOf e, (0 : Nat))
decreasing_by
  all_goals apply Prod.Lex.left; simp +arith +decide

end

/-- The walk of `instantiate1C` (delegates to unboxed `instantiate1XPU`). -/
@[inline] def instantiate1XP (v : @& (Expr md)) (memo : FastMemo (instantiate1P v))
    (e : @& (Expr md)) (d : Nat) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXPI (instantiate1P v) e d) :=
  if hd : d < 4294967295 then
    let dU := UInt64.ofNat d
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    hdu ▸ instantiate1XPU v memo e dU (hdu.symm ▸ hcut)
  else fallback1XP v memo e d

/-- Cold handoff from `instantiate1FastU` when `fuel == 0` or `d ≥ 32766`:
outlined so the hot direct walk fits compactly in L1i cache. -/
@[noinline, specialize md] def handoff1XPU (v : @& Expr md) (e : @& Expr md)
    (d : UInt64) : Expr md :=
  @dite _ (e.bvarB ≤ d.toNat) (bvarLeDecU e d)
    (fun _ => e)
    (fun hcut => resTerm (instantiate1XPU v .empty e d hcut))

private theorem handoff1XPU_eq (v e : Expr md) (d : UInt64) :
    handoff1XPU v e d = instantiate1P v e d.toNat := by
  unfold handoff1XPU; split
  · rename_i hcut; exact (instantiate1P_cut hcut).symm
  · exact resTerm_eq _

/-- Single-pass `branchFuel`-to-`instantiate1XPU` direct descent: zero pre-scan,
skips closed siblings without recursion, linear spines never decrement `fuel`, and
`fuel == 0` on 2-live nodes hands the current subtree straight to `instantiate1XPU`. -/
@[specialize md] def instantiate1FastU (v : @& Expr md) (e : @& Expr md)
    (d : UInt64) (fuel : UInt32) : Expr md :=
  match e with
  | .bvar i =>
    if d == 0 then
      if i == 0 then v else Expr.mkBvar (i - 1)
    else
      let dNat := d.toNat
      if i < dNat then e else if i = dNat then v else Expr.mkBvar (i - 1)
  | .app f a =>
    let bf := bvarOfData f.data
    let ba := bvarOfData a.data
    if bf ≤ d then
      if ba ≤ d then e
      else mkApp f (instantiate1FastU v a d fuel)
    else if ba ≤ d then
      mkApp (instantiate1FastU v f d fuel) a
    else
      let bothC := isNotBVar a && isNotBVar f
      if bothC && fuel == 0 then handoff1XPU v e d
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkApp (instantiate1FastU v f d fuel') (instantiate1FastU v a d fuel')
  | .lam ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkLam ty (instantiate1FastU v body d1 fuel) m
      else if bb ≤ d1 then
        mkLam (instantiate1FastU v ty d fuel) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoff1XPU v e d
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkLam (instantiate1FastU v ty d fuel') (instantiate1FastU v body d1 fuel') m
    else handoff1XPU v e d
  | .forallE ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkForallE ty (instantiate1FastU v body d1 fuel) m
      else if bb ≤ d1 then
        mkForallE (instantiate1FastU v ty d fuel) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoff1XPU v e d
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkForallE (instantiate1FastU v ty d fuel') (instantiate1FastU v body d1 fuel') m
    else handoff1XPU v e d
  | .letE ty val body lmeta =>
    if d < 32766 then
      let d1 := d + 1
      let tyC := bvarOfData ty.data ≤ d
      let vC := bvarOfData val.data ≤ d
      let bC := bvarOfData body.data ≤ d1
      if tyC && vC && bC then e
      else
        let tyLC := !tyC && isNotBVar ty
        let vLC := !vC && isNotBVar val
        let bLC := !bC && isNotBVar body
        let multi := (tyLC && vLC) || (tyLC && bLC) || (vLC && bLC)
        if multi && fuel == 0 then handoff1XPU v e d
        else
          let fuel' := if multi then fuel - 1 else fuel
          let ty' := if tyC then ty else instantiate1FastU v ty d fuel'
          let v' := if vC then val else instantiate1FastU v val d fuel'
          let b' := if bC then body else instantiate1FastU v body d1 fuel'
          mkLetE ty' v' b' lmeta
    else handoff1XPU v e d
  | .proj sn i sub =>
    if bvarOfData sub.data ≤ d then e
    else mkProj sn i (instantiate1FastU v sub d fuel)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e

private theorem instantiate1FastU_eq (v : Expr md) :
    ∀ (e : Expr md) (d : UInt64) (fuel : UInt32),
      d.toNat < 32767 →
      instantiate1FastU v e d fuel = instantiate1P v e d.toNat := by
  intro e
  induction e with
  | bvar i =>
    intro d fuel _
    rw [instantiate1FastU, instantiate1P.eq_def]
    by_cases hd0 : d == 0
    · have hdn : d.toNat = 0 := by
        have hdeq : d = 0 := beq_iff_eq.mp hd0; subst hdeq; rfl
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
    intro d fuel hd
    rw [instantiate1FastU]; dsimp only
    split
    · rename_i hlf
      have hcf := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hlf)
      split
      · rename_i hla
        have hca := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hla)
        rw [instantiate1P_app, hcf, hca]; rfl
      · rw [instantiate1P_app, hcf, iha d fuel hd]
    · split
      · rename_i hla
        have hca := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hla)
        rw [instantiate1P_app, hca, ihf d fuel hd]
      · split
        · exact handoff1XPU_eq ..
        · rw [instantiate1P_app, ihf d _ hd, iha d _ hd]
  | lam ty body m iht ihb =>
    intro d fuel hd
    rw [instantiate1FastU]
    split
    · rename_i hd1
      have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
      dsimp only; split
      · rename_i hlt
        have hct := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hlt)
        split
        · rename_i hlb
          have hcb := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1P_lam, hct, ← hadd, hcb]; rfl
        · rw [instantiate1P_lam, hct, ← hadd, ihb (d + 1) fuel hlt1]
      · split
        · rename_i hlb
          have hcb := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1P_lam, ← hadd, hcb, iht d fuel hd]
        · split
          · exact handoff1XPU_eq ..
          · rw [instantiate1P_lam, iht d _ hd, ← hadd, ihb (d + 1) _ hlt1]
    · exact handoff1XPU_eq ..
  | forallE ty body m iht ihb =>
    intro d fuel hd
    rw [instantiate1FastU]
    split
    · rename_i hd1
      have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
      dsimp only; split
      · rename_i hlt
        have hct := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hlt)
        split
        · rename_i hlb
          have hcb := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1P_forallE, hct, ← hadd, hcb]; rfl
        · rw [instantiate1P_forallE, hct, ← hadd, ihb (d + 1) fuel hlt1]
      · split
        · rename_i hlb
          have hcb := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hlb)
          rw [instantiate1P_forallE, ← hadd, hcb, iht d fuel hd]
        · split
          · exact handoff1XPU_eq ..
          · rw [instantiate1P_forallE, iht d _ hd, ← hadd, ihb (d + 1) _ hlt1]
    · exact handoff1XPU_eq ..
  | letE ty val body lmeta iht ihv ihb =>
    intro d fuel hd
    rw [instantiate1FastU]
    split
    · rename_i hd1
      have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
      dsimp only; split
      · rename_i hall
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        have hct := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hall.1.1)
        have hcv := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hall.1.2)
        have hcb := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hlt1 hall.2)
        rw [instantiate1P_letE, hct, hcv, ← hadd, hcb]; rfl
      · split
        · exact handoff1XPU_eq ..
        · rw [instantiate1P_letE, ← hadd]
          have ht : ∀ f', (if bvarOfData ty.data ≤ d then ty
              else instantiate1FastU v ty d f') = instantiate1P v ty d.toNat := by
            intro f'; split
            · rename_i h; exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le hd h)).symm
            · exact iht d f' hd
          have hv : ∀ f', (if bvarOfData val.data ≤ d then val
              else instantiate1FastU v val d f') = instantiate1P v val d.toNat := by
            intro f'; split
            · rename_i h; exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le hd h)).symm
            · exact ihv d f' hd
          have hb : ∀ f', (if bvarOfData body.data ≤ d + 1 then body
              else instantiate1FastU v body (d + 1) f') = instantiate1P v body (d + 1).toNat := by
            intro f'; split
            · rename_i h; exact (instantiate1P_cut (bvarB_le_of_bvarOfData_le hlt1 h)).symm
            · exact ihb (d + 1) f' hlt1
          rw [ht, hv, hb]
    · exact handoff1XPU_eq ..
  | proj sn i sub ih =>
    intro d fuel hd
    rw [instantiate1FastU]
    split
    · rename_i hls
      have hcs := instantiate1P_cut (v := v) (bvarB_le_of_bvarOfData_le hd hls)
      rw [instantiate1P_proj, hcs]; rfl
    · rw [instantiate1P_proj, ih d fuel hd]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d fuel _
    rw [instantiate1FastU]
    exact (instantiate1P_cut (by simp [bvarB_eq, bvarBound])).symm

@[noinline] def instantiate1Dispatch (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ => if i = d then v else Expr.mkBvar (i - 1)
  | e, hcut =>
    if d < 32767 then
      instantiate1FastU v e (UInt64.ofNat d) branchFuelInit
    else
      resTerm (instantiate1XP v .empty e d hcut)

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
      simpa [hdu] using instantiate1FastU_eq v _ (UInt64.ofNat d) branchFuelInit (by omega)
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

/-- Cold fallback when binder depth ever reaches `2^32 - 1`. -/
@[noinline] def fallbackListXP (vs : Array (Expr md)) (k : Nat)
    (memo : FastMemo (fun e d => instantiateListP vs e k d)) (e : Expr md) (d : Nat) :
    Squash (ResXPI (fun e d => instantiateListP vs e k d) e d) :=
  Squash.mk (⟨instantiateListP vs e k d, rfl⟩, memo)

/-- Child step of `instantiateListXPUCore`: single `bvarLeDecU` cutoff catches all
atoms, bound bvars, and closed compound nodes; live `.bvar`s call `@[noinline] leafListBVar`
with zero `Prod` allocation (keeping `instantiateListXPUCore` ultra-compact in L1i cache). -/
@[inline] def enterListPU (vs : @& Array (Expr md)) (e : @& (Expr md)) (k : Nat) (dU : UInt64)
    (_hk : ¬ k = 0)
    (memo : FastMemo (fun e d => instantiateListP vs e k d))
    (onBVar : (i : Nat) → e = .bvar i → { r : Expr md // r = instantiateListP vs e k dU.toNat })
    (rec : (hcut : ¬ e.bvarB ≤ dU.toNat) → Squash (ResXPI (fun e d => instantiateListP vs e k d) e dU.toNat)) :
    Squash (ResXPI (fun e d => instantiateListP vs e k d) e dU.toNat) :=
  @dite _ (e.bvarB ≤ dU.toNat) (bvarLeDecU e dU)
    (fun hcut => Squash.mk (⟨e, (instantiateListP_cut hcut).symm⟩, memo))
    (fun hcut =>
      match e with
      | .bvar i => Squash.mk (onBVar i rfl, memo)
      | _ => rec hcut)

mutual

/-- Outlined `.bvar` leaf worker for `instantiateListXPU`: keeps 1 hot copy in L1i cache
instead of 11 inlined copies, with fast `dU == 0` path and zero leaf reconstructions. -/
@[noinline, specialize md] def leafListBVar (vs : @& Array (Expr md)) (k : Nat) (e : @& Expr md)
    (dU : UInt64) (hk : ¬ k = 0) (i : Nat) (h : e = .bvar i) :
    { r : Expr md // r = instantiateListP vs e k dU.toNat } :=
  if hd0 : dU == 0 then
    have hdn : dU.toNat = 0 := by have hdeq : dU = 0 := beq_iff_eq.mp hd0; subst hdeq; rfl
    if hlt : i < k then
      if hv : i < vs.size then
        let w := vs[i]
        if hz : i = 0 then
          ⟨w, by
            subst h
            have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
            rw [hdn, instantiateListP.eq_def]
            simp only [hk, hcut, Nat.not_lt_zero, Nat.sub_zero, hlt, hv, w, ↓reduceIte, ↓reduceDIte]
            simp [hz]⟩
        else
          @dite _ (w.bvarB ≤ 0) (bvarLeDecU w 0)
            (fun hw => ⟨w, by
              subst h
              have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
              rw [hdn, instantiateListP.eq_def]; simp [hk, hcut, hlt, hv, w, hw]⟩)
            (fun hw =>
              match reentListPU vs k dU i hlt w hz (hdn ▸ hw) with
              | ⟨r, hr⟩ => ⟨r, by
                subst h
                have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
                rw [hdn, instantiateListP.eq_def]; simp [hk, hcut, hlt, hv, w, hz, hw, hdn ▸ hr]⟩)
      else
        ⟨e, by
          subst h
          have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
          rw [hdn, instantiateListP.eq_def]; simp [hk, hcut, hlt, hv]⟩
    else
      ⟨Expr.mkBvar (i - k), by
        subst h
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
        rw [hdn, instantiateListP.eq_def]; simp [hk, hcut, hlt]⟩
  else
    let d := dU.toNat
    if hi : i < d then
      ⟨e, by subst h; exact (instantiateListP_cut (by simp [bvarB_eq, bvarBound]; omega)).symm⟩
    else if hlt : i - d < k then
      if hv : i - d < vs.size then
        let w := vs[i - d]
        if hz : i - d = 0 then
          ⟨w, by
            subst h; dsimp only [w, d] at hi hlt hv hz ⊢
            have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ dU.toNat := by simp [bvarB_eq, bvarBound]; omega
            rw [instantiateListP.eq_def]; simp only [hk, hcut, hi, hlt, hv, ↓reduceIte, ↓reduceDIte]; simp [hz]⟩
        else
          @dite _ (w.bvarB ≤ d) (bvarLeDecU w dU)
            (fun hw => ⟨w, by
              subst h; dsimp only [w, d] at hi hlt hv hz hw ⊢
              have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ dU.toNat := by simp [bvarB_eq, bvarBound]; omega
              rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt, hv, hw]⟩)
            (fun hw =>
              match reentListPU vs k dU (i - d) hlt w hz hw with
              | ⟨r, hr⟩ => ⟨r, by
                subst h; dsimp only [w, d] at hi hlt hv hz hw hr ⊢
                have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ dU.toNat := by simp [bvarB_eq, bvarBound]; omega
                rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt, hv, hz, hw, hr]⟩)
      else
        ⟨e, by
          subst h; dsimp only [d] at hi hlt hv ⊢
          have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ dU.toNat := by simp [bvarB_eq, bvarBound]; omega
          rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt, hv]⟩
    else
      ⟨Expr.mkBvar (i - k), by
        subst h; dsimp only [d] at hi hlt ⊢
        have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ dU.toNat := by simp [bvarB_eq, bvarBound]; omega
        rw [instantiateListP.eq_def]; simp [hk, hcut, hi, hlt]⟩
termination_by (k, (0 : Nat), (0 : Nat))
decreasing_by
  all_goals (apply Prod.Lex.left; omega)

/-- Re-entry of `leafListBVar` at shorter live prefix `j` under a fresh memo. -/
@[noinline, specialize md] def reentListPU (vs : @& Array (Expr md)) (k : Nat) (dU : UInt64)
    (j : Nat) (_hj : j < k) (w : @& (Expr md)) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ dU.toNat) :
    { r : Expr md // r = instantiateListP vs w j dU.toNat } :=
  ⟨resTerm (instantiateListXPU vs j .empty w dU h0 hw), resTerm_eq _⟩
termination_by (j, sizeOf w, (3 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Entry of `instantiateListXPU`: checks `withExcl` + `FastMemo.sharedU` ONCE. -/
@[noinline, specialize md] def instantiateListXPU (vs : @& Array (Expr md)) (k : Nat)
    (memo : FastMemo (fun e d => instantiateListP vs e k d)) (e : @& (Expr md)) (dU : UInt64)
    (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (fun e d => instantiateListP vs e k d) e dU.toNat) :=
  withExcl e fun excl =>
    if excl then instantiateListXPUCore vs k memo e dU hk hcut
    else memo.sharedU e dU fun _ => instantiateListXPUCore vs k memo e dU hk hcut
termination_by (k, sizeOf e, (2 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Structural body of `instantiateListXPU`: fits compactly in L1i cache. -/
@[noinline, specialize md] def instantiateListXPUCore (vs : @& Array (Expr md)) (k : Nat)
    (memo : FastMemo (fun e d => instantiateListP vs e k d)) (e : @& (Expr md)) (dU : UInt64)
    (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (fun e d => instantiateListP vs e k d) e dU.toNat) :=
  match h : e with
  | .app f a =>
    enterListPU vs f k dU hk memo (leafListBVar vs k f dU hk)
      (instantiateListXPU vs k memo f dU hk) |>.lift fun (⟨f', hf⟩, memo) =>
    enterListPU vs a k dU hk memo (leafListBVar vs k a dU hk)
      (instantiateListXPU vs k memo a dU hk) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by dsimp only at hf ha ⊢; rw [instantiateListP_app vs f a k dU.toNat hk, hf, ha]⟩, memo)
  | .lam ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterListPU vs ty k dU hk memo (leafListBVar vs k ty dU hk)
        (instantiateListXPU vs k memo ty dU hk) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterListPU vs body k (dU + 1) hk memo (leafListBVar vs k body (dU + 1) hk)
        (instantiateListXPU vs k memo body (dU + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLam ty' b' m, by dsimp only at ht hb ⊢; rw [instantiateListP_lam vs ty body m k dU.toNat hk, ht, hb, hd1]⟩, memo)
    else h ▸ fallbackListXP vs k memo e dU.toNat
  | .forallE ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterListPU vs ty k dU hk memo (leafListBVar vs k ty dU hk)
        (instantiateListXPU vs k memo ty dU hk) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterListPU vs body k (dU + 1) hk memo (leafListBVar vs k body (dU + 1) hk)
        (instantiateListXPU vs k memo body (dU + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkForallE ty' b' m, by dsimp only at ht hb ⊢; rw [instantiateListP_forallE vs ty body m k dU.toNat hk, ht, hb, hd1]⟩, memo)
    else h ▸ fallbackListXP vs k memo e dU.toNat
  | .letE ty val body lmeta =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterListPU vs ty k dU hk memo (leafListBVar vs k ty dU hk)
        (instantiateListXPU vs k memo ty dU hk) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterListPU vs val k dU hk memo (leafListBVar vs k val dU hk)
        (instantiateListXPU vs k memo val dU hk) |>.lift fun (⟨v', hv⟩, memo) =>
      enterListPU vs body k (dU + 1) hk memo (leafListBVar vs k body (dU + 1) hk)
        (instantiateListXPU vs k memo body (dU + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLetE ty' v' b' lmeta, by dsimp only at ht hv hb ⊢; rw [instantiateListP_letE vs ty val body lmeta k dU.toNat hk, ht, hv, hb, hd1]⟩, memo)
    else h ▸ fallbackListXP vs k memo e dU.toNat
  | .proj sn i sub =>
    enterListPU vs sub k dU hk memo (leafListBVar vs k sub dU hk)
      (instantiateListXPU vs k memo sub dU hk) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by dsimp only at hs ⊢; rw [instantiateListP_proj vs sub sn i k dU.toNat hk, hs]⟩, memo)
  | .bvar i => Squash.mk (h ▸ leafListBVar vs k e dU hk i h, memo)
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (instantiateListP_cut (by rw [h]; simp [bvarB_eq, bvarBound])).symm⟩, memo)
termination_by (k, sizeOf e, (1 : Nat))
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (exact Prod.Lex.right _ (Prod.Lex.left _ _ (by simp +arith +decide)))
    | (exact Prod.Lex.right _ (Prod.Lex.right _ (by omega)))

end

/-- The walk of `instantiateListC` (delegates to unboxed `instantiateListXPU`). -/
@[inline] def instantiateListXP (vs : @& Array (Expr md)) (k : Nat)
    (memo : FastMemo (fun e d => instantiateListP vs e k d)) (e : @& (Expr md)) (d : Nat)
    (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXPI (fun e d => instantiateListP vs e k d) e d) :=
  if hd : d < 4294967295 then
    let dU := UInt64.ofNat d
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    hdu ▸ instantiateListXPU vs k memo e dU hk (hdu.symm ▸ hcut)
  else fallbackListXP vs k memo e d

/-- Cold handoff from `instantiateListFastU` when `fuel == 0` or `d ≥ 32766`:
outlined so the hot direct walk fits compactly in L1i cache. -/
@[noinline, specialize md] def handoffListXPU (vs : @& Array (Expr md)) (k : Nat)
    (e : @& Expr md) (d : UInt64) (hk : ¬ k = 0) : Expr md :=
  @dite _ (e.bvarB ≤ d.toNat) (bvarLeDecU e d)
    (fun _ => e)
    (fun hcut => resTerm (instantiateListXPU vs k .empty e d hk hcut))

private theorem handoffListXPU_eq (vs : Array (Expr md)) (k : Nat) (e : Expr md)
    (d : UInt64) (hk : ¬ k = 0) :
    handoffListXPU vs k e d hk = instantiateListP vs e k d.toNat := by
  unfold handoffListXPU; split
  · rename_i hcut; exact (instantiateListP_cut hcut).symm
  · exact resTerm_eq _

mutual

/-- Single-pass re-entry for `instantiateListC` at shorter live prefix `j < k`. -/
@[noinline, specialize md] def reentListFast (vs : @& Array (Expr md)) (k : Nat) (d : Nat)
    (j : Nat) (_hj : j < k) (w : @& Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) : Expr md :=
  if d < 32767 then
    instantiateListFastU vs j w (UInt64.ofNat d) branchFuelInit h0
  else
    resTerm (instantiateListXP vs j .empty w d h0 hw)
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- Single-pass `branchFuel`-to-`instantiateListXPU` direct descent: zero pre-scan,
skips closed siblings without recursion, linear spines never decrement `fuel`, and
`fuel == 0` on 2-live nodes hands the current subtree straight to `instantiateListXPU`. -/
@[specialize md] def instantiateListFastU (vs : @& Array (Expr md)) (k : Nat)
    (e : @& Expr md) (d : UInt64) (fuel : UInt32) (hk : ¬ k = 0) : Expr md :=
  match e with
  | .bvar i =>
    let dNat := d.toNat
    if i < dNat then e
    else
      let j := i - dNat
      if hlt : j < k then
        if hv : j < vs.size then
          let w := vs[j]
          if hz : j = 0 then w
          else
            @dite _ (w.bvarB ≤ dNat) (bvarLeDecU w d)
              (fun _ => w)
              (fun hw => reentListFast vs k dNat j hlt w hz hw)
        else e
      else Expr.mkBvar (i - k)
  | .app f a =>
    let bf := bvarOfData f.data
    let ba := bvarOfData a.data
    if bf ≤ d then
      if ba ≤ d then e
      else mkApp f (instantiateListFastU vs k a d fuel hk)
    else if ba ≤ d then
      mkApp (instantiateListFastU vs k f d fuel hk) a
    else
      let bothC := isNotBVar a && isNotBVar f
      if bothC && fuel == 0 then handoffListXPU vs k e d hk
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkApp (instantiateListFastU vs k f d fuel' hk) (instantiateListFastU vs k a d fuel' hk)
  | .lam ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkLam ty (instantiateListFastU vs k body d1 fuel hk) m
      else if bb ≤ d1 then
        mkLam (instantiateListFastU vs k ty d fuel hk) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoffListXPU vs k e d hk
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkLam (instantiateListFastU vs k ty d fuel' hk) (instantiateListFastU vs k body d1 fuel' hk) m
    else handoffListXPU vs k e d hk
  | .forallE ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkForallE ty (instantiateListFastU vs k body d1 fuel hk) m
      else if bb ≤ d1 then
        mkForallE (instantiateListFastU vs k ty d fuel hk) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoffListXPU vs k e d hk
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkForallE (instantiateListFastU vs k ty d fuel' hk) (instantiateListFastU vs k body d1 fuel' hk) m
    else handoffListXPU vs k e d hk
  | .letE ty val body lmeta =>
    if d < 32766 then
      let d1 := d + 1
      let tyC := bvarOfData ty.data ≤ d
      let vC := bvarOfData val.data ≤ d
      let bC := bvarOfData body.data ≤ d1
      if tyC && vC && bC then e
      else
        let tyLC := !tyC && isNotBVar ty
        let vLC := !vC && isNotBVar val
        let bLC := !bC && isNotBVar body
        let multi := (tyLC && vLC) || (tyLC && bLC) || (vLC && bLC)
        if multi && fuel == 0 then handoffListXPU vs k e d hk
        else
          let fuel' := if multi then fuel - 1 else fuel
          let ty' := if tyC then ty else instantiateListFastU vs k ty d fuel' hk
          let v' := if vC then val else instantiateListFastU vs k val d fuel' hk
          let b' := if bC then body else instantiateListFastU vs k body d1 fuel' hk
          mkLetE ty' v' b' lmeta
    else handoffListXPU vs k e d hk
  | .proj sn i sub =>
    if bvarOfData sub.data ≤ d then e
    else mkProj sn i (instantiateListFastU vs k sub d fuel hk)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

private theorem instantiateListFastU_eq (vs : Array (Expr md)) :
    ∀ (k : Nat) (e : Expr md) (d : UInt64) (fuel : UInt32) (hk : ¬ k = 0),
      d.toNat < 32767 →
      instantiateListFastU vs k e d fuel hk = instantiateListP vs e k d.toNat := by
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
        have h := ihk j hj w (UInt64.ofNat d) branchFuelInit h0 (by omega)
        rwa [hdu] at h
      · exact resTerm_eq _
    intro e
    induction e with
    | bvar i =>
      intro d fuel hk _
      rw [instantiateListFastU.eq_def, instantiateListP.eq_def]; dsimp only
      by_cases hlt : i < d.toNat
      · have hcut : (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp [hlt, hcut]
      · have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp only [hlt, hk, hcut, ↓reduceIte]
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
      intro d fuel hk hd
      rw [instantiateListFastU.eq_def]; dsimp only
      split
      · rename_i hlf
        have hcf := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hlf)
        split
        · rename_i hla
          have hca := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hla)
          rw [instantiateListP_app vs f a k d.toNat hk, hcf, hca]; rfl
        · rw [instantiateListP_app vs f a k d.toNat hk, hcf, iha d fuel hk hd]
      · split
        · rename_i hla
          have hca := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hla)
          rw [instantiateListP_app vs f a k d.toNat hk, hca, ihf d fuel hk hd]
        · split
          · exact handoffListXPU_eq ..
          · rw [instantiateListP_app vs f a k d.toNat hk, ihf d _ hk hd, iha d _ hk hd]
    | lam ty body m iht ihb =>
      intro d fuel hk hd
      rw [instantiateListFastU.eq_def]; dsimp only
      split
      · rename_i hd1
        have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
        split
        · rename_i hlt
          have hct := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hlt)
          split
          · rename_i hlb
            have hcb := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateListP_lam vs ty body m k d.toNat hk, hct, ← hadd, hcb]; rfl
          · rw [instantiateListP_lam vs ty body m k d.toNat hk, hct, ← hadd, ihb (d + 1) fuel hk hlt1]
        · split
          · rename_i hlb
            have hcb := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateListP_lam vs ty body m k d.toNat hk, ← hadd, hcb, iht d fuel hk hd]
          · split
            · exact handoffListXPU_eq ..
            · rw [instantiateListP_lam vs ty body m k d.toNat hk, iht d _ hk hd, ← hadd, ihb (d + 1) _ hk hlt1]
      · exact handoffListXPU_eq ..
    | forallE ty body m iht ihb =>
      intro d fuel hk hd
      rw [instantiateListFastU.eq_def]; dsimp only
      split
      · rename_i hd1
        have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
        split
        · rename_i hlt
          have hct := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hlt)
          split
          · rename_i hlb
            have hcb := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateListP_forallE vs ty body m k d.toNat hk, hct, ← hadd, hcb]; rfl
          · rw [instantiateListP_forallE vs ty body m k d.toNat hk, hct, ← hadd, ihb (d + 1) fuel hk hlt1]
        · split
          · rename_i hlb
            have hcb := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateListP_forallE vs ty body m k d.toNat hk, ← hadd, hcb, iht d fuel hk hd]
          · split
            · exact handoffListXPU_eq ..
            · rw [instantiateListP_forallE vs ty body m k d.toNat hk, iht d _ hk hd, ← hadd, ihb (d + 1) _ hk hlt1]
      · exact handoffListXPU_eq ..
    | letE ty val body lmeta iht ihv ihb =>
      intro d fuel hk hd
      rw [instantiateListFastU.eq_def]; dsimp only
      split
      · rename_i hd1
        have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
        split
        · rename_i hall
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
          have hct := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hall.1.1)
          have hcv := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hall.1.2)
          have hcb := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hall.2)
          rw [instantiateListP_letE vs ty val body lmeta k d.toNat hk, hct, hcv, ← hadd, hcb]; rfl
        · split
          · exact handoffListXPU_eq ..
          · rw [instantiateListP_letE vs ty val body lmeta k d.toNat hk, ← hadd]
            have ht : ∀ f', (if bvarOfData ty.data ≤ d then ty
                else instantiateListFastU vs k ty d f' hk) = instantiateListP vs ty k d.toNat := by
              intro f'; split
              · rename_i h; exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le hd h)).symm
              · exact iht d f' hk hd
            have hv : ∀ f', (if bvarOfData val.data ≤ d then val
                else instantiateListFastU vs k val d f' hk) = instantiateListP vs val k d.toNat := by
              intro f'; split
              · rename_i h; exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le hd h)).symm
              · exact ihv d f' hk hd
            have hb : ∀ f', (if bvarOfData body.data ≤ d + 1 then body
                else instantiateListFastU vs k body (d + 1) f' hk) = instantiateListP vs body k (d + 1).toNat := by
              intro f'; split
              · rename_i h; exact (instantiateListP_cut (bvarB_le_of_bvarOfData_le hlt1 h)).symm
              · exact ihb (d + 1) f' hk hlt1
            rw [ht, hv, hb]
      · exact handoffListXPU_eq ..
    | proj sn i sub ih =>
      intro d fuel hk hd
      rw [instantiateListFastU.eq_def]; dsimp only
      split
      · rename_i hls
        have hcs := instantiateListP_cut (vs := vs) (k := k) (bvarB_le_of_bvarOfData_le hd hls)
        rw [instantiateListP_proj vs sub sn i k d.toNat hk, hcs]; rfl
      · rw [instantiateListP_proj vs sub sn i k d.toNat hk, ih d fuel hk hd]
    | fvar _ _ | sort _ | const _ _ | lit _ =>
      intro d fuel hk _
      rw [instantiateListFastU.eq_def]; dsimp only
      exact (instantiateListP_cut (by simp [bvarB_eq, bvarBound])).symm

@[noinline] def instantiateListDispatch (vs : @& Array (Expr md)) (k : Nat)
    (e : @& Expr md) (d : Nat) (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  if d < 32767 then
    instantiateListFastU vs k e (UInt64.ofNat d) branchFuelInit hk
  else
    resTerm (instantiateListXP vs k .empty e d hk hcut)

theorem instantiateListDispatch_eq (vs : Array (Expr md)) (k : Nat) (e : Expr md) (d : Nat)
    (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) :
    instantiateListDispatch vs k e d hk hcut = instantiateListP vs e k d := by
  unfold instantiateListDispatch
  split
  · rename_i hd
    have hdu : (UInt64.ofNat d).toNat = d := by
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    have h := instantiateListFastU_eq vs k e (UInt64.ofNat d) branchFuelInit hk (by omega)
    rwa [hdu] at h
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

/-- Cold fallback when binder depth ever reaches `2^32 - 1`. -/
@[noinline] def fallbackRevXP (vs : Array (Expr md)) (n k : Nat)
    (memo : FastMemo (fun e d => instantiateRevP vs n e k d)) (e : Expr md) (d : Nat) :
    Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e d) :=
  Squash.mk (⟨instantiateRevP vs n e k d, rfl⟩, memo)

/-- Child step of `instantiateRevXPUCore` at depth `dU`: single `bvarLeDecU` cutoff,
ultra-tiny inline `dU == 0 && i == 0 && n != 0` fast path returning `vs[n1]` directly
(avoiding `leafRevBVar` call on `.bvar 0` at depth 0), and `@[noinline] leafRevBVar`
for other live `.bvar`s with zero `Prod` allocation. -/
@[inline] def enterRevPU (vs : @& Array (Expr md)) (n n1 : Nat) (e : @& (Expr md)) (k : Nat) (dU : UInt64)
    (hk : ¬ k = 0) (hn : n ≤ vs.size) (hn1 : n1 = n - 1)
    (memo : FastMemo (fun e d => instantiateRevP vs n e k d))
    (onBVar : (i : Nat) → e = .bvar i → ¬ e.bvarB ≤ dU.toNat →
      { r : Expr md // r = instantiateRevP vs n e k dU.toNat })
    (rec : (hcut : ¬ e.bvarB ≤ dU.toNat) → Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e dU.toNat)) :
    Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e dU.toNat) :=
  @dite _ (e.bvarB ≤ dU.toNat) (bvarLeDecU e dU)
    (fun hcut => Squash.mk (⟨e, (instantiateRevP_cut hcut).symm⟩, memo))
    (fun hcut =>
      match e with
      | .bvar i =>
        if hfast : dU == 0 && i == 0 && n != 0 then
          have h12 := (Bool.and_eq_true .. |>.mp hfast).1
          have hdeq : dU = 0 := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp h12).1
          have hieq : i = 0 := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp h12).2
          have hne : n ≠ 0 := by
            have := (Bool.and_eq_true .. |>.mp hfast).2
            simpa [bne_iff_ne] using this
          have hlt : n1 < vs.size := by omega
          Squash.mk (⟨vs[n1]'hlt, by
            subst hdeq; subst hieq
            have hidx : n1 = n - 1 - 0 := by omega
            have hkpos : 0 < k := Nat.pos_of_ne_zero hk
            have hnpos : 0 < n := Nat.pos_of_ne_zero hne
            rw [UInt64.toNat_zero] at hcut
            dsimp only
            rw [UInt64.toNat_zero, instantiateRevP.eq_def]
            simp [hk, hcut, hkpos, hnpos, hn, hidx]⟩, memo)
        else Squash.mk (onBVar i rfl hcut, memo)
      | _ => rec hcut)

/-- Binder-body child step of `instantiateRevXPUCore` at depth `dU + 1 ≠ 0`: omits the
unreachable `dU == 0` check so `instantiateRevXPUCore` stays compact in L1i cache. -/
@[inline] def enterRevPUBody (vs : @& Array (Expr md)) (n _n1 : Nat) (e : @& (Expr md)) (k : Nat) (dU : UInt64)
    (_hk : ¬ k = 0) (_hn : n ≤ vs.size) (_hn1 : _n1 = n - 1)
    (memo : FastMemo (fun e d => instantiateRevP vs n e k d))
    (onBVar : (i : Nat) → e = .bvar i → ¬ e.bvarB ≤ dU.toNat →
      { r : Expr md // r = instantiateRevP vs n e k dU.toNat })
    (rec : (hcut : ¬ e.bvarB ≤ dU.toNat) → Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e dU.toNat)) :
    Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e dU.toNat) :=
  @dite _ (e.bvarB ≤ dU.toNat) (bvarLeDecU e dU)
    (fun hcut => Squash.mk (⟨e, (instantiateRevP_cut hcut).symm⟩, memo))
    (fun hcut =>
      match e with
      | .bvar i => Squash.mk (onBVar i rfl hcut, memo)
      | _ => rec hcut)

mutual

/-- Outlined `.bvar` leaf worker for `instantiateRevXPU`: 1 hot L1i copy with fast `dU == 0`
path, precomputed `n1 = n - 1`, no redundant `i < d` branch (guaranteed false by `hcut`),
and zero leaf reconstructions. -/
@[noinline, specialize md] def leafRevBVar (vs : @& Array (Expr md)) (n n1 k : Nat) (e : @& Expr md)
    (dU : UInt64) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hn1 : n1 = n - 1) (i : Nat) (h : e = .bvar i)
    (hcut : ¬ e.bvarB ≤ dU.toNat) :
    { r : Expr md // r = instantiateRevP vs n e k dU.toNat } :=
  if hd0 : dU == 0 then
    have hdn : dU.toNat = 0 := by have hdeq : dU = 0 := beq_iff_eq.mp hd0; subst hdeq; rfl
    if hlt : i < k then
      if hn' : i < n then
        let w := vs[n1 - i]'(by omega)
        if hz : i = 0 then
          ⟨w, by
            subst h; dsimp only [w]
            have hidx : n1 - i = n - 1 - i := by omega
            have hcut0 : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
            rw [hdn, instantiateRevP.eq_def]
            simp only [hk, hcut0, Nat.not_lt_zero, Nat.sub_zero, hlt, hn', hn, and_self, hidx, ↓reduceIte, ↓reduceDIte]
            simp [hz]⟩
        else
          @dite _ (w.bvarB ≤ 0) (bvarLeDecU w 0)
            (fun hw => ⟨w, by
              subst h; dsimp only [w] at hw ⊢
              have hidx : n1 - i = n - 1 - i := by omega
              simp only [hidx] at hw ⊢
              have hcut0 : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
              rw [hdn, instantiateRevP.eq_def]; simp [hk, hcut0, hlt, hn', hn, hw]⟩)
            (fun hw =>
              match reentRevPU vs n n1 k dU hn hn1 i hlt w hz (hdn ▸ hw) with
              | ⟨r, hr⟩ => ⟨r, by
                subst h; dsimp only [w] at hw hr ⊢
                have hidx : n1 - i = n - 1 - i := by omega
                simp only [hidx] at hw hr ⊢
                have hcut0 : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
                rw [hdn, instantiateRevP.eq_def]; simp [hk, hcut0, hlt, hn', hn, hz, hw, hdn ▸ hr]⟩)
      else
        ⟨e, by
          subst h
          have hcut0 : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
          rw [hdn, instantiateRevP.eq_def]; simp [hk, hcut0, hlt, hn']⟩
    else
      ⟨Expr.mkBvar (i - k), by
        subst h
        have hcut0 : ¬ (Expr.bvar (md := md) i).bvarB ≤ 0 := by simp [bvarB_eq, bvarBound]
        rw [hdn, instantiateRevP.eq_def]; simp [hk, hcut0, hlt]⟩
  else
    let d := dU.toNat
    have hi : ¬ i < d := by
      have hb : (Expr.bvar (md := md) i).bvarB = i + 1 := by simp [bvarB_eq, bvarBound]
      rw [h, hb] at hcut; omega
    let j := i - d
    if hlt : j < k then
      if hn' : j < n then
        let w := vs[n1 - j]'(by omega)
        if hz : j = 0 then
          ⟨w, by
            subst h; dsimp only [w, j, d] at hi hlt hn' hz ⊢
            have hidx : n1 - (i - dU.toNat) = n - 1 - (i - dU.toNat) := by omega
            rw [instantiateRevP.eq_def]
            simp only [hk, hcut, hi, hlt, hn', hn, and_self, hidx, ↓reduceIte, ↓reduceDIte]
            simp [hz]⟩
        else
          @dite _ (w.bvarB ≤ d) (bvarLeDecU w dU)
            (fun hw => ⟨w, by
              subst h; dsimp only [w, j, d] at hi hlt hn' hz hw ⊢
              have hidx : n1 - (i - dU.toNat) = n - 1 - (i - dU.toNat) := by omega
              simp only [hidx] at hw ⊢
              rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt, hn', hn, hw]⟩)
            (fun hw =>
              match reentRevPU vs n n1 k dU hn hn1 j hlt w hz hw with
              | ⟨r, hr⟩ => ⟨r, by
                subst h; dsimp only [w, j, d] at hi hlt hn' hz hw hr ⊢
                have hidx : n1 - (i - dU.toNat) = n - 1 - (i - dU.toNat) := by omega
                simp only [hidx] at hw hr ⊢
                rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt, hn', hn, hz, hw, hr]⟩)
      else
        ⟨e, by
          subst h; dsimp only [j, d] at hi hlt hn' ⊢
          rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt, hn']⟩
    else
      ⟨Expr.mkBvar (i - k), by
        subst h; dsimp only [j, d] at hi hlt ⊢
        rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, hlt]⟩
termination_by (k, (0 : Nat), (0 : Nat))
decreasing_by
  all_goals (apply Prod.Lex.left; omega)

/-- Re-entry of `leafRevBVar` at shorter live prefix `j` under a fresh memo. -/
@[noinline, specialize md] def reentRevPU (vs : @& Array (Expr md)) (n n1 k : Nat) (dU : UInt64)
    (hn : n ≤ vs.size) (hn1 : n1 = n - 1)
    (j : Nat) (_hj : j < k) (w : @& (Expr md)) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ dU.toNat) :
    { r : Expr md // r = instantiateRevP vs n w j dU.toNat } :=
  ⟨resTerm (instantiateRevXPU vs n n1 j .empty w dU h0 hn hn1 hw), resTerm_eq _⟩
termination_by (j, sizeOf w, (3 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Entry of `instantiateRevXPU`: checks `withExcl` + `FastMemo.sharedU` ONCE. -/
@[noinline, specialize md] def instantiateRevXPU (vs : @& Array (Expr md)) (n n1 k : Nat)
    (memo : FastMemo (fun e d => instantiateRevP vs n e k d)) (e : @& (Expr md)) (dU : UInt64)
    (hk : ¬ k = 0) (hn : n ≤ vs.size) (hn1 : n1 = n - 1) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e dU.toNat) :=
  withExcl e fun excl =>
    if excl then instantiateRevXPUCore vs n n1 k memo e dU hk hn hn1 hcut
    else memo.sharedU e dU fun _ => instantiateRevXPUCore vs n n1 k memo e dU hk hn hn1 hcut
termination_by (k, sizeOf e, (2 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Structural body of `instantiateRevXPU`: fits compactly in L1i cache. -/
@[noinline, specialize md] def instantiateRevXPUCore (vs : @& Array (Expr md)) (n n1 k : Nat)
    (memo : FastMemo (fun e d => instantiateRevP vs n e k d)) (e : @& (Expr md)) (dU : UInt64)
    (hk : ¬ k = 0) (hn : n ≤ vs.size) (hn1 : n1 = n - 1) (hcut : ¬ e.bvarB ≤ dU.toNat) :
    Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e dU.toNat) :=
  match h : e with
  | .app f a =>
    enterRevPU vs n n1 f k dU hk hn hn1 memo (leafRevBVar vs n n1 k f dU hk hn hn1)
      (instantiateRevXPU vs n n1 k memo f dU hk hn hn1) |>.lift fun (⟨f', hf⟩, memo) =>
    enterRevPU vs n n1 a k dU hk hn hn1 memo (leafRevBVar vs n n1 k a dU hk hn hn1)
      (instantiateRevXPU vs n n1 k memo a dU hk hn hn1) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by dsimp only at hf ha ⊢; rw [instantiateRevP_app vs n f a k dU.toNat hk, hf, ha]⟩, memo)
  | .lam ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterRevPU vs n n1 ty k dU hk hn hn1 memo (leafRevBVar vs n n1 k ty dU hk hn hn1)
        (instantiateRevXPU vs n n1 k memo ty dU hk hn hn1) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterRevPUBody vs n n1 body k (dU + 1) hk hn hn1 memo (leafRevBVar vs n n1 k body (dU + 1) hk hn hn1)
        (instantiateRevXPU vs n n1 k memo body (dU + 1) hk hn hn1) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLam ty' b' m, by dsimp only at ht hb ⊢; rw [instantiateRevP_lam vs n ty body m k dU.toNat hk, ht, hb, hd1]⟩, memo)
    else h ▸ fallbackRevXP vs n k memo e dU.toNat
  | .forallE ty body m =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterRevPU vs n n1 ty k dU hk hn hn1 memo (leafRevBVar vs n n1 k ty dU hk hn hn1)
        (instantiateRevXPU vs n n1 k memo ty dU hk hn hn1) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterRevPUBody vs n n1 body k (dU + 1) hk hn hn1 memo (leafRevBVar vs n n1 k body (dU + 1) hk hn hn1)
        (instantiateRevXPU vs n n1 k memo body (dU + 1) hk hn hn1) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkForallE ty' b' m, by dsimp only at ht hb ⊢; rw [instantiateRevP_forallE vs n ty body m k dU.toNat hk, ht, hb, hd1]⟩, memo)
    else h ▸ fallbackRevXP vs n k memo e dU.toNat
  | .letE ty val body lmeta =>
    if hdb : dU < 4294967295 then
      have hd1 : (dU + 1).toNat = dU.toNat + 1 := uint64_add_one_toNat_lt32 hdb
      enterRevPUBody vs n n1 ty k dU hk hn hn1 memo (leafRevBVar vs n n1 k ty dU hk hn hn1)
        (instantiateRevXPU vs n n1 k memo ty dU hk hn hn1) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterRevPUBody vs n n1 val k dU hk hn hn1 memo (leafRevBVar vs n n1 k val dU hk hn hn1)
        (instantiateRevXPU vs n n1 k memo val dU hk hn hn1) |>.lift fun (⟨v', hv⟩, memo) =>
      enterRevPUBody vs n n1 body k (dU + 1) hk hn hn1 memo (leafRevBVar vs n n1 k body (dU + 1) hk hn hn1)
        (instantiateRevXPU vs n n1 k memo body (dU + 1) hk hn hn1) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLetE ty' v' b' lmeta, by dsimp only at ht hv hb ⊢; rw [instantiateRevP_letE vs n ty val body lmeta k dU.toNat hk, ht, hv, hb, hd1]⟩, memo)
    else h ▸ fallbackRevXP vs n k memo e dU.toNat
  | .proj sn i sub =>
    enterRevPU vs n n1 sub k dU hk hn hn1 memo (leafRevBVar vs n n1 k sub dU hk hn hn1)
      (instantiateRevXPU vs n n1 k memo sub dU hk hn hn1) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by dsimp only at hs ⊢; rw [instantiateRevP_proj vs n sub sn i k dU.toNat hk, hs]⟩, memo)
  | .bvar i => Squash.mk (h ▸ leafRevBVar vs n n1 k e dU hk hn hn1 i h (h ▸ hcut), memo)
  | .fvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (instantiateRevP_cut (by rw [h]; simp [bvarB_eq, bvarBound])).symm⟩, memo)
termination_by (k, sizeOf e, (1 : Nat))
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (exact Prod.Lex.right _ (Prod.Lex.left _ _ (by simp +arith +decide)))
    | (exact Prod.Lex.right _ (Prod.Lex.right _ (by omega)))

end

/-- The walk of `instantiateRevRange` (delegates to unboxed `instantiateRevXPU`). -/
@[inline] def instantiateRevXP (vs : @& Array (Expr md)) (n k : Nat)
    (memo : FastMemo (fun e d => instantiateRevP vs n e k d)) (e : @& (Expr md)) (d : Nat)
    (hk : ¬ k = 0) (hn : n ≤ vs.size) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXPI (fun e d => instantiateRevP vs n e k d) e d) :=
  if hd : d < 4294967295 then
    let dU := UInt64.ofNat d
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    hdu ▸ instantiateRevXPU vs n (n - 1) k memo e dU hk hn rfl (hdu.symm ▸ hcut)
  else fallbackRevXP vs n k memo e d

/-- Cold handoff from `instantiateRevFastU` when `fuel == 0` or `d ≥ 32766`:
outlined so the hot direct walk fits compactly in L1i cache. -/
@[noinline, specialize md] def handoffRevXPU (vs : @& Array (Expr md)) (n n1 k : Nat)
    (e : @& Expr md) (d : UInt64) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hn1 : n1 = n - 1) : Expr md :=
  @dite _ (e.bvarB ≤ d.toNat) (bvarLeDecU e d)
    (fun _ => e)
    (fun hcut => resTerm (instantiateRevXPU vs n n1 k .empty e d hk hn hn1 hcut))

private theorem handoffRevXPU_eq (vs : Array (Expr md)) (n n1 k : Nat) (e : Expr md)
    (d : UInt64) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hn1 : n1 = n - 1) :
    handoffRevXPU vs n n1 k e d hk hn hn1 = instantiateRevP vs n e k d.toNat := by
  unfold handoffRevXPU; split
  · rename_i hcut; exact (instantiateRevP_cut hcut).symm
  · exact resTerm_eq _

mutual

/-- Single-pass re-entry for `instantiateRevRange` at shorter live prefix `j < k`. -/
@[noinline, specialize md] def reentRevFast (vs : @& Array (Expr md)) (n n1 k d : Nat)
    (hn : n ≤ vs.size) (hn1 : n1 = n - 1)
    (j : Nat) (_hj : j < k) (w : @& Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) : Expr md :=
  if d < 32767 then
    instantiateRevFastU vs n n1 j w (UInt64.ofNat d) branchFuelInit h0 hn hn1
  else
    resTerm (instantiateRevXP vs n j .empty w d h0 hn hw)
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- Single-pass `branchFuel`-to-`instantiateRevXPU` direct descent: zero pre-scan,
binds child `bvarOfData` once, uses 1-instruction `isNotBVar`, precomputed `n1 = n - 1`,
and hands off `fuel == 0` 2-compound subtrees to `instantiateRevXPU`. -/
@[specialize md] def instantiateRevFastU (vs : @& Array (Expr md)) (n n1 k : Nat)
    (e : @& Expr md) (d : UInt64) (fuel : UInt32) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hn1 : n1 = n - 1) : Expr md :=
  match e with
  | .bvar i =>
    let dNat := d.toNat
    if i < dNat then e
    else
      let j := i - dNat
      if hlt : j < k then
        if hn' : j < n then
          let w := vs[n1 - j]'(by omega)
          if hz : j = 0 then w
          else
            @dite _ (w.bvarB ≤ dNat) (bvarLeDecU w d)
              (fun _ => w)
              (fun hw => reentRevFast vs n n1 k dNat hn hn1 j hlt w hz hw)
        else e
      else Expr.mkBvar (i - k)
  | .app f a =>
    let bf := bvarOfData f.data
    let ba := bvarOfData a.data
    if bf ≤ d then
      if ba ≤ d then e
      else mkApp f (instantiateRevFastU vs n n1 k a d fuel hk hn hn1)
    else if ba ≤ d then
      mkApp (instantiateRevFastU vs n n1 k f d fuel hk hn hn1) a
    else
      let bothC := isNotBVar a && isNotBVar f
      if bothC && fuel == 0 then handoffRevXPU vs n n1 k e d hk hn hn1
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkApp (instantiateRevFastU vs n n1 k f d fuel' hk hn hn1)
              (instantiateRevFastU vs n n1 k a d fuel' hk hn hn1)
  | .lam ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkLam ty (instantiateRevFastU vs n n1 k body d1 fuel hk hn hn1) m
      else if bb ≤ d1 then
        mkLam (instantiateRevFastU vs n n1 k ty d fuel hk hn hn1) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoffRevXPU vs n n1 k e d hk hn hn1
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkLam (instantiateRevFastU vs n n1 k ty d fuel' hk hn hn1)
                (instantiateRevFastU vs n n1 k body d1 fuel' hk hn hn1) m
    else handoffRevXPU vs n n1 k e d hk hn hn1
  | .forallE ty body m =>
    if d < 32766 then
      let d1 := d + 1
      let bty := bvarOfData ty.data
      let bb := bvarOfData body.data
      if bty ≤ d then
        if bb ≤ d1 then e
        else mkForallE ty (instantiateRevFastU vs n n1 k body d1 fuel hk hn hn1) m
      else if bb ≤ d1 then
        mkForallE (instantiateRevFastU vs n n1 k ty d fuel hk hn hn1) body m
      else
        let bothC := isNotBVar ty && isNotBVar body
        if bothC && fuel == 0 then handoffRevXPU vs n n1 k e d hk hn hn1
        else
          let fuel' := if bothC then fuel - 1 else fuel
          mkForallE (instantiateRevFastU vs n n1 k ty d fuel' hk hn hn1)
                    (instantiateRevFastU vs n n1 k body d1 fuel' hk hn hn1) m
    else handoffRevXPU vs n n1 k e d hk hn hn1
  | .letE ty val body lmeta =>
    if d < 32766 then
      let d1 := d + 1
      let tyC := bvarOfData ty.data ≤ d
      let vC := bvarOfData val.data ≤ d
      let bC := bvarOfData body.data ≤ d1
      if tyC && vC && bC then e
      else
        let tyLC := !tyC && isNotBVar ty
        let vLC := !vC && isNotBVar val
        let bLC := !bC && isNotBVar body
        let multi := (tyLC && vLC) || (tyLC && bLC) || (vLC && bLC)
        if multi && fuel == 0 then handoffRevXPU vs n n1 k e d hk hn hn1
        else
          let fuel' := if multi then fuel - 1 else fuel
          let ty' := if tyC then ty else instantiateRevFastU vs n n1 k ty d fuel' hk hn hn1
          let v' := if vC then val else instantiateRevFastU vs n n1 k val d fuel' hk hn hn1
          let b' := if bC then body else instantiateRevFastU vs n n1 k body d1 fuel' hk hn hn1
          mkLetE ty' v' b' lmeta
    else handoffRevXPU vs n n1 k e d hk hn hn1
  | .proj sn i sub =>
    if bvarOfData sub.data ≤ d then e
    else mkProj sn i (instantiateRevFastU vs n n1 k sub d fuel hk hn hn1)
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => e
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

private theorem instantiateRevFastU_eq (vs : Array (Expr md)) (n n1 : Nat)
    (hn : n ≤ vs.size) (hn1 : n1 = n - 1) :
    ∀ (k : Nat) (e : Expr md) (d : UInt64) (fuel : UInt32) (hk : ¬ k = 0),
      d.toNat < 32767 →
      instantiateRevFastU vs n n1 k e d fuel hk hn hn1 = instantiateRevP vs n e k d.toNat := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hreent : ∀ (d : Nat) (j : Nat) (hj : j < k) (w : Expr md) (h0 : ¬ j = 0)
        (hw : ¬ w.bvarB ≤ d),
        reentRevFast vs n n1 k d hn hn1 j hj w h0 hw = instantiateRevP vs n w j d := by
      intro d j hj w h0 hw
      rw [reentRevFast.eq_def]
      split
      · rename_i hd
        have hdu : (UInt64.ofNat d).toNat = d := by
          simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
        have h := ihk j hj w (UInt64.ofNat d) branchFuelInit h0 (by omega)
        rwa [hdu] at h
      · exact resTerm_eq _
    intro e
    induction e with
    | bvar i =>
      intro d fuel hk _
      rw [instantiateRevFastU.eq_def, instantiateRevP.eq_def]; dsimp only
      by_cases hlt : i < d.toNat
      · have hcut : (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp [hlt, hcut]
      · have hcut : ¬ (Expr.bvar (md := md) i).bvarB ≤ d.toNat := by simp [bvarB_eq, bvarBound]; omega
        simp only [hlt, hk, hcut, ↓reduceIte]
        split
        · rename_i hlt'
          split
          · rename_i hn'
            have hidx : n1 - (i - d.toNat) = n - 1 - (i - d.toNat) := by omega
            simp only [hn', hn, and_self, ↓reduceDIte, hidx]
            split
            · rename_i hz; simp [hz]
            · rename_i hz
              split
              · rename_i hw; simp [hw]
              · rename_i hw
                simp only [hz, hw, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact hreent d.toNat (i - d.toNat) hlt' _ hz hw
          · rename_i hn'; simp [hn']
        · rfl
    | app f a ihf iha =>
      intro d fuel hk hd
      rw [instantiateRevFastU.eq_def]; dsimp only
      split
      · rename_i hlf
        have hcf := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hlf)
        split
        · rename_i hla
          have hca := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hla)
          rw [instantiateRevP_app vs n f a k d.toNat hk, hcf, hca]; rfl
        · rw [instantiateRevP_app vs n f a k d.toNat hk, hcf, iha d fuel hk hd]
      · split
        · rename_i hla
          have hca := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hla)
          rw [instantiateRevP_app vs n f a k d.toNat hk, hca, ihf d fuel hk hd]
        · split
          · exact handoffRevXPU_eq ..
          · rw [instantiateRevP_app vs n f a k d.toNat hk, ihf d _ hk hd, iha d _ hk hd]
    | lam ty body m iht ihb =>
      intro d fuel hk hd
      rw [instantiateRevFastU.eq_def]; dsimp only
      split
      · rename_i hd1
        have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
        split
        · rename_i hlt
          have hct := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hlt)
          split
          · rename_i hlb
            have hcb := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateRevP_lam vs n ty body m k d.toNat hk, hct, ← hadd, hcb]; rfl
          · rw [instantiateRevP_lam vs n ty body m k d.toNat hk, hct, ← hadd, ihb (d + 1) fuel hk hlt1]
        · split
          · rename_i hlb
            have hcb := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateRevP_lam vs n ty body m k d.toNat hk, ← hadd, hcb, iht d fuel hk hd]
          · split
            · exact handoffRevXPU_eq ..
            · rw [instantiateRevP_lam vs n ty body m k d.toNat hk, iht d _ hk hd, ← hadd, ihb (d + 1) _ hk hlt1]
      · exact handoffRevXPU_eq ..
    | forallE ty body m iht ihb =>
      intro d fuel hk hd
      rw [instantiateRevFastU.eq_def]; dsimp only
      split
      · rename_i hd1
        have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
        split
        · rename_i hlt
          have hct := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hlt)
          split
          · rename_i hlb
            have hcb := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateRevP_forallE vs n ty body m k d.toNat hk, hct, ← hadd, hcb]; rfl
          · rw [instantiateRevP_forallE vs n ty body m k d.toNat hk, hct, ← hadd, ihb (d + 1) fuel hk hlt1]
        · split
          · rename_i hlb
            have hcb := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hlb)
            rw [instantiateRevP_forallE vs n ty body m k d.toNat hk, ← hadd, hcb, iht d fuel hk hd]
          · split
            · exact handoffRevXPU_eq ..
            · rw [instantiateRevP_forallE vs n ty body m k d.toNat hk, iht d _ hk hd, ← hadd, ihb (d + 1) _ hk hlt1]
      · exact handoffRevXPU_eq ..
    | letE ty val body lmeta iht ihv ihb =>
      intro d fuel hk hd
      rw [instantiateRevFastU.eq_def]; dsimp only
      split
      · rename_i hd1
        have ⟨hadd, hlt1⟩ := uint64_add_one_lt_32767 hd1
        split
        · rename_i hall
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
          have hct := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hall.1.1)
          have hcv := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hall.1.2)
          have hcb := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hlt1 hall.2)
          rw [instantiateRevP_letE vs n ty val body lmeta k d.toNat hk, hct, hcv, ← hadd, hcb]; rfl
        · split
          · exact handoffRevXPU_eq ..
          · rw [instantiateRevP_letE vs n ty val body lmeta k d.toNat hk, ← hadd]
            have ht : ∀ f', (if bvarOfData ty.data ≤ d then ty
                else instantiateRevFastU vs n n1 k ty d f' hk hn hn1) = instantiateRevP vs n ty k d.toNat := by
              intro f'; split
              · rename_i h; exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le hd h)).symm
              · exact iht d f' hk hd
            have hv : ∀ f', (if bvarOfData val.data ≤ d then val
                else instantiateRevFastU vs n n1 k val d f' hk hn hn1) = instantiateRevP vs n val k d.toNat := by
              intro f'; split
              · rename_i h; exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le hd h)).symm
              · exact ihv d f' hk hd
            have hb : ∀ f', (if bvarOfData body.data ≤ d + 1 then body
                else instantiateRevFastU vs n n1 k body (d + 1) f' hk hn hn1) = instantiateRevP vs n body k (d + 1).toNat := by
              intro f'; split
              · rename_i h; exact (instantiateRevP_cut (bvarB_le_of_bvarOfData_le hlt1 h)).symm
              · exact ihb (d + 1) f' hk hlt1
            rw [ht, hv, hb]
      · exact handoffRevXPU_eq ..
    | proj sn i sub ih =>
      intro d fuel hk hd
      rw [instantiateRevFastU.eq_def]; dsimp only
      split
      · rename_i hls
        have hcs := instantiateRevP_cut (vs := vs) (n := n) (k := k) (bvarB_le_of_bvarOfData_le hd hls)
        rw [instantiateRevP_proj vs n sub sn i k d.toNat hk, hcs]; rfl
      · rw [instantiateRevP_proj vs n sub sn i k d.toNat hk, ih d fuel hk hd]
    | fvar _ _ | sort _ | const _ _ | lit _ =>
      intro d fuel hk _
      rw [instantiateRevFastU.eq_def]; dsimp only
      exact (instantiateRevP_cut (by simp [bvarB_eq, bvarBound])).symm

private theorem reentRevFast_eq (vs : Array (Expr md)) (n n1 k d : Nat)
    (hn : n ≤ vs.size) (hn1 : n1 = n - 1)
    (j : Nat) (hj : j < k) (w : Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) :
    reentRevFast vs n n1 k d hn hn1 j hj w h0 hw = instantiateRevP vs n w j d := by
  rw [reentRevFast.eq_def]
  split
  · rename_i hd
    have hdu : (UInt64.ofNat d).toNat = d := by
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    have h := instantiateRevFastU_eq vs n n1 hn hn1 j w (UInt64.ofNat d) branchFuelInit h0 (by omega)
    rwa [hdu] at h
  · exact resTerm_eq _

/-- Inline `.bvar` + single-pass `branchFuel`-to-`instantiateRevXPU` dispatch for
`instantiateRevRange`: handles bare `.bvar j` directly, runs single-pass `instantiateRevFastU`
with precomputed `n1 = n - 1`, and hands off only deep branching subtrees to `instantiateRevXPU`. -/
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
          (fun hw => reentRevFast vs n (n - 1) k d hn rfl (i - d) hlt w hz hw)
    else Expr.mkBvar (i - k)
  | e, hcut =>
    if d < 32767 then
      instantiateRevFastU vs n (n - 1) k e (UInt64.ofNat d) branchFuelInit hk hn rfl
    else
      resTerm (instantiateRevXP vs n k .empty e d hk hn hcut)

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
          exact reentRevFast_eq vs n (n - 1) k d hn rfl _ hlt _ hz hw
    · rfl
  | _ =>
    dsimp only [instantiateRevDispatch]
    split
    · rename_i hd
      have hdu : (UInt64.ofNat d).toNat = d := by
        simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      simpa [hdu] using instantiateRevFastU_eq vs n (n - 1) hn rfl k _ (UInt64.ofNat d) branchFuelInit hk (by omega)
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

/-- Child step of `abstract1XPSlow`: leaves skip `e.data`, compound nodes use `fvarLeDec`. -/
@[inline] def enterAbs1P (d : Nat) (e : @& (Expr md)) (k : Nat) (memo : (FastMemo (md := md)) (abstract1P d))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXPI (abstract1P d) e k)) :
    Squash (ResXPI (abstract1P d) e k) :=
  if hc : isCompound e then
    @dite _ (e.fvarB ≤ d) (fvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (abstract1P_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e k fun _ => rec hcut)
  else
    Squash.mk (leafAbs1P d e k (Bool.eq_false_iff.mpr hc), memo)

/-- DAG-memoized fallback of `abstract1XP` when `d ≥ 32767` or `k ≥ 2^32 - 1`:
zero leaf reconstructions. -/
@[noinline, specialize md] def abstract1XPSlow (d : Nat) (memo : (FastMemo (md := md)) (abstract1P d))
    (e : @& (Expr md)) (k : Nat) (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstract1P d) e k) :=
  match h : e with
  | .app f a =>
    enterAbs1P d f k memo (abstract1XPSlow d memo f k) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbs1P d a k memo (abstract1XPSlow d memo a k) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstract1P_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    enterAbs1P d ty k memo (abstract1XPSlow d memo ty k) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d body (k + 1) memo (abstract1XPSlow d memo body (k + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [abstract1P_lam, ht, hb]⟩, memo)
  | .forallE ty body m =>
    enterAbs1P d ty k memo (abstract1XPSlow d memo ty k) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d body (k + 1) memo (abstract1XPSlow d memo body (k + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [abstract1P_forallE, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterAbs1P d ty k memo (abstract1XPSlow d memo ty k) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d val k memo (abstract1XPSlow d memo val k) |>.lift fun (⟨v', hv⟩, memo) =>
    enterAbs1P d body (k + 1) memo (abstract1XPSlow d memo body (k + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstract1P_letE, ht, hv, hb]⟩, memo)
  | .proj sn i sub =>
    enterAbs1P d sub k memo (abstract1XPSlow d memo sub k) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstract1P_proj, hs]⟩, memo)
  | .fvar _ _ => Squash.mk (h ▸ leafAbs1P d e k (by rw [h]; rfl), memo)
  | .bvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (abstract1P_cut (by rw [h]; simp [fvarB_eq, fvarRange])).symm⟩, memo)

/-- Outlined `.fvar` leaf worker for `abstract1XPUCore` (1 hot copy in L1i cache). -/
@[noinline, specialize md] def leafAbs1FVar (d : Nat) (e : @& Expr md) (kU : UInt64)
    (hc : isCompound e = false) : { r : Expr md // r = abstract1P d e kU.toNat } :=
  leafAbs1P d e kU.toNat hc

/-- Unboxed child step of `abstract1XPUCore`: single `fvarLeDecU` cutoff catches all
non-fvar atoms, untouched fvars, and closed compounds; live `.fvar`s call `@[noinline] leafAbs1FVar`. -/
@[inline] def enterAbs1PU (d : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : dU.toNat < 32767)
    (e : @& (Expr md)) (kU : UInt64) (memo : (FastMemo (md := md)) (abstract1P d))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXPI (abstract1P d) e kU.toNat)) :
    Squash (ResXPI (abstract1P d) e kU.toNat) :=
  @dite _ (e.fvarB ≤ d) (hdu ▸ fvarLeDecU e dU hd)
    (fun hcut => Squash.mk (⟨e, (abstract1P_cut hcut).symm⟩, memo))
    (fun hcut =>
      match h : e with
      | .fvar .. => Squash.mk (h ▸ leafAbs1FVar d e kU (by rw [h]; rfl), memo)
      | _ => rec hcut)

mutual

/-- Entry of `abstract1XPU`: checks `withExcl` + `FastMemo.sharedU` ONCE. -/
@[noinline, specialize md] def abstract1XPU (d : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : dU.toNat < 32767)
    (memo : (FastMemo (md := md)) (abstract1P d)) (e : @& (Expr md)) (kU : UInt64)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstract1P d) e kU.toNat) :=
  withExcl e fun excl =>
    if excl then abstract1XPUCore d dU hdu hd memo e kU hcut
    else memo.sharedU e kU fun _ => abstract1XPUCore d dU hdu hd memo e kU hcut
termination_by (sizeOf e, (1 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (by omega)

/-- Structural body of `abstract1XPU`: fits compactly in L1i cache. -/
@[noinline, specialize md] def abstract1XPUCore (d : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : dU.toNat < 32767)
    (memo : (FastMemo (md := md)) (abstract1P d)) (e : @& (Expr md)) (kU : UInt64)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstract1P d) e kU.toNat) :=
  match h : e with
  | .app f a =>
    enterAbs1PU d dU hdu hd f kU memo (abstract1XPU d dU hdu hd memo f kU) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbs1PU d dU hdu hd a kU memo (abstract1XPU d dU hdu hd memo a kU) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstract1P_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    if hkb : kU < 4294967295 then
      have hk1 : (kU + 1).toNat = kU.toNat + 1 := uint64_add_one_toNat_lt32 hkb
      enterAbs1PU d dU hdu hd ty kU memo (abstract1XPU d dU hdu hd memo ty kU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterAbs1PU d dU hdu hd body (kU + 1) memo (abstract1XPU d dU hdu hd memo body (kU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLam ty' b' m, by rw [abstract1P_lam, ht, hb, hk1]⟩, memo)
    else h ▸ abstract1XPSlow d memo e kU.toNat (h ▸ hcut)
  | .forallE ty body m =>
    if hkb : kU < 4294967295 then
      have hk1 : (kU + 1).toNat = kU.toNat + 1 := uint64_add_one_toNat_lt32 hkb
      enterAbs1PU d dU hdu hd ty kU memo (abstract1XPU d dU hdu hd memo ty kU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterAbs1PU d dU hdu hd body (kU + 1) memo (abstract1XPU d dU hdu hd memo body (kU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkForallE ty' b' m, by rw [abstract1P_forallE, ht, hb, hk1]⟩, memo)
    else h ▸ abstract1XPSlow d memo e kU.toNat (h ▸ hcut)
  | .letE ty val body lmeta =>
    if hkb : kU < 4294967295 then
      have hk1 : (kU + 1).toNat = kU.toNat + 1 := uint64_add_one_toNat_lt32 hkb
      enterAbs1PU d dU hdu hd ty kU memo (abstract1XPU d dU hdu hd memo ty kU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterAbs1PU d dU hdu hd val kU memo (abstract1XPU d dU hdu hd memo val kU) |>.lift fun (⟨v', hv⟩, memo) =>
      enterAbs1PU d dU hdu hd body (kU + 1) memo (abstract1XPU d dU hdu hd memo body (kU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstract1P_letE, ht, hv, hb, hk1]⟩, memo)
    else h ▸ abstract1XPSlow d memo e kU.toNat (h ▸ hcut)
  | .proj sn i sub =>
    enterAbs1PU d dU hdu hd sub kU memo (abstract1XPU d dU hdu hd memo sub kU) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstract1P_proj, hs]⟩, memo)
  | .fvar _ _ => Squash.mk (h ▸ leafAbs1FVar d e kU (by rw [h]; rfl), memo)
  | .bvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (abstract1P_cut (by rw [h]; simp [fvarB_eq, fvarRange])).symm⟩, memo)
termination_by (sizeOf e, (0 : Nat))
decreasing_by
  all_goals apply Prod.Lex.left; simp +arith +decide

end

/-- The walk of `abstract1C` (delegates to unboxed `abstract1XPU`). -/
@[inline] def abstract1XP (d : Nat) (memo : (FastMemo (md := md)) (abstract1P d)) (e : @& (Expr md)) (k : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstract1P d) e k) :=
  if hdk : d < 32767 ∧ k < 4294967295 then
    let dU := UInt64.ofNat d
    let kU := UInt64.ofNat k
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    have hku : kU.toNat = k := by
      simp only [kU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    hku ▸ abstract1XPU d dU hdu (by omega) memo e kU hcut
  else abstract1XPSlow d memo e k hcut

/-- Single-pass `branchFuel`-to-`abstract1XP` direct descent: zero pre-scan, skips
closed siblings without recursion, linear spines never decrement `fuel`, and `fuel == 0`
on 2-live nodes hands the current subtree straight to `abstract1XP` (zero extra cutoff check). -/
@[specialize md] def abstract1FastU (d : Nat) (dU : UInt64) (hdu : dU.toNat = d)
    (hd : d < 32767) (e : @& Expr md) (k : Nat) (fuel : UInt32) : Expr md :=
  match h : e with
  | .fvar idx .. => if idx = d then Expr.mkBvar k else e
  | .app f a =>
    let ff := fvarOfData f.data
    let fa := fvarOfData a.data
    if hlf : ff ≤ dU then
      if fa ≤ dU then e
      else mkApp f (abstract1FastU d dU hdu hd a k fuel)
    else if fa ≤ dU then
      mkApp (abstract1FastU d dU hdu hd f k fuel) a
    else
      let bothC := isNotFVar a && isNotFVar f
      if bothC && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          have hf : ¬ f.fvarB ≤ d := by
            intro hf'; exact hlf ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ hf'))
          rw [h, fvarB_eq, fvarRange]; rw [fvarB_eq] at hf; omega
        resTerm (abstract1XP d .empty e k hcut)
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkApp (abstract1FastU d dU hdu hd f k fuel') (abstract1FastU d dU hdu hd a k fuel')
  | .lam ty body m =>
    let fty := fvarOfData ty.data
    let fb := fvarOfData body.data
    if hlt : fty ≤ dU then
      if fb ≤ dU then e
      else mkLam ty (abstract1FastU d dU hdu hd body (k + 1) fuel) m
    else if fb ≤ dU then
      mkLam (abstract1FastU d dU hdu hd ty k fuel) body m
    else
      let bothC := isNotFVar ty && isNotFVar body
      if bothC && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          have ht : ¬ ty.fvarB ≤ d := by
            intro ht'; exact hlt ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ ht'))
          rw [h, fvarB_eq, fvarRange]; rw [fvarB_eq] at ht; omega
        resTerm (abstract1XP d .empty e k hcut)
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkLam (abstract1FastU d dU hdu hd ty k fuel') (abstract1FastU d dU hdu hd body (k + 1) fuel') m
  | .forallE ty body m =>
    let fty := fvarOfData ty.data
    let fb := fvarOfData body.data
    if hlt : fty ≤ dU then
      if fb ≤ dU then e
      else mkForallE ty (abstract1FastU d dU hdu hd body (k + 1) fuel) m
    else if fb ≤ dU then
      mkForallE (abstract1FastU d dU hdu hd ty k fuel) body m
    else
      let bothC := isNotFVar ty && isNotFVar body
      if bothC && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          have ht : ¬ ty.fvarB ≤ d := by
            intro ht'; exact hlt ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ ht'))
          rw [h, fvarB_eq, fvarRange]; rw [fvarB_eq] at ht; omega
        resTerm (abstract1XP d .empty e k hcut)
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkForallE (abstract1FastU d dU hdu hd ty k fuel') (abstract1FastU d dU hdu hd body (k + 1) fuel') m
  | .letE ty val body lmeta =>
    let tyC := fvarOfData ty.data ≤ dU
    let vC := fvarOfData val.data ≤ dU
    let bC := fvarOfData body.data ≤ dU
    if tyC && vC && bC then e
    else
      let tyLC := !tyC && isNotFVar ty
      let vLC := !vC && isNotFVar val
      let bLC := !bC && isNotFVar body
      let multi := (tyLC && vLC) || (tyLC && bLC) || (vLC && bLC)
      if hmf : multi && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          simp only [multi, tyLC, vLC, bLC, tyC, vC, bC, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hmf
          have h1 : ¬ ty.fvarB ≤ d ∨ ¬ val.fvarB ≤ d ∨ ¬ body.fvarB ≤ d := by
            rcases hmf.1 with (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩) | ⟨⟨h1, _⟩, _⟩
            · exact Or.inl (fun h' => h1 ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ h')))
            · exact Or.inl (fun h' => h1 ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ h')))
            · exact Or.inr (Or.inl (fun h' => h1 ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ h'))))
          rw [h, fvarB_eq, fvarRange]
          rcases h1 with ht | hv | hb
          · rw [fvarB_eq] at ht; omega
          · rw [fvarB_eq] at hv; omega
          · rw [fvarB_eq] at hb; omega
        resTerm (abstract1XP d .empty e k hcut)
      else
        let fuel' := if multi then fuel - 1 else fuel
        let ty' := if tyC then ty else abstract1FastU d dU hdu hd ty k fuel'
        let v' := if vC then val else abstract1FastU d dU hdu hd val k fuel'
        let b' := if bC then body else abstract1FastU d dU hdu hd body (k + 1) fuel'
        mkLetE ty' v' b' lmeta
  | .proj sn i sub =>
    if fvarOfData sub.data ≤ dU then e
    else mkProj sn i (abstract1FastU d dU hdu hd sub k fuel)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => e

private theorem abstract1FastU_eq (d : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : d < 32767) :
    ∀ (e : Expr md) (k : Nat) (fuel : UInt32), abstract1FastU d dU hdu hd e k fuel = abstract1P d e k := by
  subst hdu
  intro e
  induction e with
  | fvar idx ty =>
    intro k fuel
    rw [abstract1FastU, abstract1P.eq_def]
    by_cases hid : idx = dU.toNat
    · have hcut : ¬ (Expr.fvar (md := md) idx ty).fvarB ≤ dU.toNat := by simp [fvarB_eq, fvarRange]; omega
      rw [ite_eq_left hid, ite_eq_right hcut]; dsimp only; rw [ite_eq_left hid]
    · simp only [hid, ↓reduceIte]; split <;> rfl
  | app f a ihf iha =>
    intro k fuel
    rw [abstract1FastU]; dsimp only
    split
    · rename_i hlf
      have hcf := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hlf)
      split
      · rename_i hla
        have hca := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hla)
        rw [abstract1P_app, hcf, hca]; rfl
      · rw [abstract1P_app, hcf, iha k fuel]
    · split
      · rename_i hla
        have hca := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hla)
        rw [abstract1P_app, hca, ihf k fuel]
      · split
        · exact resTerm_eq _
        · rw [abstract1P_app, ihf k _, iha k _]
  | lam ty body m iht ihb =>
    intro k fuel
    rw [abstract1FastU]; dsimp only
    split
    · rename_i hlt
      have hct := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hlt)
      split
      · rename_i hlb
        have hcb := abstract1P_cut (d := dU.toNat) (k := k + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstract1P_lam, hct, hcb]; rfl
      · rw [abstract1P_lam, hct, ihb (k + 1) fuel]
    · split
      · rename_i hlb
        have hcb := abstract1P_cut (d := dU.toNat) (k := k + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstract1P_lam, hcb, iht k fuel]
      · split
        · exact resTerm_eq _
        · rw [abstract1P_lam, iht k _, ihb (k + 1) _]
  | forallE ty body m iht ihb =>
    intro k fuel
    rw [abstract1FastU]; dsimp only
    split
    · rename_i hlt
      have hct := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hlt)
      split
      · rename_i hlb
        have hcb := abstract1P_cut (d := dU.toNat) (k := k + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstract1P_forallE, hct, hcb]; rfl
      · rw [abstract1P_forallE, hct, ihb (k + 1) fuel]
    · split
      · rename_i hlb
        have hcb := abstract1P_cut (d := dU.toNat) (k := k + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstract1P_forallE, hcb, iht k fuel]
      · split
        · exact resTerm_eq _
        · rw [abstract1P_forallE, iht k _, ihb (k + 1) _]
  | letE ty val body lmeta iht ihv ihb =>
    intro k fuel
    rw [abstract1FastU]; dsimp only
    split
    · rename_i hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      have hct := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hall.1.1)
      have hcv := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hall.1.2)
      have hcb := abstract1P_cut (d := dU.toNat) (k := k + 1) ((fvarB_le_iff_of_lt hd).mp hall.2)
      rw [abstract1P_letE, hct, hcv, hcb]; rfl
    · split
      · exact resTerm_eq _
      · rw [abstract1P_letE]
        have ht : ∀ f', (if fvarOfData ty.data ≤ dU then ty
            else abstract1FastU dU.toNat dU rfl hd ty k f') = abstract1P dU.toNat ty k := by
          intro f'; split
          · rename_i h; exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp h)).symm
          · exact iht k f'
        have hv : ∀ f', (if fvarOfData val.data ≤ dU then val
            else abstract1FastU dU.toNat dU rfl hd val k f') = abstract1P dU.toNat val k := by
          intro f'; split
          · rename_i h; exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp h)).symm
          · exact ihv k f'
        have hb : ∀ f', (if fvarOfData body.data ≤ dU then body
            else abstract1FastU dU.toNat dU rfl hd body (k + 1) f') = abstract1P dU.toNat body (k + 1) := by
          intro f'; split
          · rename_i h; exact (abstract1P_cut ((fvarB_le_iff_of_lt hd).mp h)).symm
          · exact ihb (k + 1) f'
        rw [ht, hv, hb]
  | proj sn i sub ih =>
    intro k fuel
    rw [abstract1FastU]
    split
    · rename_i hls
      have hcs := abstract1P_cut (d := dU.toNat) (k := k) ((fvarB_le_iff_of_lt hd).mp hls)
      rw [abstract1P_proj, hcs]; rfl
    · rw [abstract1P_proj, ih k fuel]
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro k fuel
    rw [abstract1FastU]
    exact (abstract1P_cut (by simp [fvarB_eq, fvarRange])).symm

@[noinline] def abstract1Dispatch (d : Nat) (e : @& Expr md) (k : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Expr md :=
  match e, hcut with
  | e@(.fvar idx ..), _ => if idx = d then Expr.mkBvar k else e
  | e, hcut =>
    if hd : d < 32767 then
      let dU := UInt64.ofNat d
      have hdu : dU.toNat = d := by
        simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      abstract1FastU d dU hdu hd e k branchFuelInit
    else
      resTerm (abstract1XP d .empty e k hcut)

theorem abstract1Dispatch_eq (d : Nat) (e : Expr md) (k : Nat) (hcut : ¬ e.fvarB ≤ d) :
    abstract1Dispatch d e k hcut = abstract1P d e k := by
  cases e with
  | fvar idx ty =>
    simp only [abstract1Dispatch, abstract1P, hcut, ↓reduceIte]
  | _ =>
    dsimp only [abstract1Dispatch]
    split
    · rename_i hd
      exact abstract1FastU_eq d (UInt64.ofNat d) _ hd _ k branchFuelInit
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

/-- Child step of `abstractRangeXPSlow`: leaves skip `e.data`, compound nodes use `fvarLeDec`. -/
@[inline] def enterAbsRP (d k : Nat) (e : @& (Expr md)) (c : Nat) (memo : (FastMemo (md := md)) (abstractRangeP d k))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXPI (abstractRangeP d k) e c)) :
    Squash (ResXPI (abstractRangeP d k) e c) :=
  if hc : isCompound e then
    @dite _ (e.fvarB ≤ d) (fvarLeDec e d)
      (fun hcut => Squash.mk (⟨e, (abstractRangeP_cut hcut).symm⟩, memo))
      (fun hcut => withExcl e fun excl =>
        if excl then rec hcut else memo.shared e c fun _ => rec hcut)
  else
    Squash.mk (leafAbsRP d k e c (Bool.eq_false_iff.mpr hc), memo)

/-- DAG-memoized fallback of `abstractRangeXP` when `d ≥ 32767` or `c ≥ 2^32 - 1`:
zero leaf reconstructions. -/
@[noinline, specialize md] def abstractRangeXPSlow (d k : Nat)
    (memo : (FastMemo (md := md)) (abstractRangeP d k)) (e : @& (Expr md)) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstractRangeP d k) e c) :=
  match h : e with
  | .app f a =>
    enterAbsRP d k f c memo (abstractRangeXPSlow d k memo f c) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbsRP d k a c memo (abstractRangeXPSlow d k memo a c) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstractRangeP_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    enterAbsRP d k ty c memo (abstractRangeXPSlow d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXPSlow d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [abstractRangeP_lam, ht, hb]⟩, memo)
  | .forallE ty body m =>
    enterAbsRP d k ty c memo (abstractRangeXPSlow d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXPSlow d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [abstractRangeP_forallE, ht, hb]⟩, memo)
  | .letE ty val body lmeta =>
    enterAbsRP d k ty c memo (abstractRangeXPSlow d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k val c memo (abstractRangeXPSlow d k memo val c) |>.lift fun (⟨v', hv⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXPSlow d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstractRangeP_letE, ht, hv, hb]⟩, memo)
  | .proj sn i sub =>
    enterAbsRP d k sub c memo (abstractRangeXPSlow d k memo sub c) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstractRangeP_proj, hs]⟩, memo)
  | .fvar _ _ => Squash.mk (h ▸ leafAbsRP d k e c (by rw [h]; rfl), memo)
  | .bvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (abstractRangeP_cut (by rw [h]; simp [fvarB_eq, fvarRange])).symm⟩, memo)

/-- Outlined `.fvar` leaf worker for `abstractRangeXPUCore` (1 hot copy in L1i cache). -/
@[noinline, specialize md] def leafAbsRFVar (d k : Nat) (e : @& Expr md) (cU : UInt64)
    (hc : isCompound e = false) : { r : Expr md // r = abstractRangeP d k e cU.toNat } :=
  leafAbsRP d k e cU.toNat hc

/-- Unboxed child step of `abstractRangeXPUCore`: single `fvarLeDecU` cutoff catches all
non-fvar atoms, untouched fvars, and closed compounds; live `.fvar`s call `@[noinline] leafAbsRFVar`. -/
@[inline] def enterAbsRPU (d k : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : dU.toNat < 32767)
    (e : @& (Expr md)) (cU : UInt64) (memo : (FastMemo (md := md)) (abstractRangeP d k))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXPI (abstractRangeP d k) e cU.toNat)) :
    Squash (ResXPI (abstractRangeP d k) e cU.toNat) :=
  @dite _ (e.fvarB ≤ d) (hdu ▸ fvarLeDecU e dU hd)
    (fun hcut => Squash.mk (⟨e, (abstractRangeP_cut hcut).symm⟩, memo))
    (fun hcut =>
      match h : e with
      | .fvar .. => Squash.mk (h ▸ leafAbsRFVar d k e cU (by rw [h]; rfl), memo)
      | _ => rec hcut)

mutual

/-- Entry of `abstractRangeXPU`: checks `withExcl` + `FastMemo.sharedU` ONCE. -/
@[noinline, specialize md] def abstractRangeXPU (d k : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : dU.toNat < 32767)
    (memo : (FastMemo (md := md)) (abstractRangeP d k)) (e : @& (Expr md)) (cU : UInt64)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstractRangeP d k) e cU.toNat) :=
  withExcl e fun excl =>
    if excl then abstractRangeXPUCore d k dU hdu hd memo e cU hcut
    else memo.sharedU e cU fun _ => abstractRangeXPUCore d k dU hdu hd memo e cU hcut
termination_by (sizeOf e, (1 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (by omega)

/-- Structural body of `abstractRangeXPU`: fits compactly in L1i cache. -/
@[noinline, specialize md] def abstractRangeXPUCore (d k : Nat) (dU : UInt64) (hdu : dU.toNat = d) (hd : dU.toNat < 32767)
    (memo : (FastMemo (md := md)) (abstractRangeP d k)) (e : @& (Expr md)) (cU : UInt64)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstractRangeP d k) e cU.toNat) :=
  match h : e with
  | .app f a =>
    enterAbsRPU d k dU hdu hd f cU memo (abstractRangeXPU d k dU hdu hd memo f cU) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbsRPU d k dU hdu hd a cU memo (abstractRangeXPU d k dU hdu hd memo a cU) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstractRangeP_app, hf, ha]⟩, memo)
  | .lam ty body m =>
    if hcb : cU < 4294967295 then
      have hc1 : (cU + 1).toNat = cU.toNat + 1 := uint64_add_one_toNat_lt32 hcb
      enterAbsRPU d k dU hdu hd ty cU memo (abstractRangeXPU d k dU hdu hd memo ty cU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterAbsRPU d k dU hdu hd body (cU + 1) memo (abstractRangeXPU d k dU hdu hd memo body (cU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLam ty' b' m, by rw [abstractRangeP_lam, ht, hb, hc1]⟩, memo)
    else h ▸ abstractRangeXPSlow d k memo e cU.toNat (h ▸ hcut)
  | .forallE ty body m =>
    if hcb : cU < 4294967295 then
      have hc1 : (cU + 1).toNat = cU.toNat + 1 := uint64_add_one_toNat_lt32 hcb
      enterAbsRPU d k dU hdu hd ty cU memo (abstractRangeXPU d k dU hdu hd memo ty cU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterAbsRPU d k dU hdu hd body (cU + 1) memo (abstractRangeXPU d k dU hdu hd memo body (cU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkForallE ty' b' m, by rw [abstractRangeP_forallE, ht, hb, hc1]⟩, memo)
    else h ▸ abstractRangeXPSlow d k memo e cU.toNat (h ▸ hcut)
  | .letE ty val body lmeta =>
    if hcb : cU < 4294967295 then
      have hc1 : (cU + 1).toNat = cU.toNat + 1 := uint64_add_one_toNat_lt32 hcb
      enterAbsRPU d k dU hdu hd ty cU memo (abstractRangeXPU d k dU hdu hd memo ty cU) |>.lift fun (⟨ty', ht⟩, memo) =>
      enterAbsRPU d k dU hdu hd val cU memo (abstractRangeXPU d k dU hdu hd memo val cU) |>.lift fun (⟨v', hv⟩, memo) =>
      enterAbsRPU d k dU hdu hd body (cU + 1) memo (abstractRangeXPU d k dU hdu hd memo body (cU + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
      Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstractRangeP_letE, ht, hv, hb, hc1]⟩, memo)
    else h ▸ abstractRangeXPSlow d k memo e cU.toNat (h ▸ hcut)
  | .proj sn i sub =>
    enterAbsRPU d k dU hdu hd sub cU memo (abstractRangeXPU d k dU hdu hd memo sub cU) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstractRangeP_proj, hs]⟩, memo)
  | .fvar _ _ => Squash.mk (h ▸ leafAbsRFVar d k e cU (by rw [h]; rfl), memo)
  | .bvar .. | .sort .. | .const .. | .lit .. =>
    Squash.mk (⟨e, by rw [← h]; exact (abstractRangeP_cut (by rw [h]; simp [fvarB_eq, fvarRange])).symm⟩, memo)
termination_by (sizeOf e, (0 : Nat))
decreasing_by
  all_goals apply Prod.Lex.left; simp +arith +decide

end

/-- The walk of `abstractRangeC` (delegates to unboxed `abstractRangeXPU`). -/
@[inline] def abstractRangeXP (d k : Nat) (memo : (FastMemo (md := md)) (abstractRangeP d k)) (e : @& (Expr md)) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXPI (abstractRangeP d k) e c) :=
  if hdc : d < 32767 ∧ c < 4294967295 then
    let dU := UInt64.ofNat d
    let cU := UInt64.ofNat c
    have hdu : dU.toNat = d := by
      simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    have hcu : cU.toNat = c := by
      simp only [cU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    hcu ▸ abstractRangeXPU d k dU hdu (by omega) memo e cU hcut
  else abstractRangeXPSlow d k memo e c hcut

/-- Single-pass `branchFuel`-to-`abstractRangeXP` direct descent: zero pre-scan, skips
closed siblings without recursion, linear spines never decrement `fuel`, and `fuel == 0`
on 2-live nodes hands the current subtree straight to `abstractRangeXP`. -/
@[specialize md] def abstractRangeFastU (d k : Nat) (dU : UInt64) (hdu : dU.toNat = d)
    (hd : d < 32767) (e : @& Expr md) (c : Nat) (fuel : UInt32) : Expr md :=
  match h : e with
  | .fvar idx .. =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | .app f a =>
    let ff := fvarOfData f.data
    let fa := fvarOfData a.data
    if hlf : ff ≤ dU then
      if fa ≤ dU then e
      else mkApp f (abstractRangeFastU d k dU hdu hd a c fuel)
    else if fa ≤ dU then
      mkApp (abstractRangeFastU d k dU hdu hd f c fuel) a
    else
      let bothC := isNotFVar a && isNotFVar f
      if bothC && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          have hf : ¬ f.fvarB ≤ d := by
            intro hf'; exact hlf ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ hf'))
          rw [h, fvarB_eq, fvarRange]; rw [fvarB_eq] at hf; omega
        resTerm (abstractRangeXP d k .empty e c hcut)
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkApp (abstractRangeFastU d k dU hdu hd f c fuel') (abstractRangeFastU d k dU hdu hd a c fuel')
  | .lam ty body m =>
    let fty := fvarOfData ty.data
    let fb := fvarOfData body.data
    if hlt : fty ≤ dU then
      if fb ≤ dU then e
      else mkLam ty (abstractRangeFastU d k dU hdu hd body (c + 1) fuel) m
    else if fb ≤ dU then
      mkLam (abstractRangeFastU d k dU hdu hd ty c fuel) body m
    else
      let bothC := isNotFVar ty && isNotFVar body
      if bothC && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          have ht : ¬ ty.fvarB ≤ d := by
            intro ht'; exact hlt ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ ht'))
          rw [h, fvarB_eq, fvarRange]; rw [fvarB_eq] at ht; omega
        resTerm (abstractRangeXP d k .empty e c hcut)
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkLam (abstractRangeFastU d k dU hdu hd ty c fuel') (abstractRangeFastU d k dU hdu hd body (c + 1) fuel') m
  | .forallE ty body m =>
    let fty := fvarOfData ty.data
    let fb := fvarOfData body.data
    if hlt : fty ≤ dU then
      if fb ≤ dU then e
      else mkForallE ty (abstractRangeFastU d k dU hdu hd body (c + 1) fuel) m
    else if fb ≤ dU then
      mkForallE (abstractRangeFastU d k dU hdu hd ty c fuel) body m
    else
      let bothC := isNotFVar ty && isNotFVar body
      if bothC && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          have ht : ¬ ty.fvarB ≤ d := by
            intro ht'; exact hlt ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ ht'))
          rw [h, fvarB_eq, fvarRange]; rw [fvarB_eq] at ht; omega
        resTerm (abstractRangeXP d k .empty e c hcut)
      else
        let fuel' := if bothC then fuel - 1 else fuel
        mkForallE (abstractRangeFastU d k dU hdu hd ty c fuel') (abstractRangeFastU d k dU hdu hd body (c + 1) fuel') m
  | .letE ty val body lmeta =>
    let tyC := fvarOfData ty.data ≤ dU
    let vC := fvarOfData val.data ≤ dU
    let bC := fvarOfData body.data ≤ dU
    if tyC && vC && bC then e
    else
      let tyLC := !tyC && isNotFVar ty
      let vLC := !vC && isNotFVar val
      let bLC := !bC && isNotFVar body
      let multi := (tyLC && vLC) || (tyLC && bLC) || (vLC && bLC)
      if hmf : multi && fuel == 0 then
        have hcut : ¬ e.fvarB ≤ d := by
          simp only [multi, tyLC, vLC, bLC, tyC, vC, bC, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_true', decide_eq_false_iff_not] at hmf
          have h1 : ¬ ty.fvarB ≤ d ∨ ¬ val.fvarB ≤ d ∨ ¬ body.fvarB ≤ d := by
            rcases hmf.1 with (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩) | ⟨⟨h1, _⟩, _⟩
            · exact Or.inl (fun h' => h1 ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ h')))
            · exact Or.inl (fun h' => h1 ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ h')))
            · exact Or.inr (Or.inl (fun h' => h1 ((fvarB_le_iff_of_lt (hdu ▸ hd)).mpr (hdu ▸ h'))))
          rw [h, fvarB_eq, fvarRange]
          rcases h1 with ht | hv | hb
          · rw [fvarB_eq] at ht; omega
          · rw [fvarB_eq] at hv; omega
          · rw [fvarB_eq] at hb; omega
        resTerm (abstractRangeXP d k .empty e c hcut)
      else
        let fuel' := if multi then fuel - 1 else fuel
        let ty' := if tyC then ty else abstractRangeFastU d k dU hdu hd ty c fuel'
        let v' := if vC then val else abstractRangeFastU d k dU hdu hd val c fuel'
        let b' := if bC then body else abstractRangeFastU d k dU hdu hd body (c + 1) fuel'
        mkLetE ty' v' b' lmeta
  | .proj sn i sub =>
    if fvarOfData sub.data ≤ dU then e
    else mkProj sn i (abstractRangeFastU d k dU hdu hd sub c fuel)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => e

private theorem abstractRangeFastU_eq (d k : Nat) (dU : UInt64) (hdu : dU.toNat = d)
    (hd : d < 32767) :
    ∀ (e : Expr md) (c : Nat) (fuel : UInt32),
      abstractRangeFastU d k dU hdu hd e c fuel = abstractRangeP d k e c := by
  subst hdu
  intro e
  induction e with
  | fvar idx ty =>
    intro c fuel
    rw [abstractRangeFastU, abstractRangeP.eq_def]
    by_cases hr : dU.toNat ≤ idx ∧ idx < dU.toNat + k
    · have hcut : ¬ (Expr.fvar (md := md) idx ty).fvarB ≤ dU.toNat := by simp [fvarB_eq, fvarRange]; omega
      rw [ite_eq_left hr, ite_eq_right hcut]; dsimp only; rw [ite_eq_left hr]
    · simp only [hr, ↓reduceIte]; split <;> rfl
  | app f a ihf iha =>
    intro c fuel
    rw [abstractRangeFastU]; dsimp only
    split
    · rename_i hlf
      have hcf := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hlf)
      split
      · rename_i hla
        have hca := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hla)
        rw [abstractRangeP_app, hcf, hca]; rfl
      · rw [abstractRangeP_app, hcf, iha c fuel]
    · split
      · rename_i hla
        have hca := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hla)
        rw [abstractRangeP_app, hca, ihf c fuel]
      · split
        · exact resTerm_eq _
        · rw [abstractRangeP_app, ihf c _, iha c _]
  | lam ty body m iht ihb =>
    intro c fuel
    rw [abstractRangeFastU]; dsimp only
    split
    · rename_i hlt
      have hct := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hlt)
      split
      · rename_i hlb
        have hcb := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstractRangeP_lam, hct, hcb]; rfl
      · rw [abstractRangeP_lam, hct, ihb (c + 1) fuel]
    · split
      · rename_i hlb
        have hcb := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstractRangeP_lam, hcb, iht c fuel]
      · split
        · exact resTerm_eq _
        · rw [abstractRangeP_lam, iht c _, ihb (c + 1) _]
  | forallE ty body m iht ihb =>
    intro c fuel
    rw [abstractRangeFastU]; dsimp only
    split
    · rename_i hlt
      have hct := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hlt)
      split
      · rename_i hlb
        have hcb := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstractRangeP_forallE, hct, hcb]; rfl
      · rw [abstractRangeP_forallE, hct, ihb (c + 1) fuel]
    · split
      · rename_i hlb
        have hcb := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c + 1) ((fvarB_le_iff_of_lt hd).mp hlb)
        rw [abstractRangeP_forallE, hcb, iht c fuel]
      · split
        · exact resTerm_eq _
        · rw [abstractRangeP_forallE, iht c _, ihb (c + 1) _]
  | letE ty val body lmeta iht ihv ihb =>
    intro c fuel
    rw [abstractRangeFastU]; dsimp only
    split
    · rename_i hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      have hct := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hall.1.1)
      have hcv := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hall.1.2)
      have hcb := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c + 1) ((fvarB_le_iff_of_lt hd).mp hall.2)
      rw [abstractRangeP_letE, hct, hcv, hcb]; rfl
    · split
      · exact resTerm_eq _
      · rw [abstractRangeP_letE]
        have ht : ∀ f', (if fvarOfData ty.data ≤ dU then ty
            else abstractRangeFastU dU.toNat k dU rfl hd ty c f') = abstractRangeP dU.toNat k ty c := by
          intro f'; split
          · rename_i h; exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp h)).symm
          · exact iht c f'
        have hv : ∀ f', (if fvarOfData val.data ≤ dU then val
            else abstractRangeFastU dU.toNat k dU rfl hd val c f') = abstractRangeP dU.toNat k val c := by
          intro f'; split
          · rename_i h; exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp h)).symm
          · exact ihv c f'
        have hb : ∀ f', (if fvarOfData body.data ≤ dU then body
            else abstractRangeFastU dU.toNat k dU rfl hd body (c + 1) f') = abstractRangeP dU.toNat k body (c + 1) := by
          intro f'; split
          · rename_i h; exact (abstractRangeP_cut ((fvarB_le_iff_of_lt hd).mp h)).symm
          · exact ihb (c + 1) f'
        rw [ht, hv, hb]
  | proj sn i sub ih =>
    intro c fuel
    rw [abstractRangeFastU]
    split
    · rename_i hls
      have hcs := abstractRangeP_cut (d := dU.toNat) (k := k) (c := c) ((fvarB_le_iff_of_lt hd).mp hls)
      rw [abstractRangeP_proj, hcs]; rfl
    · rw [abstractRangeP_proj, ih c fuel]
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro c fuel
    rw [abstractRangeFastU]
    exact (abstractRangeP_cut (by simp [fvarB_eq, fvarRange])).symm

@[noinline] def abstractRangeDispatch (d k : Nat) (e : @& Expr md) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Expr md :=
  match e, hcut with
  | e@(.fvar idx ..), _ =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | e, hcut =>
    if hd : d < 32767 then
      let dU := UInt64.ofNat d
      have hdu : dU.toNat = d := by
        simp only [dU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      abstractRangeFastU d k dU hdu hd e c branchFuelInit
    else
      resTerm (abstractRangeXP d k .empty e c hcut)

theorem abstractRangeDispatch_eq (d k : Nat) (e : Expr md) (c : Nat) (hcut : ¬ e.fvarB ≤ d) :
    abstractRangeDispatch d k e c hcut = abstractRangeP d k e c := by
  cases e with
  | fvar idx ty =>
    simp only [abstractRangeDispatch, abstractRangeP, hcut, ↓reduceIte]
  | _ =>
    dsimp only [abstractRangeDispatch]
    split
    · rename_i hd
      exact abstractRangeFastU_eq d k (UInt64.ofNat d) _ hd _ c branchFuelInit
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

/-- Outlined slow path of `BinderMeta.substPWC` (called only when `m.pw.hasParams` is true,
keeping `Level.substPW` + `BinderMeta.shareAlwaysImpl` out of hot `instLevelParams` walks). -/
@[noinline] def _root_.Ix.Kernel.BinderMeta.substPWCSlow (ks : @& List LevelParam)
    (us : @& List Level) (m : @& BinderMeta) : BinderMeta :=
  m.withPw (Level.substPW ks us m.pw)

/-- A binder's metadata under a level substitution,
`{ m with pw := Level.substPW ks us m.pw }` (`BinderMeta.substPWC_eq`),
without allocating a new object where none is needed: `m` itself when its
datum has no parameter (`Level.substPW_eq_self`), `BinderMeta.substPWCSlow`
otherwise. -/
@[inline] def _root_.Ix.Kernel.BinderMeta.substPWC (ks : @& List LevelParam) (us : @& List Level)
    (m : @& BinderMeta) : BinderMeta :=
  if m.pw.hasParams then m.substPWCSlow ks us else m

theorem _root_.Ix.Kernel.BinderMeta.substPWC_eq (ks : List LevelParam) (us : List Level)
    (m : BinderMeta) : m.substPWC ks us = { m with pw := Level.substPW ks us m.pw } := by
  unfold BinderMeta.substPWC BinderMeta.substPWCSlow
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
    (memo : (FastMemo0 (md := md)) (instLevelParamsP ks us))
    (rec : (hcut : ¬ (!e.hasLP) = true) → Squash (ResXPI0 (instLevelParamsP ks us) e)) :
    Squash (ResXPI0 (instLevelParamsP ks us) e) :=
  if hcut : (!e.hasLP) = true then Squash.mk (⟨e, (instLevelParamsP_cut hcut).symm⟩, memo)
  else rec hcut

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

mutual

/-- Entry of `instLevelParamsXP`: checks `withExcl` + `FastMemo0.shared` ONCE. -/
@[noinline, specialize md] def instLevelParamsXP (ks : @& List LevelParam) (us : @& List Level)
    (memo : (FastMemo0 (md := md)) (instLevelParamsP ks us)) (e : @& (Expr md)) (hcut : ¬ (!e.hasLP) = true) :
    Squash (ResXPI0 (instLevelParamsP ks us) e) :=
  withExcl e fun excl =>
    if excl then instLevelParamsXPCore ks us memo e hcut
    else memo.shared e fun _ => instLevelParamsXPCore ks us memo e hcut
termination_by (sizeOf e, (1 : Nat))
decreasing_by
  all_goals exact Prod.Lex.right _ (by omega)

/-- Structural body of `instLevelParamsXP`, with O(1) ground-level cutoffs and zero-alloc
pointer-equality node reuse (`reusePtr1`/`2`/`3`, `levelSubstReuse`/`levelsSubstReuse`). -/
@[noinline, specialize md] def instLevelParamsXPCore (ks : @& List LevelParam) (us : @& List Level)
    (memo : (FastMemo0 (md := md)) (instLevelParamsP ks us)) (e : @& (Expr md)) (hcut : ¬ (!e.hasLP) = true) :
    Squash (ResXPI0 (instLevelParamsP ks us) e) :=
  match h : e with
  | .bvar _ | .lit _ => Squash.mk (⟨e, by subst h; rw [instLevelParamsP.eq_def, ite_eq_right hcut]⟩, memo)
  | .sort u =>
    let ⟨u', hu'⟩ := levelSubstReuse ks us u
    let r : { r : Expr md // r = instLevelParamsP ks us e } :=
      reusePtr1 u u' ptrDecLevelFast
        (fun hue => ⟨e, by subst h; rw [instLevelParamsP, ite_eq_right hcut, ← hu', hue]; rfl⟩)
        (fun _ => ⟨mkSort u', by subst h; rw [instLevelParamsP, ite_eq_right hcut, hu']⟩)
    Squash.mk (h ▸ r, memo)
  | .const n vs =>
    let ⟨vs', hvs'⟩ := levelsSubstReuse ks us vs
    let r : { r : Expr md // r = instLevelParamsP ks us e } :=
      reusePtr1 vs vs' ptrDecLevelsFast
        (fun hvse => ⟨e, by subst h; rw [instLevelParamsP, ite_eq_right hcut, ← hvs', hvse]; rfl⟩)
        (fun _ => ⟨mkConst n vs', by subst h; rw [instLevelParamsP, ite_eq_right hcut, hvs']⟩)
    Squash.mk (h ▸ r, memo)
  | .fvar idx ty =>
    have htc : ¬ (!ty.hasLP) = true := by
      subst h; simpa [hasLP_fvar] using hcut
    instLevelParamsXP ks us memo ty htc |>.lift fun (⟨t, ht⟩, memo) =>
    let r : { r : Expr md // r = instLevelParamsP ks us e } :=
      reusePtr1 ty t ptrDecFast
        (fun hte => ⟨e, by subst h; rw [instLevelParamsP_fvar, ← ht, hte]; rfl⟩)
        (fun _ => ⟨mkFVar idx t, by subst h; rw [instLevelParamsP_fvar, ht]⟩)
    Squash.mk (h ▸ r, memo)
  | .app f a =>
    if hfc : (!f.hasLP) = true then
      have hac : ¬ (!a.hasLP) = true := by
        subst h; simp only [hasLP_app, Bool.not_eq_true'] at hcut hfc ⊢; simp [hfc] at hcut; simp [hcut]
      instLevelParamsXP ks us memo a hac |>.lift fun (⟨a', ha⟩, memo) =>
      let r : { r : Expr md // r = instLevelParamsP ks us e } :=
        reusePtr1 a a' ptrDecFast
          (fun hae => ⟨e, by subst h; rw [instLevelParamsP_app, instLevelParamsP_cut hfc, ← ha, hae]; rfl⟩)
          (fun _ => ⟨mkApp f a', by subst h; rw [instLevelParamsP_app, instLevelParamsP_cut hfc, ha]⟩)
      Squash.mk (h ▸ r, memo)
    else
      instLevelParamsXP ks us memo f hfc |>.lift fun (⟨f', hf⟩, memo) =>
      enterLPP ks us a memo (instLevelParamsXP ks us memo a) |>.lift fun (⟨a', ha⟩, memo) =>
      let r : { r : Expr md // r = instLevelParamsP ks us e } :=
        reusePtr2 f f' a a' ptrDecFast ptrDecFast
          (fun hfe hae => ⟨e, by subst h; rw [instLevelParamsP_app, ← hf, ← ha, hfe, hae]; rfl⟩)
          (fun _ => ⟨mkApp f' a', by subst h; rw [instLevelParamsP_app, hf, ha]⟩)
      Squash.mk (h ▸ r, memo)
  | .lam ty body m =>
    enterLPP ks us ty memo (instLevelParamsXP ks us memo ty) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us body memo (instLevelParamsXP ks us memo body) |>.lift fun (⟨b', hb⟩, memo) =>
    let m' := m.substPWC ks us
    let r : { r : Expr md // r = instLevelParamsP ks us e } :=
      reusePtr3 ty ty' body b' m m' ptrDecFast ptrDecFast ptrDecBinderMetaFast
        (fun hte hbe hme => ⟨e, by
          subst h; rw [instLevelParamsP_lam, ← ht, ← hb, hte, hbe]
          dsimp only [m'] at hme; rw [hme]; rfl⟩)
        (fun _ => ⟨mkLam ty' b' m', by subst h; rw [instLevelParamsP_lam, ht, hb]⟩)
    Squash.mk (h ▸ r, memo)
  | .forallE ty body m =>
    enterLPP ks us ty memo (instLevelParamsXP ks us memo ty) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us body memo (instLevelParamsXP ks us memo body) |>.lift fun (⟨b', hb⟩, memo) =>
    let m' := m.substPWC ks us
    let r : { r : Expr md // r = instLevelParamsP ks us e } :=
      reusePtr3 ty ty' body b' m m' ptrDecFast ptrDecFast ptrDecBinderMetaFast
        (fun hte hbe hme => ⟨e, by
          subst h; rw [instLevelParamsP_forallE, ← ht, ← hb, hte, hbe]
          dsimp only [m'] at hme; rw [hme]; rfl⟩)
        (fun _ => ⟨mkForallE ty' b' m', by subst h; rw [instLevelParamsP_forallE, ht, hb]⟩)
    Squash.mk (h ▸ r, memo)
  | .letE ty val body lmeta =>
    enterLPP ks us ty memo (instLevelParamsXP ks us memo ty) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us val memo (instLevelParamsXP ks us memo val) |>.lift fun (⟨v', hv⟩, memo) =>
    enterLPP ks us body memo (instLevelParamsXP ks us memo body) |>.lift fun (⟨b', hb⟩, memo) =>
    let r : { r : Expr md // r = instLevelParamsP ks us e } :=
      reusePtr3 ty ty' val v' body b' ptrDecFast ptrDecFast ptrDecFast
        (fun hte hve hbe => ⟨e, by subst h; rw [instLevelParamsP_letE, ← ht, ← hv, ← hb, hte, hve, hbe]; rfl⟩)
        (fun _ => ⟨mkLetE ty' v' b' lmeta, by subst h; rw [instLevelParamsP_letE, ht, hv, hb]⟩)
    Squash.mk (h ▸ r, memo)
  | .proj sn i sub =>
    have hsc : ¬ (!sub.hasLP) = true := by
      subst h; simpa [hasLP_proj] using hcut
    instLevelParamsXP ks us memo sub hsc |>.lift fun (⟨s', hs⟩, memo) =>
    let r : { r : Expr md // r = instLevelParamsP ks us e } :=
      reusePtr1 sub s' ptrDecFast
        (fun hse => ⟨e, by subst h; rw [instLevelParamsP_proj, ← hs, hse]; rfl⟩)
        (fun _ => ⟨mkProj sn i s', by subst h; rw [instLevelParamsP_proj, hs]⟩)
    Squash.mk (h ▸ r, memo)
termination_by (sizeOf e, (0 : Nat))
decreasing_by
  all_goals apply Prod.Lex.left; simp +arith +decide

end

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

/-- Cold handoff from `instLevelParamsFastU` when `fuel == 0` on a ≥2-live compound node:
outlined so `instLevelParamsFastU` fits compactly in L1i cache. -/
@[noinline, specialize md] def handoffInstLPXP (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) (hcut : ¬ (!e.hasLP) = true) : { r : Expr md // r = instLevelParamsP ks us e } :=
  ⟨resTerm (instLevelParamsXP ks us .empty e hcut), resTerm_eq _⟩

/-- Single-pass `branchFuel`-to-`instLevelParamsXP` direct descent with zero-alloc
pointer-equality node reuse: takes `hcut : ¬ (!e.hasLP) = true` so `.sort`/`.const`/
`.fvar`/`.proj`/right-leaning `.app` skip redundant `hasLP` switches, defers
`BinderMeta.substPWC` past `fuel == 0` handoffs, and calls `@[noinline] handoffInstLPXP`. -/
@[specialize md] def instLevelParamsFastU (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) (fuel : UInt32) (hcut : ¬ (!e.hasLP) = true) :
    { r : Expr md // r = instLevelParamsP ks us e } :=
  match h : e with
  | .sort u =>
    let ⟨u', hu'⟩ := levelSubstReuse ks us u
    reusePtr1 u u' ptrDecLevelFast
      (fun hue => ⟨e, by subst h; rw [instLevelParamsP, ite_eq_right hcut, ← hu', hue]; rfl⟩)
      (fun _ => ⟨mkSort u', by rw [instLevelParamsP, ite_eq_right (h ▸ hcut), hu']⟩)
  | .const n vs =>
    let ⟨vs', hvs'⟩ := levelsSubstReuse ks us vs
    reusePtr1 vs vs' ptrDecLevelsFast
      (fun hvse => ⟨e, by subst h; rw [instLevelParamsP, ite_eq_right hcut, ← hvs', hvse]; rfl⟩)
      (fun _ => ⟨mkConst n vs', by rw [instLevelParamsP, ite_eq_right (h ▸ hcut), hvs']⟩)
  | .fvar idx ty =>
    have htc : ¬ (!ty.hasLP) = true := by
      subst h; simpa [hasLP_fvar] using hcut
    let ⟨ty', ht⟩ := instLevelParamsFastU ks us ty fuel htc
    reusePtr1 ty ty' ptrDecFast
      (fun hte => ⟨e, by subst h; rw [instLevelParamsP_fvar, ← ht, hte]; rfl⟩)
      (fun _ => ⟨mkFVar idx ty', by rw [instLevelParamsP_fvar, ht]⟩)
  | .app f a =>
    if hfc : (!f.hasLP) = true then
      have hac : ¬ (!a.hasLP) = true := by
        subst h; simp only [hasLP_app, Bool.not_eq_true'] at hcut hfc ⊢; simp [hfc] at hcut; simp [hcut]
      let ⟨a', ha⟩ := instLevelParamsFastU ks us a fuel hac
      reusePtr1 a a' ptrDecFast
        (fun hae => ⟨e, by subst h; rw [instLevelParamsP_app, instLevelParamsP_cut hfc, ← ha, hae]; rfl⟩)
        (fun _ => ⟨mkApp f a', by rw [instLevelParamsP_app, instLevelParamsP_cut hfc, ha]⟩)
    else if hac : (!a.hasLP) = true then
      let ⟨f', hf⟩ := instLevelParamsFastU ks us f fuel hfc
      reusePtr1 f f' ptrDecFast
        (fun hfe => ⟨e, by subst h; rw [instLevelParamsP_app, instLevelParamsP_cut hac, ← hf, hfe]; rfl⟩)
        (fun _ => ⟨mkApp f' a, by rw [instLevelParamsP_app, instLevelParamsP_cut hac, hf]⟩)
    else
      let bothC := isNotSortOrConst a && isNotSortOrConst f
      if bothC && fuel == 0 then
        h ▸ handoffInstLPXP ks us e (h ▸ hcut)
      else
        let fuel' := if bothC then fuel - 1 else fuel
        let ⟨f', hf⟩ := instLevelParamsFastU ks us f fuel' hfc
        let ⟨a', ha⟩ := instLevelParamsFastU ks us a fuel' hac
        reusePtr2 f f' a a' ptrDecFast ptrDecFast
          (fun hfe hae => ⟨e, by subst h; rw [instLevelParamsP_app, ← hf, ← ha, hfe, hae]; rfl⟩)
          (fun _ => ⟨mkApp f' a', by rw [instLevelParamsP_app, hf, ha]⟩)
  | .lam ty body m =>
    let tyC := !ty.hasLP
    let bC := !body.hasLP
    if htc : tyC = true then
      let m' := m.substPWC ks us
      if hbc : bC = true then
        reusePtr1 m m' ptrDecBinderMetaFast
          (fun hme => ⟨e, by
            subst h; rw [instLevelParamsP_lam, instLevelParamsP_cut htc, instLevelParamsP_cut hbc]
            dsimp only [m'] at hme; rw [hme]; rfl⟩)
          (fun _ => ⟨mkLam ty body m', by
            rw [instLevelParamsP_lam, instLevelParamsP_cut htc, instLevelParamsP_cut hbc]⟩)
      else
        let ⟨b', hb⟩ := instLevelParamsFastU ks us body fuel hbc
        reusePtr2 body b' m m' ptrDecFast ptrDecBinderMetaFast
          (fun hbe hme => ⟨e, by
            subst h; rw [instLevelParamsP_lam, instLevelParamsP_cut htc, ← hb, hbe]
            dsimp only [m'] at hme; rw [hme]; rfl⟩)
          (fun _ => ⟨mkLam ty b' m', by rw [instLevelParamsP_lam, instLevelParamsP_cut htc, hb]⟩)
    else if hbc : bC = true then
      let m' := m.substPWC ks us
      let ⟨ty', ht⟩ := instLevelParamsFastU ks us ty fuel htc
      reusePtr2 ty ty' m m' ptrDecFast ptrDecBinderMetaFast
        (fun hte hme => ⟨e, by
          subst h; rw [instLevelParamsP_lam, instLevelParamsP_cut hbc, ← ht, hte]
          dsimp only [m'] at hme; rw [hme]; rfl⟩)
        (fun _ => ⟨mkLam ty' body m', by rw [instLevelParamsP_lam, instLevelParamsP_cut hbc, ht]⟩)
    else
      let bothC := isNotSortOrConst ty && isNotSortOrConst body
      if bothC && fuel == 0 then
        h ▸ handoffInstLPXP ks us e (h ▸ hcut)
      else
        let m' := m.substPWC ks us
        let fuel' := if bothC then fuel - 1 else fuel
        let ⟨ty', ht⟩ := instLevelParamsFastU ks us ty fuel' htc
        let ⟨b', hb⟩ := instLevelParamsFastU ks us body fuel' hbc
        reusePtr3 ty ty' body b' m m' ptrDecFast ptrDecFast ptrDecBinderMetaFast
          (fun hte hbe hme => ⟨e, by
            subst h; rw [instLevelParamsP_lam, ← ht, ← hb, hte, hbe]
            dsimp only [m'] at hme; rw [hme]; rfl⟩)
          (fun _ => ⟨mkLam ty' b' m', by rw [instLevelParamsP_lam, ht, hb]⟩)
  | .forallE ty body m =>
    let tyC := !ty.hasLP
    let bC := !body.hasLP
    if htc : tyC = true then
      let m' := m.substPWC ks us
      if hbc : bC = true then
        reusePtr1 m m' ptrDecBinderMetaFast
          (fun hme => ⟨e, by
            subst h; rw [instLevelParamsP_forallE, instLevelParamsP_cut htc, instLevelParamsP_cut hbc]
            dsimp only [m'] at hme; rw [hme]; rfl⟩)
          (fun _ => ⟨mkForallE ty body m', by
            rw [instLevelParamsP_forallE, instLevelParamsP_cut htc, instLevelParamsP_cut hbc]⟩)
      else
        let ⟨b', hb⟩ := instLevelParamsFastU ks us body fuel hbc
        reusePtr2 body b' m m' ptrDecFast ptrDecBinderMetaFast
          (fun hbe hme => ⟨e, by
            subst h; rw [instLevelParamsP_forallE, instLevelParamsP_cut htc, ← hb, hbe]
            dsimp only [m'] at hme; rw [hme]; rfl⟩)
          (fun _ => ⟨mkForallE ty b' m', by rw [instLevelParamsP_forallE, instLevelParamsP_cut htc, hb]⟩)
    else if hbc : bC = true then
      let m' := m.substPWC ks us
      let ⟨ty', ht⟩ := instLevelParamsFastU ks us ty fuel htc
      reusePtr2 ty ty' m m' ptrDecFast ptrDecBinderMetaFast
        (fun hte hme => ⟨e, by
          subst h; rw [instLevelParamsP_forallE, instLevelParamsP_cut hbc, ← ht, hte]
          dsimp only [m'] at hme; rw [hme]; rfl⟩)
        (fun _ => ⟨mkForallE ty' body m', by rw [instLevelParamsP_forallE, instLevelParamsP_cut hbc, ht]⟩)
    else
      let bothC := isNotSortOrConst ty && isNotSortOrConst body
      if bothC && fuel == 0 then
        h ▸ handoffInstLPXP ks us e (h ▸ hcut)
      else
        let m' := m.substPWC ks us
        let fuel' := if bothC then fuel - 1 else fuel
        let ⟨ty', ht⟩ := instLevelParamsFastU ks us ty fuel' htc
        let ⟨b', hb⟩ := instLevelParamsFastU ks us body fuel' hbc
        reusePtr3 ty ty' body b' m m' ptrDecFast ptrDecFast ptrDecBinderMetaFast
          (fun hte hbe hme => ⟨e, by
            subst h; rw [instLevelParamsP_forallE, ← ht, ← hb, hte, hbe]
            dsimp only [m'] at hme; rw [hme]; rfl⟩)
          (fun _ => ⟨mkForallE ty' b' m', by rw [instLevelParamsP_forallE, ht, hb]⟩)
  | .letE ty val body lmeta =>
    let tyC := !ty.hasLP
    let vC := !val.hasLP
    if htv : tyC && vC then
      have htc : (!ty.hasLP) = true := (Bool.and_eq_true .. |>.mp htv).1
      have hvc : (!val.hasLP) = true := (Bool.and_eq_true .. |>.mp htv).2
      have hbc : ¬ (!body.hasLP) = true := by
        subst h; simp only [hasLP_letE, Bool.not_eq_true'] at hcut htc hvc ⊢
        simp [htc, hvc] at hcut; simp [hcut]
      let ⟨b', hb⟩ := instLevelParamsFastU ks us body fuel hbc
      reusePtr1 body b' ptrDecFast
        (fun hbe => ⟨e, by
          subst h; rw [instLevelParamsP_letE, instLevelParamsP_cut htc, instLevelParamsP_cut hvc, ← hb, hbe]; rfl⟩)
        (fun _ => ⟨mkLetE ty val b' lmeta, by
          rw [instLevelParamsP_letE, instLevelParamsP_cut htc, instLevelParamsP_cut hvc, hb]⟩)
    else
      let bC := !body.hasLP
      let tyLC := !tyC && isNotSortOrConst ty
      let vLC := !vC && isNotSortOrConst val
      let bLC := !bC && isNotSortOrConst body
      let multi := (tyLC && vLC) || (tyLC && bLC) || (vLC && bLC)
      if multi && fuel == 0 then
        h ▸ handoffInstLPXP ks us e (h ▸ hcut)
      else
        let fuel' := if multi then fuel - 1 else fuel
        let ⟨ty', ht⟩ : { r : Expr md // r = instLevelParamsP ks us ty } :=
          if htc : tyC then ⟨ty, (instLevelParamsP_cut htc).symm⟩
          else instLevelParamsFastU ks us ty fuel' htc
        let ⟨v', hv⟩ : { r : Expr md // r = instLevelParamsP ks us val } :=
          if hvc : vC then ⟨val, (instLevelParamsP_cut hvc).symm⟩
          else instLevelParamsFastU ks us val fuel' hvc
        let ⟨b', hb⟩ : { r : Expr md // r = instLevelParamsP ks us body } :=
          if hbc : bC then ⟨body, (instLevelParamsP_cut hbc).symm⟩
          else instLevelParamsFastU ks us body fuel' hbc
        reusePtr3 ty ty' val v' body b' ptrDecFast ptrDecFast ptrDecFast
          (fun hte hve hbe => ⟨e, by subst h; rw [instLevelParamsP_letE, ← ht, ← hv, ← hb, hte, hve, hbe]; rfl⟩)
          (fun _ => ⟨mkLetE ty' v' b' lmeta, by rw [instLevelParamsP_letE, ht, hv, hb]⟩)
  | .proj sn i sub =>
    have hsc : ¬ (!sub.hasLP) = true := by
      subst h; simpa [hasLP_proj] using hcut
    let ⟨s', hs⟩ := instLevelParamsFastU ks us sub fuel hsc
    reusePtr1 sub s' ptrDecFast
      (fun hse => ⟨e, by subst h; rw [instLevelParamsP_proj, ← hs, hse]; rfl⟩)
      (fun _ => ⟨mkProj sn i s', by rw [instLevelParamsP_proj, hs]⟩)
  | .bvar _ | .lit _ =>
    ⟨e, by subst h; rw [instLevelParamsP.eq_def]; split <;> rfl⟩

/-- Single-pass `branchFuel`-to-`instLevelParamsXP` direct descent wrapper. -/
@[inline] def instLevelParamsDirect (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) : Expr md :=
  if hcut : (!e.hasLP) = true then e
  else (instLevelParamsFastU ks us e branchFuelInit hcut).1

private theorem instLevelParamsDirect_eq (ks : List LevelParam) (us : List Level) :
    ∀ (e : Expr md), instLevelParamsDirect ks us e = instLevelParamsP ks us e := by
  intro e; unfold instLevelParamsDirect; split
  · rename_i hcut; exact (instLevelParamsP_cut hcut).symm
  · rename_i hcut; exact (instLevelParamsFastU ks us e branchFuelInit hcut).2

@[noinline] def instLevelParamsDispatch (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) (hcut : ¬ (!e.hasLP) = true) : Expr md :=
  if isIdLevelSubst ks us then e
  else
    match h : e with
    | .sort u =>
      let ⟨u', hu'⟩ := levelSubstReuse ks us u
      (reusePtr1 u u' ptrDecLevelFast
        (fun hue => ⟨e, by subst h; rw [instLevelParamsP, ite_eq_right hcut, ← hu', hue]; rfl⟩)
        (fun _ => ⟨mkSort u', by subst h; rw [instLevelParamsP, ite_eq_right hcut, hu']⟩) :
        { r : Expr md // r = instLevelParamsP ks us e }).1
    | .const n vs =>
      let ⟨vs', hvs'⟩ := levelsSubstReuse ks us vs
      (reusePtr1 vs vs' ptrDecLevelsFast
        (fun hvse => ⟨e, by subst h; rw [instLevelParamsP, ite_eq_right hcut, ← hvs', hvse]; rfl⟩)
        (fun _ => ⟨mkConst n vs', by subst h; rw [instLevelParamsP, ite_eq_right hcut, hvs']⟩) :
        { r : Expr md // r = instLevelParamsP ks us e }).1
    | e' =>
      (instLevelParamsFastU ks us e' branchFuelInit (h ▸ hcut)).1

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
      exact Subtype.property (p := fun r => r = instLevelParamsP ks us (.sort u)) _
    | const n vs =>
      dsimp only
      exact Subtype.property (p := fun r => r = instLevelParamsP ks us (.const n vs)) _
    | _ =>
      dsimp only
      exact (instLevelParamsFastU ks us _ branchFuelInit hcut).2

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

/-- Pack top 25 bits of `hkey` + 16-bit depth `cU` (`cU < 65536`) into a 41-bit
`UInt64` metadata word (`< 2^41`) for `FlatBTab`. Bucket start index is `(meta21U >>> 16).toUSize`. -/
@[inline] def packFlatBMetaU (hkey : UInt64) (cU : UInt64) : UInt64 :=
  ((hkey >>> 39) <<< 16) + cU

/-- Pack 41-bit `meta21U` + 1-bit `val : Bool` + 20-bit dense `(dIdx + 1)` (`dIdx < 1048575`)
into a 62-bit `UInt64` (`< 2^62`, always `≠ 0` and unboxed as `Nat`). -/
@[inline] def packFlatBSlotU (meta21U : UInt64) (val : Bool) (dIdxU : UInt64) : UInt64 :=
  (meta21U <<< 21) + (if val then 1048576 else 0) + (dIdxU + 1)

@[inline] def flatBSlotIdx (slot : Nat) : Nat := (slot % 1048576) - 1

@[inline] def flatBSlotVal (slot : Nat) : Bool := decide ((slot / 1048576) % 2 = 1)

@[inline] def flatBSlotDepth (slot : Nat) : Nat := (slot / 2097152) % 65536

@[inline] def flatBSlotMeta (slot : Nat) : Nat := slot / 2097152

theorem packFlatBMetaU_toNat {hkey cU : UInt64} (hc : cU.toNat < 65536) :
    (packFlatBMetaU hkey cU).toNat = (hkey >>> 39).toNat * 65536 + cU.toNat := by
  have hh : (hkey >>> 39).toNat < 2 ^ 25 := by
    rw [UInt64.toNat_shiftRight]
    have hlt := hkey.toNat_lt
    have : (39 : UInt64).toNat % 64 = 39 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
    omega
  have hsl : ((hkey >>> 39) <<< 16).toNat = (hkey >>> 39).toNat * 65536 := by
    rw [UInt64.toNat_shiftLeft]
    have : (16 : UInt64).toNat % 64 = 16 := by decide
    rw [this, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  unfold packFlatBMetaU
  rw [UInt64.toNat_add, hsl, Nat.mod_eq_of_lt (by omega)]

theorem packFlatBMetaU_lt {hkey cU : UInt64} (hc : cU.toNat < 65536) :
    (packFlatBMetaU hkey cU).toNat < 2 ^ 41 := by
  have hh : (hkey >>> 39).toNat < 2 ^ 25 := by
    rw [UInt64.toNat_shiftRight]
    have hlt := hkey.toNat_lt
    have : (39 : UInt64).toNat % 64 = 39 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
    omega
  rw [packFlatBMetaU_toNat hc]; omega

theorem packFlatBMetaU_depth {hkey cU : UInt64} (hc : cU.toNat < 65536) :
    (packFlatBMetaU hkey cU).toNat % 65536 = cU.toNat := by
  rw [packFlatBMetaU_toNat hc]; omega

theorem packFlatBSlotU_toNat {meta21U dIdxU : UInt64}
    (hm : meta21U.toNat < 2 ^ 41) (val : Bool) (hd : dIdxU.toNat < 1048575) :
    (packFlatBSlotU meta21U val dIdxU).toNat =
      meta21U.toNat * 2097152 + (if val then 1048576 else 0) + (dIdxU.toNat + 1) := by
  have hsl : (meta21U <<< 21).toNat = meta21U.toNat * 2097152 := by
    rw [UInt64.toNat_shiftLeft]
    have : (21 : UInt64).toNat % 64 = 21 := by decide
    rw [this, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hinc : (dIdxU + 1).toNat = dIdxU.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  unfold packFlatBSlotU
  cases val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.toNat_add, UInt64.toNat_add, hsl, hinc]
    have h0 : (0 : UInt64).toNat = 0 := by decide
    rw [h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · simp only [↓reduceIte]
    rw [UInt64.toNat_add, UInt64.toNat_add, hsl, hinc]
    have h20 : (1048576 : UInt64).toNat = 1048576 := by decide
    rw [h20, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Unboxed 1-byte (`uint8_t`) probe result for `FlatBTab`: zero `Option` allocation! -/
inductive BProbeRes (b : Bool) where
  | miss
  | hitFalse (h : false = b)
  | hitTrue (h : true = b)

/-- Dense-indexed flat open-addressed table for general `Bool` walks (used by
`MemoB` / `MemoB0`, including `constsResolveFC` in `StateC.lean`):
- `slots : Array Nat`: unboxed `< 2^62` scalars (`25b hash | 16b depth | 1b bool | 20b (idx + 1)`)
- `nodes : Array (Expr md)`: dense `Array.push`-only array, ZERO `dummyExpr`, untouched on rehash. -/
structure FlatBTab (s : Expr md → Nat → Bool) where
  slots : Array Nat
  nodes : Array (Expr md)
  mask : USize
  hmask : mask.toNat + 1 = slots.size
  hmaskLt : mask.toNat + 1 < USize.size
  hinv : ∀ (i : Nat) (hi : i < slots.size), slots[i] ≠ 0 →
    slots[i] < 4611686018427387904 ∧
    0 < slots[i] % 1048576 ∧
    flatBSlotIdx slots[i] < nodes.size ∧
    ∀ (hd : flatBSlotIdx slots[i] < nodes.size),
      flatBSlotVal slots[i] = s (nodes[flatBSlotIdx slots[i]]'hd) (flatBSlotDepth slots[i])

@[inline] def FlatBTab.singleton {s : Expr md → Nat → Bool}
    (meta21U : UInt64) (hm : meta21U.toNat < 2 ^ 41) (val : Bool) (node : Expr md)
    (eq : val = s node (meta21U.toNat % 65536)) : FlatBTab s :=
  let slotU := packFlatBSlotU meta21U val 0
  let idx : USize := (meta21U >>> 16).toUSize &&& 31
  have h31 : (31 : USize).toNat = 31 := usize_toNat_ofNat_lt (by decide)
  have hltS : idx.toNat < 32 := by
    have hle : idx.toNat ≤ (31 : USize).toNat := usize_land_le (meta21U >>> 16).toUSize 31
    omega
  let ⟨slots, hszS, hgetS⟩ := mkZeroSlotsWith1 32 idx hltS slotU.toNat
  let ⟨nodes, hszN, hgetN⟩ := mkDense1 16 node
  have hslot : slotU.toNat = meta21U.toNat * 2097152 + (if val then 1048576 else 0) + 1 := by
    simpa using packFlatBSlotU_toNat hm val (dIdxU := 0) (by decide)
  { slots := slots
    nodes := nodes
    mask := 31
    hmask := by simp [hszS, h31]
    hmaskLt := by have := usize_size_ge; omega
    hinv := fun i hi hne => by
      have hsi := hgetS i hi
      by_cases hj : i = idx.toNat
      · rw [ite_eq_left hj] at hsi
        rw [hsi]
        have hlt62 : slotU.toNat < 4611686018427387904 := by cases val <;> simp at hslot <;> omega
        have hmod : 0 < slotU.toNat % 1048576 := by cases val <;> simp at hslot <;> omega
        have hidx0 : flatBSlotIdx slotU.toNat = 0 := by
          unfold flatBSlotIdx; cases val <;> simp at hslot <;> omega
        have hdep : flatBSlotDepth slotU.toNat = meta21U.toNat % 65536 := by
          unfold flatBSlotDepth; cases val <;> simp at hslot <;> omega
        have hval : flatBSlotVal slotU.toNat = val := by
          unfold flatBSlotVal; cases val <;> simp at hslot ⊢ <;> omega
        refine ⟨hlt62, hmod, by omega, fun hd => ?_⟩
        simp only [hidx0, hdep, hval, hgetN, eq]
      · rw [ite_eq_right hj] at hsi
        exact absurd hsi hne }

@[inline] def FlatBTab.putNew {s : Expr md → Nat → Bool} (t : FlatBTab s)
    (meta21U : UInt64) (hm : meta21U.toNat < 2 ^ 41) (val : Bool) (node : Expr md)
    (eq : val = s node (meta21U.toNat % 65536)) (startIdx : USize)
    (hdCap : t.nodes.size < 1048575) : FlatBTab s :=
  let ⟨slots, nodes, mask, hmask, hmaskLt, hinv⟩ := t
  have hdCap' : nodes.size < 1048575 := hdCap
  let idx := probeEmptyIdx slots mask hmask (mask + 1) startIdx
  if hlt : idx ≤ mask then
    have hltS : idx.toNat < slots.size := by
      have := USize.le_iff_toNat_le.mp hlt; omega
    let dIdx := nodes.size
    let dIdxU := UInt64.ofNat dIdx
    have hdU : dIdxU.toNat = dIdx := by
      simp only [dIdxU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : dIdx < 2 ^ 64)]
    let slotU := packFlatBSlotU meta21U val dIdxU
    have hslot : slotU.toNat = meta21U.toNat * 2097152 + (if val then 1048576 else 0) + (dIdx + 1) := by
      rw [packFlatBSlotU_toNat hm val (by omega), hdU]
    let slots' := slots.uset idx slotU.toNat hltS
    let nodes' := nodes.push node
    { slots := slots'
      nodes := nodes'
      mask := mask
      hmask := by simp [slots', hmask]
      hmaskLt := hmaskLt
      hinv := fun i hi hne => by
        have hi0 : i < slots.size := by simpa [slots', Array.uset] using hi
        by_cases hj : idx.toNat = i
        · subst hj
          have hsi : slots'[idx.toNat]'hi = slotU.toNat := by simp [slots']
          rw [hsi]
          have hlt62 : slotU.toNat < 4611686018427387904 := by cases val <;> simp at hslot <;> omega
          have hmod : 0 < slotU.toNat % 1048576 := by cases val <;> simp at hslot <;> omega
          have hidxEq : flatBSlotIdx slotU.toNat = dIdx := by
            unfold flatBSlotIdx; cases val <;> simp at hslot <;> omega
          have hdepEq : flatBSlotDepth slotU.toNat = meta21U.toNat % 65536 := by
            unfold flatBSlotDepth; cases val <;> simp at hslot <;> omega
          have hvalEq : flatBSlotVal slotU.toNat = val := by
            unfold flatBSlotVal; cases val <;> simp at hslot ⊢ <;> omega
          refine ⟨hlt62, hmod, by simp [nodes', hidxEq, dIdx], fun hd => ?_⟩
          simp only [nodes', hidxEq, hdepEq, hvalEq, dIdx]
          rw [Array.getElem_push_eq (xs := nodes)]
          exact eq
        · have hsi : slots'[i]'hi = slots[i]'hi0 := by
            simp [slots', Array.getElem_set, hj]
          rw [hsi] at hne ⊢
          have ⟨h62, hmod, hdLt, hvEq⟩ := hinv i hi0 hne
          refine ⟨h62, hmod, by simp [nodes']; omega, fun hd => ?_⟩
          simp only [nodes']
          rw [Array.getElem_push_lt hdLt]
          exact hvEq hdLt }
  else
    { slots, nodes, mask, hmask, hmaskLt, hinv }

@[noinline] def FlatBTab.growAndInsert {s : Expr md → Nat → Bool} (t : FlatBTab s)
    (meta21U : UInt64) (hm : meta21U.toNat < 2 ^ 41) (val : Bool) (node : Expr md)
    (eq : val = s node (meta21U.toNat % 65536)) (startIdx : USize)
    (hdCap : t.nodes.size < 1048575) : FlatBTab s :=
  let ⟨slots, nodes, mask, hmask, hmaskLt, hinv⟩ := t
  if hcap : mask < 268435456 then
    let newCap := slots.size * 2
    have hmlt : mask.toNat < 268435456 := by
      have h1 := USize.lt_iff_toNat_lt.mp hcap
      have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
      omega
    let oldCap : USize := mask + 1
    have holdCap : oldCap.toNat = slots.size := by
      simp only [oldCap, USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hmaskLt]
      exact hmask
    let newMask : USize := USize.ofNat (newCap - 1)
    have hnm : newMask.toNat + 1 = newCap := by
      have hlt2 : newCap - 1 < 2 ^ 32 := by omega
      rw [usize_toNat_ofNat_lt hlt2]; omega
    have hnmLt : newMask.toNat + 1 < USize.size := by
      have hge := usize_size_ge; omega
    let newSlots0 : Array Nat := Array.replicate newCap 0
    have hnm0 : newMask.toNat + 1 = newSlots0.size := by simp [newSlots0, hnm]
    let ⟨newSlots, hszNew, hmemNew⟩ :=
      rehashSlotsGo 37 slots oldCap holdCap 0 newSlots0 newMask hnm0
        (fun j hj hne => by simp [newSlots0, Array.getElem_replicate] at hne)
    let t1 : FlatBTab s :=
      { slots := newSlots
        nodes := nodes
        mask := newMask
        hmask := by simp [hszNew, newSlots0, hnm]
        hmaskLt := hnmLt
        hinv := fun j hj hne => by
          obtain ⟨k, hk, heq⟩ := hmemNew j hj hne
          rw [heq] at hne ⊢
          exact hinv k hk hne }
    t1.putNew meta21U hm val node eq startIdx hdCap
  else
    ({ slots, nodes, mask, hmask, hmaskLt, hinv } : FlatBTab s).putNew
      meta21U hm val node eq startIdx hdCap

def FlatBTab.insert {s : Expr md → Nat → Bool} (t : FlatBTab s)
    (meta21U : UInt64) (hm : meta21U.toNat < 2 ^ 41) (val : Bool) (node : Expr md)
    (eq : val = s node (meta21U.toNat % 65536)) : FlatBTab s :=
  let ⟨slots, nodes, mask, hmask, hmaskLt, hinv⟩ := t
  if hdCap : nodes.size < 1048575 then
    let startIdx := (meta21U >>> 16).toUSize
    if nodes.size.toUSize ≥ ((mask + 1) >>> 1) then
      ({ slots, nodes, mask, hmask, hmaskLt, hinv } : FlatBTab s).growAndInsert
        meta21U hm val node eq startIdx hdCap
    else
      ({ slots, nodes, mask, hmask, hmaskLt, hinv } : FlatBTab s).putNew
        meta21U hm val node eq startIdx hdCap
  else { slots, nodes, mask, hmask, hmaskLt, hinv }

/-- The flat open-addressed dense-indexed `Bool` table. -/
abbrev BTab (s : Expr md → Nat → Bool) := FlatBTab s

/-- The pointer-keyed `Bool` memo: absent until the first shared
compound node. -/
abbrev MemoB (s : Expr md → Nat → Bool) := Option (BTab s)

/-- A `Bool` walk's result: the decision, fixed by its proof, beside
the memo. -/
abbrev ResB (s : Expr md → Nat → Bool) (e : Expr md) (c : Nat) :=
  { r : Bool // r = s e c } × MemoB s

@[noinline] def MemoB.insertFlatU {s : Expr md → Nat → Bool} (memo : MemoB s)
    (meta21U : UInt64) (hm : meta21U.toNat < 2 ^ 41) (val : Bool) (node : Expr md)
    (eq : val = s node (meta21U.toNat % 65536)) : MemoB s :=
  match memo with
  | none => some (FlatBTab.singleton meta21U hm val node eq)
  | some m => some (m.insert meta21U hm val node eq)

/-- Compatibility wrapper for `MemoB.insertFlat`. -/
@[inline] def MemoB.insertFlat {s : Expr md → Nat → Bool} (memo : MemoB s)
    (hkey : UInt64) (node : Expr md) (c : Nat) (val : Bool) (eq : val = s node c) : MemoB s :=
  if hc : c < 65536 then
    let cU := UInt64.ofNat c
    have hcu : cU.toNat = c := by
      simp only [cU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    let meta21U := packFlatBMetaU hkey cU
    memo.insertFlatU meta21U (packFlatBMetaU_lt (by omega)) val node
      (by rw [packFlatBMetaU_depth (by omega), hcu]; exact eq)
  else memo

/-- Compatibility wrapper for `MemoB.insert`. -/
@[inline] def MemoB.insert {s : Expr md → Nat → Bool} (memo : MemoB s) (key : Nat)
    (p : BEnt s) : MemoB s :=
  memo.insertFlat (hash64 (UInt64.ofNat key)) p.node p.depth p.val p.eq

@[noinline, specialize md] def FlatBTab.probeHitGo {s : Expr md → Nat → Bool}
    (m : @& FlatBTab s) (meta21U : UInt64) (e : @& Expr md) (c : Nat)
    (hc : meta21U.toNat % 65536 = c) (fuel : USize) (idx : USize) :
    BProbeRes (s e c) :=
  if hf : fuel == 0 then .miss
  else
    let idx' := idx &&& m.mask
    have hltS : idx'.toNat < m.slots.size := by
      have : idx'.toNat ≤ m.mask.toNat := usize_land_le idx m.mask
      have := m.hmask; omega
    let t := m.slots.uget idx' hltS
    if h0 : t == 0 then .miss
    else
      have hne : m.slots[idx'.toNat]'hltS ≠ 0 := by
        intro heq; simp [t, Array.uget, heq] at h0
      have ⟨hlt62, hmodPos, hdLtN, hvalEq⟩ := m.hinv idx'.toNat hltS hne
      let tU := UInt64.ofNat t
      have htU : tU.toNat = m.slots[idx'.toNat]'hltS := by
        simp only [tU, t, Array.uget, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      if hm : (tU >>> 21) == meta21U then
        have hmetaEq : flatBSlotMeta (m.slots[idx'.toNat]'hltS) = meta21U.toNat := by
          have hbe : tU >>> 21 = meta21U := beq_iff_eq.mp hm
          have h1 := uint64_shr_21 tU
          rw [hbe, htU] at h1
          exact h1.symm
        have hdepthEq : flatBSlotDepth (m.slots[idx'.toNat]'hltS) = c := by
          unfold flatBSlotDepth; unfold flatBSlotMeta at hmetaEq; rw [hmetaEq, hc]
        let dIdxU64 : UInt64 := (tU &&& 1048575) - 1
        let dIdx : USize := dIdxU64.toUSize
        have hdIdxEq : dIdx.toNat = flatBSlotIdx (m.slots[idx'.toNat]'hltS) := by
          have hand : (tU &&& 1048575).toNat = (m.slots[idx'.toNat]'hltS) % 1048576 := by
            rw [uint64_and_1048575, htU]
          have hsub : dIdxU64.toNat = (m.slots[idx'.toNat]'hltS) % 1048576 - 1 := by
            have h1 : (1 : UInt64).toNat = 1 := UInt64.toNat_one
            have hle : (1 : UInt64) ≤ (tU &&& 1048575) := UInt64.le_iff_toNat_le.mpr (by omega)
            rw [show dIdxU64 = (tU &&& 1048575) - 1 from rfl, UInt64.toNat_sub_of_le _ _ hle, hand, h1]
          have hlt32 : dIdxU64.toNat < 2 ^ 32 := by omega
          have hsz := usize_size_ge
          simp only [dIdx, UInt64.toUSize, USize.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega : dIdxU64.toNat < USize.size)]
          exact hsub
        have hdLtN' : dIdx.toNat < m.nodes.size := hdIdxEq ▸ hdLtN
        let node := m.nodes.uget dIdx hdLtN'
        match ptrDecFast node e with
        | isTrue hn =>
          have hnodeEq : m.nodes[flatBSlotIdx (m.slots[idx'.toNat]'hltS)]'hdLtN = e := by
            have : m.nodes[dIdx.toNat]'hdLtN' = e := by simpa [node, Array.uget] using hn
            simpa [hdIdxEq] using this
          have hv : flatBSlotVal (m.slots[idx'.toNat]'hltS) = s e c := by
            have h0 := hvalEq hdLtN
            rw [hnodeEq, hdepthEq] at h0
            exact h0
          have hbitToNat : ((tU >>> 20) &&& 1).toNat = (m.slots[idx'.toNat]'hltS / 1048576) % 2 := by
            rw [uint64_and_1, uint64_shr_20, htU]
          if hb : ((tU >>> 20) &&& 1) == 1 then
            have hb1 : (m.slots[idx'.toNat]'hltS / 1048576) % 2 = 1 := by
              have hbe : (tU >>> 20) &&& 1 = 1 := beq_iff_eq.mp hb
              rw [hbe, UInt64.toNat_one] at hbitToNat
              exact hbitToNat.symm
            .hitTrue (by
              have htv : flatBSlotVal (m.slots[idx'.toNat]'hltS) = true := by
                unfold flatBSlotVal; simp [hb1]
              exact htv ▸ hv)
          else
            have hb0 : (m.slots[idx'.toNat]'hltS / 1048576) % 2 ≠ 1 := by
              intro h1
              apply hb
              exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hbitToNat, h1]; rfl))
            .hitFalse (by
              have hfv : flatBSlotVal (m.slots[idx'.toNat]'hltS) = false := by
                unfold flatBSlotVal; simp [hb0]
              exact hfv ▸ hv)
        | isFalse _ =>
          m.probeHitGo meta21U e c hc (fuel - 1) (idx' + 1)
      else
        m.probeHitGo meta21U e c hc (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  all_goals exact usize_sub_one_lt (by intro h0'; subst h0'; simp at hf)

/-- The shared-node step over dense-indexed `FlatBTab` (zero `Option` allocation on hit!). -/
@[inline] def MemoB.shared {s : Expr md → Nat → Bool} (memo : MemoB s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (ResB s e c)) : Squash (ResB s e c) :=
  if hc : c < 65536 then
    let cU := UInt64.ofNat c
    have hcu : cU.toNat = c := by
      simp only [cU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    have hcU : cU.toNat < 65536 := by omega
    withAddr e fun addr =>
    let hkey := pkeyHashU addr cU
    let meta21U := packFlatBMetaU hkey cU
    have hmLt : meta21U.toNat < 2 ^ 41 := packFlatBMetaU_lt hcU
    have hcd : meta21U.toNat % 65536 = c := by rw [packFlatBMetaU_depth hcU, hcu]
    match memo with
    | none =>
      Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
        Squash.mk (⟨r, hr⟩, memo.insertFlatU meta21U hmLt r e (by rw [hcd]; exact hr))
    | some m =>
      match m.probeHitGo meta21U e c hcd (m.mask + 1) (meta21U >>> 16).toUSize with
      | .hitFalse h => Squash.mk (⟨false, h⟩, some m)
      | .hitTrue h => Squash.mk (⟨true, h⟩, some m)
      | .miss =>
        Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
          Squash.mk (⟨r, hr⟩, memo.insertFlatU meta21U hmLt r e (by rw [hcd]; exact hr))
  else rec ()

/-- The cursor-free instance: the cursored `Bool` memo at cursor
`0`. -/
abbrev MemoB0 (s : Expr md → Bool) := MemoB (fun e _ => s e)

abbrev ResB0 (s : Expr md → Bool) (e : Expr md) := { r : Bool // r = s e } × MemoB0 s

@[inline] def MemoB0.shared {s : Expr md → Bool} (memo : MemoB0 s) (e : @& Expr md)
    (rec : Unit → Squash (ResB0 s e)) : Squash (ResB0 s e) :=
  MemoB.shared (s := fun e _ => s e) memo e 0 rec

/-! ### Zero-`Prod` `BoolSt` + dense-indexed `FlatTrueTab` for conjunctive `Bool` walks

For conjunctive walks (`allLevelParamsDefined`, `wscopedB`, `leavesSub`),
any `false` result immediately short-circuits the entire walk, so the memo
only ever records `true` entries in a dense-indexed table (`slots : Array Nat`
of unboxed `< 2^62` scalars + dense `nodes : Array (Expr md)` with ZERO
`dummyExpr` padding and ZERO `Expr` RC ops on rehash). -/

/-- Dense-indexed flat open-addressed table of proved-`true` nodes. -/
structure FlatTrueTab (s : Expr md → Nat → Bool) where
  slots : Array Nat
  nodes : Array (Expr md)
  mask : USize
  hmask : mask.toNat + 1 = slots.size
  hmaskLt : mask.toNat + 1 < USize.size
  hinv : ∀ (i : Nat) (hi : i < slots.size), slots[i] ≠ 0 →
    slots[i] < 4611686018427387904 ∧
    0 < slots[i] % 1048576 ∧
    flatSlotIdx slots[i] < nodes.size ∧
    ∀ (hd : flatSlotIdx slots[i] < nodes.size),
      s (nodes[flatSlotIdx slots[i]]'hd) (flatSlotDepth slots[i]) = true

@[inline] def FlatTrueTab.singleton {s : Expr md → Nat → Bool}
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node : Expr md)
    (eq : s node (meta20U.toNat % 65536) = true) : FlatTrueTab s :=
  let slotU := packFlatSlotU meta20U 0
  let idx : USize := (meta20U >>> 16).toUSize &&& 31
  have h31 : (31 : USize).toNat = 31 := usize_toNat_ofNat_lt (by decide)
  have hltS : idx.toNat < 32 := by
    have hle : idx.toNat ≤ (31 : USize).toNat := usize_land_le (meta20U >>> 16).toUSize 31
    omega
  let ⟨slots, hszS, hgetS⟩ := mkZeroSlotsWith1 32 idx hltS slotU.toNat
  let ⟨nodes, hszN, hgetN⟩ := mkDense1 16 node
  have hslot : slotU.toNat = meta20U.toNat * 1048576 + 1 := by
    simpa using packFlatSlotU_toNat hm (dIdxU := 0) (by decide)
  { slots := slots
    nodes := nodes
    mask := 31
    hmask := by simp [hszS, h31]
    hmaskLt := by have := usize_size_ge; omega
    hinv := fun i hi hne => by
      have hsi := hgetS i hi
      by_cases hj : i = idx.toNat
      · rw [ite_eq_left hj] at hsi
        rw [hsi]
        refine ⟨by omega, by omega, by unfold flatSlotIdx; omega, fun hd => ?_⟩
        have hidx0 : flatSlotIdx slotU.toNat = 0 := by unfold flatSlotIdx; omega
        have hdep : flatSlotDepth slotU.toNat = meta20U.toNat % 65536 := by
          unfold flatSlotDepth; omega
        simp only [hidx0, hdep, hgetN, eq]
      · rw [ite_eq_right hj] at hsi
        exact absurd hsi hne }

@[inline] def FlatTrueTab.putNew {s : Expr md → Nat → Bool} (t : FlatTrueTab s)
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node : Expr md)
    (eq : s node (meta20U.toNat % 65536) = true) (startIdx : USize)
    (hdCap : t.nodes.size < 1048575) : FlatTrueTab s :=
  let ⟨slots, nodes, mask, hmask, hmaskLt, hinv⟩ := t
  have hdCap' : nodes.size < 1048575 := hdCap
  let idx := probeEmptyIdx slots mask hmask (mask + 1) startIdx
  if hlt : idx ≤ mask then
    have hltS : idx.toNat < slots.size := by
      have := USize.le_iff_toNat_le.mp hlt; omega
    let dIdx := nodes.size
    let dIdxU := UInt64.ofNat dIdx
    have hdU : dIdxU.toNat = dIdx := by
      simp only [dIdxU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : dIdx < 2 ^ 64)]
    let slotU := packFlatSlotU meta20U dIdxU
    have hslot : slotU.toNat = meta20U.toNat * 1048576 + (dIdx + 1) := by
      rw [packFlatSlotU_toNat hm (by omega), hdU]
    let slots' := slots.uset idx slotU.toNat hltS
    let nodes' := nodes.push node
    { slots := slots'
      nodes := nodes'
      mask := mask
      hmask := by simp [slots', hmask]
      hmaskLt := hmaskLt
      hinv := fun i hi hne => by
        have hi0 : i < slots.size := by simpa [slots', Array.uset] using hi
        by_cases hj : idx.toNat = i
        · subst hj
          have hsi : slots'[idx.toNat]'hi = slotU.toNat := by simp [slots']
          rw [hsi]
          have hidxEq : flatSlotIdx slotU.toNat = dIdx := by unfold flatSlotIdx; omega
          have hdepEq : flatSlotDepth slotU.toNat = meta20U.toNat % 65536 := by
            unfold flatSlotDepth; omega
          refine ⟨by omega, by omega, by simp [nodes', hidxEq, dIdx], fun hd => ?_⟩
          simp only [nodes', hidxEq, hdepEq, dIdx]
          rw [Array.getElem_push_eq (xs := nodes)]
          exact eq
        · have hsi : slots'[i]'hi = slots[i]'hi0 := by
            simp [slots', Array.getElem_set, hj]
          rw [hsi] at hne ⊢
          have ⟨h62, hmod, hdLt, hvEq⟩ := hinv i hi0 hne
          refine ⟨h62, hmod, by simp [nodes']; omega, fun hd => ?_⟩
          simp only [nodes']
          rw [Array.getElem_push_lt hdLt]
          exact hvEq hdLt }
  else
    { slots, nodes, mask, hmask, hmaskLt, hinv }

@[noinline] def FlatTrueTab.growAndInsert {s : Expr md → Nat → Bool} (t : FlatTrueTab s)
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node : Expr md)
    (eq : s node (meta20U.toNat % 65536) = true) (startIdx : USize)
    (hdCap : t.nodes.size < 1048575) : FlatTrueTab s :=
  let ⟨slots, nodes, mask, hmask, hmaskLt, hinv⟩ := t
  if hcap : mask < 268435456 then
    let newCap := slots.size * 2
    have hmlt : mask.toNat < 268435456 := by
      have h1 := USize.lt_iff_toNat_lt.mp hcap
      have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
      omega
    let oldCap : USize := mask + 1
    have holdCap : oldCap.toNat = slots.size := by
      simp only [oldCap, USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hmaskLt]
      exact hmask
    let newMask : USize := USize.ofNat (newCap - 1)
    have hnm : newMask.toNat + 1 = newCap := by
      have hlt2 : newCap - 1 < 2 ^ 32 := by omega
      rw [usize_toNat_ofNat_lt hlt2]; omega
    have hnmLt : newMask.toNat + 1 < USize.size := by
      have hge := usize_size_ge; omega
    let newSlots0 : Array Nat := Array.replicate newCap 0
    have hnm0 : newMask.toNat + 1 = newSlots0.size := by simp [newSlots0, hnm]
    let ⟨newSlots, hszNew, hmemNew⟩ :=
      rehashSlotsGo 36 slots oldCap holdCap 0 newSlots0 newMask hnm0
        (fun j hj hne => by simp [newSlots0, Array.getElem_replicate] at hne)
    let t1 : FlatTrueTab s :=
      { slots := newSlots
        nodes := nodes
        mask := newMask
        hmask := by simp [hszNew, newSlots0, hnm]
        hmaskLt := hnmLt
        hinv := fun j hj hne => by
          obtain ⟨k, hk, heq⟩ := hmemNew j hj hne
          rw [heq] at hne ⊢
          exact hinv k hk hne }
    t1.putNew meta20U hm node eq startIdx hdCap
  else
    ({ slots, nodes, mask, hmask, hmaskLt, hinv } : FlatTrueTab s).putNew
      meta20U hm node eq startIdx hdCap

def FlatTrueTab.insert {s : Expr md → Nat → Bool} (t : FlatTrueTab s)
    (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42) (node : Expr md)
    (eq : s node (meta20U.toNat % 65536) = true) : FlatTrueTab s :=
  let ⟨slots, nodes, mask, hmask, hmaskLt, hinv⟩ := t
  if hdCap : nodes.size < 1048575 then
    let startIdx := (meta20U >>> 16).toUSize
    if nodes.size.toUSize ≥ ((mask + 1) >>> 1) then
      ({ slots, nodes, mask, hmask, hmaskLt, hinv } : FlatTrueTab s).growAndInsert
        meta20U hm node eq startIdx hdCap
    else
      ({ slots, nodes, mask, hmask, hmaskLt, hinv } : FlatTrueTab s).putNew
        meta20U hm node eq startIdx hdCap
  else { slots, nodes, mask, hmask, hmaskLt, hinv }

/-- Input memo state for conjunctive `BoolSt` walks: either unallocated (`.empty`,
scalar `0`) or holding a dense-indexed table of proved-`true` nodes. -/
inductive TrueMemo (s : Expr md → Nat → Bool) where
  | empty
  | tab (t : FlatTrueTab s)

/-- Zero-`Prod` state+result for conjunctive `Bool`-valued DAG walks:
- `.fail`: `s e c = false` (scalar tag `0`, short-circuits immediately)
- `.empty`: `s e c = true` with no table allocated yet (scalar tag `1`)
- `.tab t`: `s e c = true` with dense-indexed table `t` (reused in place via reset/reuse) -/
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

@[noinline] def BoolSt.recordU {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (st : BoolSt s e c) (meta20U : UInt64) (hm : meta20U.toNat < 2 ^ 42)
    (hcd : meta20U.toNat % 65536 = c) : BoolSt s e c :=
  match st with
  | .fail hf => .fail hf
  | .empty ht => .tab (FlatTrueTab.singleton meta20U hm e (by rw [hcd]; exact ht)) ht
  | .tab t ht => .tab (t.insert meta20U hm e (by rw [hcd]; exact ht)) ht

@[noinline, specialize md] def FlatTrueTab.probeHitGo {s : Expr md → Nat → Bool}
    (t : @& FlatTrueTab s) (meta20U : UInt64) (e : @& Expr md) (c : Nat)
    (hc : meta20U.toNat % 65536 = c) (fuel : USize) (idx : USize) :
    SamePtr (s e c = true) :=
  if hf : fuel == 0 then .diff
  else
    let idx' := idx &&& t.mask
    have hltS : idx'.toNat < t.slots.size := by
      have : idx'.toNat ≤ t.mask.toNat := usize_land_le idx t.mask
      have := t.hmask; omega
    let sl := t.slots.uget idx' hltS
    if h0 : sl == 0 then .diff
    else
      have hne : t.slots[idx'.toNat]'hltS ≠ 0 := by
        intro heq; simp [sl, Array.uget, heq] at h0
      have ⟨hlt62, hmodPos, hdLtN, hvalEq⟩ := t.hinv idx'.toNat hltS hne
      let tU := UInt64.ofNat sl
      have htU : tU.toNat = t.slots[idx'.toNat]'hltS := by
        simp only [tU, sl, Array.uget, UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      if hm : (tU >>> 20) == meta20U then
        have hmetaEq : flatSlotMeta (t.slots[idx'.toNat]'hltS) = meta20U.toNat := by
          have hbe : tU >>> 20 = meta20U := beq_iff_eq.mp hm
          have h1 := uint64_shr_20 tU
          rw [hbe, htU] at h1
          exact h1.symm
        have hdepthEq : flatSlotDepth (t.slots[idx'.toNat]'hltS) = c := by
          unfold flatSlotDepth; unfold flatSlotMeta at hmetaEq; rw [hmetaEq, hc]
        let dIdxU64 : UInt64 := (tU &&& 1048575) - 1
        let dIdx : USize := dIdxU64.toUSize
        have hdIdxEq : dIdx.toNat = flatSlotIdx (t.slots[idx'.toNat]'hltS) := by
          have hand : (tU &&& 1048575).toNat = (t.slots[idx'.toNat]'hltS) % 1048576 := by
            rw [uint64_and_1048575, htU]
          have hsub : dIdxU64.toNat = (t.slots[idx'.toNat]'hltS) % 1048576 - 1 := by
            have h1 : (1 : UInt64).toNat = 1 := UInt64.toNat_one
            have hle : (1 : UInt64) ≤ (tU &&& 1048575) := UInt64.le_iff_toNat_le.mpr (by omega)
            rw [show dIdxU64 = (tU &&& 1048575) - 1 from rfl, UInt64.toNat_sub_of_le _ _ hle, hand, h1]
          have hlt32 : dIdxU64.toNat < 2 ^ 32 := by omega
          have hsz := usize_size_ge
          simp only [dIdx, UInt64.toUSize, USize.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega : dIdxU64.toNat < USize.size)]
          exact hsub
        have hdLtN' : dIdx.toNat < t.nodes.size := hdIdxEq ▸ hdLtN
        let node := t.nodes.uget dIdx hdLtN'
        match ptrDecFast node e with
        | isTrue hn =>
          have hnodeEq : t.nodes[flatSlotIdx (t.slots[idx'.toNat]'hltS)]'hdLtN = e := by
            have : t.nodes[dIdx.toNat]'hdLtN' = e := by simpa [node, Array.uget] using hn
            simpa [hdIdxEq] using this
          .same (by
            have hv := hvalEq hdLtN
            rw [hnodeEq, hdepthEq] at hv
            exact hv)
        | isFalse _ =>
          t.probeHitGo meta20U e c hc (fuel - 1) (idx' + 1)
      else
        t.probeHitGo meta20U e c hc (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  all_goals exact usize_sub_one_lt (by intro h0'; subst h0'; simp at hf)

/-- Shared-node step over `TrueMemo`/`BoolSt`: on `.fail`, drops the table immediately
without inserting; on `true`, records the node in dense-indexed `FlatTrueTab` via
`@[noinline] BoolSt.recordU`. -/
@[inline] def TrueMemo.shared {s : Expr md → Nat → Bool}
    (memo : TrueMemo s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (BoolSt s e c)) : Squash (BoolSt s e c) :=
  if hc : c < 65536 then
    let cU := UInt64.ofNat c
    have hcu : cU.toNat = c := by
      simp only [cU, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    have hcU : cU.toNat < 65536 := by omega
    withAddr e fun addr =>
    let hkey := pkeyHashU addr cU
    let meta20U := packFlatMetaU hkey cU
    have hmLt : meta20U.toNat < 2 ^ 42 := packFlatMetaU_lt hcU
    have hcd : meta20U.toNat % 65536 = c := by rw [packFlatMetaU_depth hcU, hcu]
    match memo with
    | .empty =>
      Squash.lift (rec ()) fun st => Squash.mk (st.recordU meta20U hmLt hcd)
    | .tab t =>
      match t.probeHitGo meta20U e c hcd (t.mask + 1) (meta20U >>> 16).toUSize with
      | .same ht => Squash.mk (.tab t ht)
      | .diff => Squash.lift (rec ()) fun st => Squash.mk (st.recordU meta20U hmLt hcd)
  else rec ()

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
  | .bvar _ | .lit _ =>
    Squash.mk (⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩, memo)
  | .sort u =>
    Squash.mk (⟨Level.allParamsDefined params u, by rw [allLevelParamsDefinedP]; simp [hcut]⟩, memo)
  | .const _ us =>
    Squash.mk (⟨us.all (Level.allParamsDefined params), by rw [allLevelParamsDefinedP]; simp [hcut]⟩, memo)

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
  | .bvar _ | .lit _ =>
    Squash.mk (BoolSt.ofMemo memo (by rw [allLevelParamsDefinedP]; simp [hcut]))
  | .sort u =>
    if hu : levelAllParamsLt k u = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelAllParamsLt_eq hrange, hu]))
    else
      Squash.mk (.fail (by
        have hf : levelAllParamsLt k u = false := Bool.eq_false_iff.mpr hu
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelAllParamsLt_eq hrange, hf]))
  | .const _ us =>
    if hus : levelsAllParamsLt k us = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelsAllParamsLt_eq hrange, hus]))
    else
      Squash.mk (.fail (by
        have hf : levelsAllParamsLt k us = false := Bool.eq_false_iff.mpr hus
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelsAllParamsLt_eq hrange, hf]))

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
  | .bvar _ | .lit _ =>
    Squash.mk (BoolSt.ofMemo memo (by rw [allLevelParamsDefinedP]; simp [hcut]))
  | .sort u =>
    if hu : levelAllParamsDef params u = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelAllParamsDef_eq params, hu]))
    else
      Squash.mk (.fail (by
        have hf : levelAllParamsDef params u = false := Bool.eq_false_iff.mpr hu
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelAllParamsDef_eq params, hf]))
  | .const _ us =>
    if hus : levelsAllParamsDef params us = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelsAllParamsDef_eq params, hus]))
    else
      Squash.mk (.fail (by
        have hf : levelsAllParamsDef params us = false := Bool.eq_false_iff.mpr hus
        rw [allLevelParamsDefinedP]; simp [hcut, ← levelsAllParamsDef_eq params, hf]))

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
