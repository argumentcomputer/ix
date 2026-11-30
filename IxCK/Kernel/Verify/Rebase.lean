module

public import IxCK.Kernel.Checker.Rebase
public import IxCK.Kernel.Checker.Silent
public import IxCK.Kernel.TypeChecker
public import IxCK.Kernel.Verify.Shift
public import IxCK.Kernel.Verify.EnvWF
import all IxCK.Kernel.Verify.Deep
import all IxCK.Kernel.Verify.Silent
import IxCK.Kernel.Verify.InferLemmas
import IxCK.Kernel.Verify.InferLeaves
import IxCK.Kernel.Verify.InferIOLeaves
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Knot

public section

/-!
# Verification of order-preserving `fvar` rebasing and α-renaming invariance

Proves:
1. Syntactic correctness of `collectFvarIdxs`, `collectFvarIdxs2`, `rebaseFvars`,
   `unrebaseFvars`, `unrebaseResult`, `rebaseOne`, and `rebasePair`:
   strictly ascending collection, exact membership (`hasFvar_false_iff`),
   roundtrip (`unrebaseFvars_rebaseFvars`, `rebaseFvars_unrebaseFvars`),
   and compacted scope bounds (`fvarRange_rebaseFvars_le`, `WScoped_rebaseFvars`,
   `WScoped_unrebaseFvars`).
2. Factorization of every strictly order-preserving `fvar` injection `unrebaseFvars idxs`
   (with `∀ i ∈ idxs, i < d`) into a sequence of `d - idxs.length` single-slot
   `Expr.shiftFrom` operations below ambient depth.
3. Exact α-renaming / rebasing invariance for all six `IxCK` core entrypoints
   (`whnfCore`, `whnf`, `inferTypeCore`, `inferTypeIO`, `isDefEqCore`, `annotateCore`)
   and their `SilentM` twins (`whnfCoreSilent`, `whnfSilent`, `inferTypeSilent`,
   `isDefEqSilent`, `annotateSilent` at arbitrary `preAnnotated : Bool`, and
   `coreKnotSilent.inferIO`):
   * Closed-subterm `depth := 0` invariance (`hasFvar e = false`).
   * General open-term `unrebaseFvars`, `rebaseFvars`, `rebaseOne`, and `rebasePair`
     exact soundness.
-/

namespace Ix.Kernel

open Expr

/-! ## Predicates on index tables and hereditary `fvar` occurrences -/

/-- A list of natural numbers is strictly ascending (`x₀ < x₁ < ...`). -/
@[expose] def StrictlyAsc : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictlyAsc xs

/-- `k` appears as an `fvar` index somewhere in `e` (including hereditarily inside
`fvar` type annotations). -/
@[expose] def HasFvarIdx (k : Nat) : Expr md → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => False
  | .fvar idx ty => k = idx ∨ HasFvarIdx k ty
  | .app f a => HasFvarIdx k f ∨ HasFvarIdx k a
  | .lam ty body _ | .forallE ty body _ => HasFvarIdx k ty ∨ HasFvarIdx k body
  | .letE ty val body _ => HasFvarIdx k ty ∨ HasFvarIdx k val ∨ HasFvarIdx k body
  | .proj _ _ e => HasFvarIdx k e

/-- Every `fvar` index occurring anywhere in `e` (including hereditarily inside
`fvar` type annotations) belongs to `idxs`. -/
@[expose] def FvarsIn (idxs : List Nat) : Expr md → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar idx ty => idx ∈ idxs ∧ FvarsIn idxs ty
  | .app f a => FvarsIn idxs f ∧ FvarsIn idxs a
  | .lam ty body _ | .forallE ty body _ => FvarsIn idxs ty ∧ FvarsIn idxs body
  | .letE ty val body _ => FvarsIn idxs ty ∧ FvarsIn idxs val ∧ FvarsIn idxs body
  | .proj _ _ e => FvarsIn idxs e

theorem FvarsIn_iff_HasFvarIdx (idxs : List Nat) :
    ∀ (e : Expr md), FvarsIn idxs e ↔ ∀ k, HasFvarIdx k e → k ∈ idxs := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    simp [FvarsIn, HasFvarIdx]
  | fvar idx ty ih =>
    simp only [FvarsIn, HasFvarIdx, ih]
    constructor
    · rintro ⟨hmem, hty⟩ k (rfl | hk)
      · exact hmem
      · exact hty k hk
    · intro h
      exact ⟨h idx (Or.inl rfl), fun k hk => h k (Or.inr hk)⟩
  | app f a ihf iha =>
    simp only [FvarsIn, HasFvarIdx, ihf, iha]
    constructor
    · rintro ⟨hf, ha⟩ k (hk | hk)
      · exact hf k hk
      · exact ha k hk
    · intro h
      exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    simp only [FvarsIn, HasFvarIdx, iht, ihb]
    constructor
    · rintro ⟨ht, hb⟩ k (hk | hk)
      · exact ht k hk
      · exact hb k hk
    · intro h
      exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩
  | letE ty val body _ iht ihv ihb =>
    simp only [FvarsIn, HasFvarIdx, iht, ihv, ihb]
    constructor
    · rintro ⟨ht, hv, hb⟩ k (hk | hk | hk)
      · exact ht k hk
      · exact hv k hk
      · exact hb k hk
    · intro h
      exact ⟨fun k hk => h k (Or.inl hk),
             fun k hk => h k (Or.inr (Or.inl hk)),
             fun k hk => h k (Or.inr (Or.inr hk))⟩
  | proj _ _ e ih =>
    simpa only [FvarsIn, HasFvarIdx] using ih

/-! ## Sorted insertion and list helpers -/

theorem mem_insertSortedNat (x a : Nat) (xs : List Nat) :
    a ∈ insertSortedNat x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil =>
    simp [insertSortedNat]
  | cons y ys ih =>
    by_cases h1 : x < y
    · simp only [insertSortedNat, if_pos h1, List.mem_cons]
    · cases h2 : (x == y) with
      | true =>
        have hxy : x = y := beq_iff_eq.mp h2
        subst hxy
        simp only [insertSortedNat, if_neg h1, beq_self_eq_true, ↓reduceIte, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim Or.inl id⟩
      | false =>
        simp only [insertSortedNat, if_neg h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, ih]
        exact ⟨fun h => h.elim (fun ha => Or.inr (Or.inl ha))
                  (fun h => h.elim Or.inl (fun hm => Or.inr (Or.inr hm))),
               fun h => h.elim (fun ha => Or.inr (Or.inl ha))
                  (fun h => h.elim Or.inl (fun hm => Or.inr (Or.inr hm)))⟩

theorem StrictlyAsc.insertSortedNat {xs : List Nat} (hs : StrictlyAsc xs) (x : Nat) :
    StrictlyAsc (Ix.Kernel.insertSortedNat x xs) := by
  induction xs with
  | nil =>
    simp [Ix.Kernel.insertSortedNat, StrictlyAsc]
  | cons y ys ih =>
    obtain ⟨hylt, hs'⟩ := hs
    by_cases h1 : x < y
    · simp only [Ix.Kernel.insertSortedNat, if_pos h1, StrictlyAsc]
      refine ⟨?_, hylt, hs'⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1
      · exact Nat.lt_trans h1 (hylt z hz)
    · cases h2 : (x == y) with
      | true =>
        simp only [Ix.Kernel.insertSortedNat, if_neg h1, h2, ↓reduceIte, StrictlyAsc]
        exact ⟨hylt, hs'⟩
      | false =>
        have hne : x ≠ y := fun heq => by rw [beq_iff_eq.mpr heq] at h2; cases h2
        simp only [Ix.Kernel.insertSortedNat, if_neg h1, h2, Bool.false_eq_true, ↓reduceIte,
          StrictlyAsc]
        refine ⟨?_, ih hs'⟩
        intro z hz
        rcases (mem_insertSortedNat x z ys).mp hz with rfl | hz
        · omega
        · exact hylt z hz

theorem allLt_eq_true_iff (d : Nat) (xs : List Nat) :
    allLt d xs = true ↔ ∀ x ∈ xs, x < d := by
  induction xs with
  | nil =>
    simp [allLt]
  | cons x xs ih =>
    by_cases h : x < d
    · simp only [allLt, if_pos h, ih, List.mem_cons]
      constructor
      · intro hrest y hy
        rcases hy with rfl | hy
        · exact h
        · exact hrest y hy
      · intro hall y hy
        exact hall y (Or.inr hy)
    · simp only [allLt, if_neg h, Bool.false_eq_true, false_iff]
      intro hall
      exact h (hall x (List.mem_cons.mpr (Or.inl rfl)))

theorem StrictlyAsc.getElem_lt {xs : List Nat} (hs : StrictlyAsc xs) :
    ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i] < xs[j] := by
  induction xs with
  | nil =>
    intro i _ hi _ _
    exact absurd hi (Nat.not_lt_zero _)
  | cons y ys ih =>
    obtain ⟨hylt, hs'⟩ := hs
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < ys.length := by simp at hj; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hylt (ys[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hs' (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem StrictlyAsc.getElem_lt_iff {xs : List Nat} (hs : StrictlyAsc xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    xs[i] < xs[j] ↔ i < j := by
  constructor
  · intro hlt
    by_cases hij : i < j
    · exact hij
    · by_cases heq : i = j
      · subst heq; exact absurd hlt (Nat.lt_irrefl _)
      · have hgt : xs[j] < xs[i] := hs.getElem_lt hj hi (by omega)
        omega
  · exact hs.getElem_lt hi hj

theorem StrictlyAsc.getElem_inj {xs : List Nat} (hs : StrictlyAsc xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) :
    i = j := by
  by_cases hlt : i < j
  · have := hs.getElem_lt hi hj hlt; omega
  · by_cases hgt : j < i
    · have := hs.getElem_lt hj hi hgt; omega
    · omega

theorem StrictlyAsc.nodup {xs : List Nat} (hs : StrictlyAsc xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hxlt, hs'⟩ := hs
    refine List.nodup_cons.mpr ⟨?_, ih hs'⟩
    intro hmem
    exact Nat.lt_irrefl x (hxlt x hmem)

theorem StrictlyAsc.length_le_of_bounds {start d : Nat} {xs : List Nat}
    (hs : StrictlyAsc xs) (hsd : start ≤ d)
    (hge : ∀ x ∈ xs, start ≤ x) (hlt : ∀ x ∈ xs, x < d) :
    start + xs.length ≤ d := by
  induction xs generalizing start with
  | nil =>
    simpa using hsd
  | cons x xs ih =>
    obtain ⟨hxlt, hs'⟩ := hs
    have hxge : start ≤ x := hge x (List.mem_cons.mpr (Or.inl rfl))
    have hxd : x < d := hlt x (List.mem_cons.mpr (Or.inl rfl))
    have hsub := ih (start := x + 1) hs' (by omega)
      (fun y hy => by have := hxlt y hy; omega)
      (fun y hy => hlt y (List.mem_cons.mpr (Or.inr hy)))
    simp only [List.length_cons]
    omega

theorem strictlyAsc_length_le {xs : List Nat} {d : Nat}
    (hs : StrictlyAsc xs) (hlt : ∀ x ∈ xs, x < d) :
    xs.length ≤ d := by
  simpa using hs.length_le_of_bounds (Nat.zero_le d) (fun _ _ => Nat.zero_le _) hlt

theorem isRangeFrom_of_strictlyAsc_length {start d : Nat} {xs : List Nat}
    (hs : StrictlyAsc xs) (hsd : start ≤ d)
    (hge : ∀ x ∈ xs, start ≤ x) (hlt : ∀ x ∈ xs, x < d)
    (hlen : start + xs.length = d) :
    isRangeFrom start xs = true := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hxlt, hs'⟩ := hs
    have hxge : start ≤ x := hge x (List.mem_cons.mpr (Or.inl rfl))
    have hxd : x < d := hlt x (List.mem_cons.mpr (Or.inl rfl))
    have hsub := hs'.length_le_of_bounds (start := x + 1) (by omega)
      (fun y hy => by have := hxlt y hy; omega)
      (fun y hy => hlt y (List.mem_cons.mpr (Or.inr hy)))
    simp only [List.length_cons] at hlen
    have hx : x = start := by omega
    subst hx
    simp only [isRangeFrom, beq_self_eq_true, ↓reduceIte]
    exact ih hs' (by omega)
      (fun y hy => by have := hxlt y hy; omega)
      (fun y hy => hlt y (List.mem_cons.mpr (Or.inr hy)))
      (by omega)

theorem StrictlyAsc.map_of_strictMono {xs : List Nat} {f : Nat → Nat}
    (hs : StrictlyAsc xs) (hmono : ∀ a ∈ xs, ∀ b ∈ xs, a < b → f a < f b) :
    StrictlyAsc (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hxlt, hs'⟩ := hs
    simp only [List.map_cons, StrictlyAsc]
    refine ⟨?_, ih hs' (fun a ha b hb =>
      hmono a (List.mem_cons.mpr (Or.inr ha)) b (List.mem_cons.mpr (Or.inr hb)))⟩
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hmono x (List.mem_cons.mpr (Or.inl rfl)) z (List.mem_cons.mpr (Or.inr hz)) (hxlt z hz)

/-! ## Exact index lookup specifications -/

theorem unrebaseIdxGo_lt (orig : Nat) :
    ∀ (xs : List Nat) (n : Nat) (hn : n < xs.length),
      unrebaseIdxGo orig n xs = xs[n]
  | [], _, hn => absurd hn (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ys, n + 1, hn =>
    unrebaseIdxGo_lt orig ys n (by simp at hn; omega)

theorem unrebaseIdxGo_ge (orig : Nat) :
    ∀ (xs : List Nat) (n : Nat), xs.length ≤ n → unrebaseIdxGo orig n xs = orig
  | [], n, _ => by cases n <;> rfl
  | _ :: _, 0, h => by simp at h
  | _ :: ys, n + 1, h =>
    unrebaseIdxGo_ge orig ys n (by simp at h; omega)

theorem unrebaseIdx_lt {idxs : List Nat} {i : Nat} (hi : i < idxs.length) :
    unrebaseIdx idxs i = idxs[i] :=
  unrebaseIdxGo_lt i idxs i hi

theorem unrebaseIdx_ge {idxs : List Nat} {i : Nat} (hi : idxs.length ≤ i) :
    unrebaseIdx idxs i = i :=
  unrebaseIdxGo_ge i idxs i hi

theorem unrebaseIdx_mem {idxs : List Nat} {i : Nat} (hi : i < idxs.length) :
    unrebaseIdx idxs i ∈ idxs := by
  rw [unrebaseIdx_lt hi]
  exact List.getElem_mem hi

theorem findIdxGo_getElem_of_mem :
    ∀ {xs : List Nat} {x : Nat}, x ∈ xs → ∀ (pos : Nat),
      ∃ j, ∃ (_ : j < xs.length), findIdxGo x pos xs = pos + j ∧ xs[j] = x
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, pos => by
    cases hxy : (x == y) with
    | true =>
      have heq : x = y := beq_iff_eq.mp hxy
      exact ⟨0, by simp, by simp [findIdxGo, hxy], heq.symm⟩
    | false =>
      have hne : x ≠ y := fun h => by rw [beq_iff_eq.mpr h] at hxy; cases hxy
      have hxys : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hne
        · exact h
      obtain ⟨j, hj, hfind, hget⟩ := findIdxGo_getElem_of_mem hxys (pos + 1)
      refine ⟨j + 1, by simp; omega, ?_, ?_⟩
      · simp only [findIdxGo, hxy, Bool.false_eq_true, ↓reduceIte, hfind]
        omega
      · simpa only [List.getElem_cons_succ] using hget

theorem rebaseIdx_lt_of_mem {idxs : List Nat} {x : Nat} (hx : x ∈ idxs) :
    rebaseIdx idxs x < idxs.length := by
  obtain ⟨j, hj, hfind, _⟩ := findIdxGo_getElem_of_mem hx 0
  simp only [rebaseIdx, hfind, Nat.zero_add]
  exact hj

theorem unrebaseIdx_rebaseIdx {idxs : List Nat} {x : Nat} (hx : x ∈ idxs) :
    unrebaseIdx idxs (rebaseIdx idxs x) = x := by
  obtain ⟨j, hj, hfind, hget⟩ := findIdxGo_getElem_of_mem hx 0
  simp only [rebaseIdx, hfind, Nat.zero_add]
  rw [unrebaseIdx_lt hj, hget]

theorem StrictlyAsc.rebaseIdx_unrebaseIdx {idxs : List Nat} (hs : StrictlyAsc idxs)
    {i : Nat} (hi : i < idxs.length) :
    rebaseIdx idxs (unrebaseIdx idxs i) = i := by
  have hmem : idxs[i] ∈ idxs := List.getElem_mem hi
  obtain ⟨j, hj, hfind, hget⟩ := findIdxGo_getElem_of_mem hmem 0
  rw [unrebaseIdx_lt hi]
  simp only [rebaseIdx, hfind, Nat.zero_add]
  exact hs.getElem_inj hj hi hget

theorem StrictlyAsc.rebaseIdx_lt_of_lt {idxs : List Nat} (hs : StrictlyAsc idxs)
    {x y : Nat} (hx : x ∈ idxs) (hy : y ∈ idxs) (hlt : x < y) :
    rebaseIdx idxs x < rebaseIdx idxs y := by
  obtain ⟨i, hi, hfi, hgi⟩ := findIdxGo_getElem_of_mem hx 0
  obtain ⟨j, hj, hfj, hgj⟩ := findIdxGo_getElem_of_mem hy 0
  simp only [rebaseIdx, hfi, hfj, Nat.zero_add]
  exact (hs.getElem_lt_iff hi hj).mp (by rw [hgi, hgj]; exact hlt)

/-! ## Identity-range fast-path equivalences -/

theorem findIdxGo_of_isRangeFrom :
    ∀ {xs : List Nat} {start : Nat}, isRangeFrom start xs = true → ∀ (target : Nat),
      findIdxGo target start xs = target
  | [], _, _, _ => rfl
  | y :: ys, start, h, target => by
    cases hy : (y == start) with
    | true =>
      have hyeq : y = start := beq_iff_eq.mp hy
      subst hyeq
      simp only [isRangeFrom, beq_self_eq_true, ↓reduceIte] at h
      cases ht : (target == y) with
      | true =>
        have hteq : target = y := beq_iff_eq.mp ht
        rw [findIdxGo, if_pos ht]
        exact hteq.symm
      | false =>
        simp only [findIdxGo, ht, Bool.false_eq_true, ↓reduceIte]
        exact findIdxGo_of_isRangeFrom h target
    | false =>
      simp only [isRangeFrom, hy, Bool.false_eq_true, ↓reduceIte] at h

theorem rebaseIdx_of_isIdentityIdxs {idxs : List Nat} (h : isIdentityIdxs idxs = true) (idx : Nat) :
    rebaseIdx idxs idx = idx :=
  findIdxGo_of_isRangeFrom h idx

theorem unrebaseIdxGo_of_isRangeFrom :
    ∀ {xs : List Nat} {start n : Nat}, isRangeFrom start xs = true →
      unrebaseIdxGo (start + n) n xs = start + n
  | [], _, n, _ => by cases n <;> rfl
  | y :: ys, start, n, h => by
    cases hy : (y == start) with
    | true =>
      have hyeq : y = start := beq_iff_eq.mp hy
      subst hyeq
      simp only [isRangeFrom, beq_self_eq_true, ↓reduceIte] at h
      cases n with
      | zero => rfl
      | succ n' =>
        show unrebaseIdxGo (y + (n' + 1)) n' ys = y + (n' + 1)
        have hstep : y + (n' + 1) = (y + 1) + n' := by omega
        rw [hstep]
        exact unrebaseIdxGo_of_isRangeFrom h
    | false =>
      simp only [isRangeFrom, hy, Bool.false_eq_true, ↓reduceIte] at h

theorem unrebaseIdx_of_isIdentityIdxs {idxs : List Nat} (h : isIdentityIdxs idxs = true) (idx : Nat) :
    unrebaseIdx idxs idx = idx := by
  simpa only [unrebaseIdx, Nat.zero_add] using
    (unrebaseIdxGo_of_isRangeFrom (start := 0) (n := idx) h)

theorem rebaseFvars_of_isIdentityIdxs {idxs : List Nat} (h : isIdentityIdxs idxs = true) :
    ∀ (e : Expr md), rebaseFvars idxs e = e := by
  intro e
  induction e with
  | fvar idx ty ih =>
    simp only [rebaseFvars, rebaseIdx_of_isIdentityIdxs h, ih]
  | _ =>
    simp_all [rebaseFvars]

theorem unrebaseFvars_of_isIdentityIdxs {idxs : List Nat} (h : isIdentityIdxs idxs = true) :
    ∀ (e : Expr md), unrebaseFvars idxs e = e := by
  intro e
  induction e with
  | fvar idx ty ih =>
    simp only [unrebaseFvars, unrebaseIdx_of_isIdentityIdxs h, ih]
  | _ =>
    simp_all [unrebaseFvars]

/-- `unrebaseResult` agrees unconditionally with `unrebaseFvars`. -/
theorem unrebaseResult_eq (idxs : List Nat) (e : Expr md) :
    unrebaseResult idxs e = unrebaseFvars idxs e := by
  unfold unrebaseResult
  cases h : isIdentityIdxs idxs with
  | true => simp only [↓reduceIte, unrebaseFvars_of_isIdentityIdxs h]
  | false => simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## Collection specifications and `hasFvar_false_iff` -/

theorem mem_collectFvarIdxsAcc (e : Expr md) (acc : List Nat) (k : Nat) :
    k ∈ collectFvarIdxsAcc e acc ↔ HasFvarIdx k e ∨ k ∈ acc := by
  induction e generalizing acc with
  | bvar _ | sort _ | const _ _ | lit _ =>
    simp [collectFvarIdxsAcc, HasFvarIdx]
  | fvar idx ty ih =>
    simp only [collectFvarIdxsAcc, HasFvarIdx, ih, mem_insertSortedNat]
    exact ⟨fun h => h.elim (fun ht => Or.inl (Or.inr ht))
              (fun h => h.elim (fun heq => Or.inl (Or.inl heq)) Or.inr),
           fun h => h.elim (fun h => h.elim (fun heq => Or.inr (Or.inl heq)) Or.inl)
              (fun ha => Or.inr (Or.inr ha))⟩
  | app f a ihf iha =>
    simp only [collectFvarIdxsAcc, HasFvarIdx, iha, ihf]
    exact ⟨fun h => h.elim (fun ha => Or.inl (Or.inr ha))
              (fun h => h.elim (fun hf => Or.inl (Or.inl hf)) Or.inr),
           fun h => h.elim (fun h => h.elim (fun hf => Or.inr (Or.inl hf)) Or.inl)
              (fun ha => Or.inr (Or.inr ha))⟩
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    simp only [collectFvarIdxsAcc, HasFvarIdx, ihb, iht]
    exact ⟨fun h => h.elim (fun hb => Or.inl (Or.inr hb))
              (fun h => h.elim (fun ht => Or.inl (Or.inl ht)) Or.inr),
           fun h => h.elim (fun h => h.elim (fun ht => Or.inr (Or.inl ht)) Or.inl)
              (fun ha => Or.inr (Or.inr ha))⟩
  | letE ty val body _ iht ihv ihb =>
    simp only [collectFvarIdxsAcc, HasFvarIdx, ihb, ihv, iht]
    constructor
    · rintro (hb | hv | ht | hacc)
      · exact Or.inl (Or.inr (Or.inr hb))
      · exact Or.inl (Or.inr (Or.inl hv))
      · exact Or.inl (Or.inl ht)
      · exact Or.inr hacc
    · rintro ((ht | hv | hb) | hacc)
      · exact Or.inr (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inl hv)
      · exact Or.inl hb
      · exact Or.inr (Or.inr (Or.inr hacc))
  | proj _ _ e ih =>
    simpa only [collectFvarIdxsAcc, HasFvarIdx] using ih acc

theorem mem_collectFvarIdxs (e : Expr md) (k : Nat) :
    k ∈ collectFvarIdxs e ↔ HasFvarIdx k e := by
  simpa [collectFvarIdxs] using mem_collectFvarIdxsAcc e [] k

theorem mem_collectFvarIdxs2 (a b : Expr md) (k : Nat) :
    k ∈ collectFvarIdxs2 a b ↔ HasFvarIdx k a ∨ HasFvarIdx k b := by
  simp only [collectFvarIdxs2, mem_collectFvarIdxsAcc, List.not_mem_nil, or_false]
  exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

theorem strictlyAsc_collectFvarIdxsAcc (e : Expr md) {acc : List Nat} (hs : StrictlyAsc acc) :
    StrictlyAsc (collectFvarIdxsAcc e acc) := by
  induction e generalizing acc with
  | bvar _ | sort _ | const _ _ | lit _ =>
    exact hs
  | fvar idx ty ih =>
    exact ih (hs.insertSortedNat idx)
  | app f a ihf iha =>
    exact iha (ihf hs)
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    exact ihb (iht hs)
  | letE ty val body _ iht ihv ihb =>
    exact ihb (ihv (iht hs))
  | proj _ _ e ih =>
    exact ih hs

theorem strictlyAsc_collectFvarIdxs (e : Expr md) :
    StrictlyAsc (collectFvarIdxs e) :=
  strictlyAsc_collectFvarIdxsAcc e trivial

theorem strictlyAsc_collectFvarIdxs2 (a b : Expr md) :
    StrictlyAsc (collectFvarIdxs2 a b) :=
  strictlyAsc_collectFvarIdxsAcc b (strictlyAsc_collectFvarIdxsAcc a trivial)

theorem fvarsIn_collectFvarIdxs (e : Expr md) :
    FvarsIn (collectFvarIdxs e) e :=
  (FvarsIn_iff_HasFvarIdx _ e).mpr fun k hk => (mem_collectFvarIdxs e k).mpr hk

theorem fvarsIn_collectFvarIdxs2_left (a b : Expr md) :
    FvarsIn (collectFvarIdxs2 a b) a :=
  (FvarsIn_iff_HasFvarIdx _ a).mpr fun k hk => (mem_collectFvarIdxs2 a b k).mpr (Or.inl hk)

theorem fvarsIn_collectFvarIdxs2_right (a b : Expr md) :
    FvarsIn (collectFvarIdxs2 a b) b :=
  (FvarsIn_iff_HasFvarIdx _ b).mpr fun k hk => (mem_collectFvarIdxs2 a b k).mpr (Or.inr hk)

theorem hasFvarIdx_lt_of_WScoped :
    ∀ {e : Expr md} {d : Nat}, WScoped d e → ∀ {k : Nat}, HasFvarIdx k e → k < d := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _ hk; exact nomatch hk
  | fvar idx ty ih =>
    intro d hw k hk
    simp only [WScoped] at hw
    rcases hk with rfl | hty
    · exact hw.1
    · exact Nat.lt_trans (ih hw.2 hty) hw.1
  | app f a ihf iha =>
    intro d hw k hk
    simp only [WScoped] at hw
    rcases hk with hf | ha
    · exact ihf hw.1 hf
    · exact iha hw.2 ha
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    intro d hw k hk
    simp only [WScoped] at hw
    rcases hk with ht | hb
    · exact iht hw.1 ht
    · exact ihb hw.2 hb
  | letE ty val body _ iht ihv ihb =>
    intro d hw k hk
    simp only [WScoped] at hw
    rcases hk with ht | hv | hb
    · exact iht hw.1 ht
    · exact ihv hw.2.1 hv
    · exact ihb hw.2.2 hb
  | proj _ _ e ih =>
    intro d hw k hk
    simp only [WScoped] at hw
    exact ih hw hk

theorem collectFvarIdxs_lt_of_WScoped {e : Expr md} {d : Nat} (hw : WScoped d e) :
    ∀ k ∈ collectFvarIdxs e, k < d :=
  fun k hk => hasFvarIdx_lt_of_WScoped hw ((mem_collectFvarIdxs e k).mp hk)

theorem allLt_collectFvarIdxs_of_WScoped {e : Expr md} {d : Nat} (hw : WScoped d e) :
    allLt d (collectFvarIdxs e) = true :=
  (allLt_eq_true_iff d _).mpr (collectFvarIdxs_lt_of_WScoped hw)

theorem collectFvarIdxs2_lt_of_WScoped {a b : Expr md} {d : Nat}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    ∀ k ∈ collectFvarIdxs2 a b, k < d := by
  intro k hk
  rcases (mem_collectFvarIdxs2 a b k).mp hk with ha | hb
  · exact hasFvarIdx_lt_of_WScoped hwa ha
  · exact hasFvarIdx_lt_of_WScoped hwb hb

theorem allLt_collectFvarIdxs2_of_WScoped {a b : Expr md} {d : Nat}
    (hwa : WScoped d a) (hwb : WScoped d b) :
    allLt d (collectFvarIdxs2 a b) = true :=
  (allLt_eq_true_iff d _).mpr (collectFvarIdxs2_lt_of_WScoped hwa hwb)

private theorem exists_hasFvarIdx_iff_hasFvar (e : Expr md) :
    (∃ k, HasFvarIdx k e) ↔ hasFvar e = true := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    simp [HasFvarIdx, hasFvar, Expr.hasFvar]
  | fvar idx ty _ =>
    simp only [HasFvarIdx, hasFvar, Expr.hasFvar, iff_true]
    exact ⟨idx, Or.inl rfl⟩
  | app f a ihf iha =>
    simp only [HasFvarIdx, hasFvar, Expr.hasFvar, Bool.or_eq_true]
    constructor
    · rintro ⟨k, hf | ha⟩
      · exact Or.inl (ihf.mp ⟨k, hf⟩)
      · exact Or.inr (iha.mp ⟨k, ha⟩)
    · rintro (hf | ha)
      · obtain ⟨k, hk⟩ := ihf.mpr hf; exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := iha.mpr ha; exact ⟨k, Or.inr hk⟩
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    simp only [HasFvarIdx, hasFvar, Expr.hasFvar, Bool.or_eq_true]
    constructor
    · rintro ⟨k, ht | hb⟩
      · exact Or.inl (iht.mp ⟨k, ht⟩)
      · exact Or.inr (ihb.mp ⟨k, hb⟩)
    · rintro (ht | hb)
      · obtain ⟨k, hk⟩ := iht.mpr ht; exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := ihb.mpr hb; exact ⟨k, Or.inr hk⟩
  | letE ty val body _ iht ihv ihb =>
    simp only [HasFvarIdx, hasFvar, Expr.hasFvar, Bool.or_eq_true]
    constructor
    · rintro ⟨k, ht | hv | hb⟩
      · exact Or.inl (Or.inl (iht.mp ⟨k, ht⟩))
      · exact Or.inl (Or.inr (ihv.mp ⟨k, hv⟩))
      · exact Or.inr (ihb.mp ⟨k, hb⟩)
    · rintro ((ht | hv) | hb)
      · obtain ⟨k, hk⟩ := iht.mpr ht; exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := ihv.mpr hv; exact ⟨k, Or.inr (Or.inl hk)⟩
      · obtain ⟨k, hk⟩ := ihb.mpr hb; exact ⟨k, Or.inr (Or.inr hk)⟩
  | proj _ _ e ih =>
    simpa only [HasFvarIdx, hasFvar, Expr.hasFvar] using ih

/-- An expression has no free variables iff its collected `fvar` index list is empty. -/
theorem hasFvar_false_iff (e : Expr md) :
    hasFvar e = false ↔ collectFvarIdxs e = [] := by
  constructor
  · intro hf
    cases hc : collectFvarIdxs e with
    | nil => rfl
    | cons k ks =>
      have hk : HasFvarIdx k e :=
        (mem_collectFvarIdxs e k).mp (hc ▸ List.mem_cons.mpr (Or.inl rfl))
      have ht : hasFvar e = true := (exists_hasFvarIdx_iff_hasFvar e).mp ⟨k, hk⟩
      rw [hf] at ht
      exact nomatch ht
  · intro hc
    cases hf : hasFvar e with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := (exists_hasFvarIdx_iff_hasFvar e).mpr hf
      have hmem : k ∈ collectFvarIdxs e := (mem_collectFvarIdxs e k).mpr hk
      rw [hc] at hmem
      exact nomatch hmem

/-- An expression has no free variables iff its `fvarRange` is `0`. -/
theorem hasFvar_false_iff_fvarRange (e : Expr md) :
    hasFvar e = false ↔ e.fvarRange = 0 :=
  Expr.hasFvar_eq_false_iff

/-! ## Roundtrip and scope bounds for `rebaseFvars` / `unrebaseFvars` -/

/-- Exact roundtrip: unrebasing a rebased expression recovers the original term. -/
theorem unrebaseFvars_rebaseFvars {idxs : List Nat} {e : Expr md}
    (hin : FvarsIn idxs e) :
    unrebaseFvars idxs (rebaseFvars idxs e) = e := by
  induction e with
  | fvar idx ty ih =>
    obtain ⟨hmem, hty⟩ := hin
    simp only [rebaseFvars, unrebaseFvars, unrebaseIdx_rebaseIdx hmem, ih hty]
  | app f a ihf iha =>
    obtain ⟨hf, ha⟩ := hin
    simp only [rebaseFvars, unrebaseFvars, ihf hf, iha ha]
  | lam ty body _ iht ihb =>
    obtain ⟨ht, hb⟩ := hin
    simp only [rebaseFvars, unrebaseFvars, iht ht, ihb hb]
  | forallE ty body _ iht ihb =>
    obtain ⟨ht, hb⟩ := hin
    simp only [rebaseFvars, unrebaseFvars, iht ht, ihb hb]
  | letE ty val body _ iht ihv ihb =>
    obtain ⟨ht, hv, hb⟩ := hin
    simp only [rebaseFvars, unrebaseFvars, iht ht, ihv hv, ihb hb]
  | proj _ _ e ih =>
    simp only [rebaseFvars, unrebaseFvars, ih hin]
  | bvar _ | sort _ | const _ _ | lit _ =>
    rfl

private theorem rebaseFvars_unrebaseFvars_aux {idxs : List Nat} (hs : StrictlyAsc idxs) :
    ∀ {e : Expr md} {m : Nat}, m ≤ idxs.length → WScoped m e →
      rebaseFvars idxs (unrebaseFvars idxs e) = e := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro m hm hw
    simp only [WScoped] at hw
    have hidx : idx < idxs.length := Nat.lt_of_lt_of_le hw.1 hm
    simp only [unrebaseFvars, rebaseFvars, hs.rebaseIdx_unrebaseIdx hidx,
      ih (Nat.le_of_lt hidx) hw.2]
  | app f a ihf iha =>
    intro m hm hw
    simp only [WScoped] at hw
    simp only [unrebaseFvars, rebaseFvars, ihf hm hw.1, iha hm hw.2]
  | lam ty body _ iht ihb =>
    intro m hm hw
    simp only [WScoped] at hw
    simp only [unrebaseFvars, rebaseFvars, iht hm hw.1, ihb hm hw.2]
  | forallE ty body _ iht ihb =>
    intro m hm hw
    simp only [WScoped] at hw
    simp only [unrebaseFvars, rebaseFvars, iht hm hw.1, ihb hm hw.2]
  | letE ty val body _ iht ihv ihb =>
    intro m hm hw
    simp only [WScoped] at hw
    simp only [unrebaseFvars, rebaseFvars, iht hm hw.1, ihv hm hw.2.1, ihb hm hw.2.2]
  | proj _ _ e ih =>
    intro m hm hw
    simp only [WScoped] at hw
    simp only [unrebaseFvars, rebaseFvars, ih hm hw]
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _; rfl

/-- Reverse roundtrip: rebasing an unrebased well-scoped term recovers the compacted term. -/
theorem rebaseFvars_unrebaseFvars {idxs : List Nat} (hs : StrictlyAsc idxs)
    {e : Expr md} (hw : WScoped idxs.length e) :
    rebaseFvars idxs (unrebaseFvars idxs e) = e :=
  rebaseFvars_unrebaseFvars_aux hs (Nat.le_refl _) hw

/-- Compaction bounds `fvarRange` by `idxs.length`. -/
theorem fvarRange_rebaseFvars_le {idxs : List Nat} {e : Expr md}
    (hin : FvarsIn idxs e) :
    (rebaseFvars idxs e).fvarRange ≤ idxs.length := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    simp [rebaseFvars, Expr.fvarRange]
  | fvar idx ty _ =>
    simp only [rebaseFvars, Expr.fvarRange]
    exact rebaseIdx_lt_of_mem hin.1
  | app f a ihf iha =>
    simp only [rebaseFvars, Expr.fvarRange, Nat.max_le]
    exact ⟨ihf hin.1, iha hin.2⟩
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    simp only [rebaseFvars, Expr.fvarRange, Nat.max_le]
    exact ⟨iht hin.1, ihb hin.2⟩
  | letE ty val body _ iht ihv ihb =>
    simp only [rebaseFvars, Expr.fvarRange, Nat.max_le]
    exact ⟨⟨iht hin.1, ihv hin.2.1⟩, ihb hin.2.2⟩
  | proj _ _ e ih =>
    simpa only [rebaseFvars, Expr.fvarRange] using ih hin

private theorem WScoped_rebaseFvars_of_lt {idxs : List Nat} (hs : StrictlyAsc idxs) :
    ∀ {e : Expr md} {d m : Nat},
      WScoped d e → FvarsIn idxs e →
      (∀ k, HasFvarIdx k e → k < d → rebaseIdx idxs k < m) →
      WScoped m (rebaseFvars idxs e) := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _ _ _; simp [rebaseFvars, WScoped]
  | fvar idx ty ih =>
    intro d m hw hin hm
    simp only [WScoped] at hw
    simp only [rebaseFvars, WScoped]
    refine ⟨hm idx (Or.inl rfl) hw.1, ?_⟩
    refine ih hw.2 hin.2 ?_
    intro k hk hlt
    have hkmem : k ∈ idxs := (FvarsIn_iff_HasFvarIdx idxs ty).mp hin.2 k hk
    exact hs.rebaseIdx_lt_of_lt hkmem hin.1 hlt
  | app f a ihf iha =>
    intro d m hw hin hm
    simp only [WScoped] at hw
    simp only [rebaseFvars, WScoped]
    exact ⟨ihf hw.1 hin.1 (fun k hk => hm k (Or.inl hk)),
           iha hw.2 hin.2 (fun k hk => hm k (Or.inr hk))⟩
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    intro d m hw hin hm
    simp only [WScoped] at hw
    simp only [rebaseFvars, WScoped]
    exact ⟨iht hw.1 hin.1 (fun k hk => hm k (Or.inl hk)),
           ihb hw.2 hin.2 (fun k hk => hm k (Or.inr hk))⟩
  | letE ty val body _ iht ihv ihb =>
    intro d m hw hin hm
    simp only [WScoped] at hw
    simp only [rebaseFvars, WScoped]
    exact ⟨iht hw.1 hin.1 (fun k hk => hm k (Or.inl hk)),
           ihv hw.2.1 hin.2.1 (fun k hk => hm k (Or.inr (Or.inl hk))),
           ihb hw.2.2 hin.2.2 (fun k hk => hm k (Or.inr (Or.inr hk)))⟩
  | proj _ _ e ih =>
    intro d m hw hin hm
    simp only [WScoped] at hw
    simp only [rebaseFvars, WScoped]
    exact ih hw hin hm

/-- Strictly order-preserving compaction preserves hereditary well-scopedness
at compacted depth `idxs.length`. -/
theorem WScoped_rebaseFvars {idxs : List Nat} (hs : StrictlyAsc idxs)
    {e : Expr md} {d : Nat} (hw : WScoped d e) (hin : FvarsIn idxs e) :
    WScoped idxs.length (rebaseFvars idxs e) :=
  WScoped_rebaseFvars_of_lt hs hw hin fun k hk _ =>
    rebaseIdx_lt_of_mem ((FvarsIn_iff_HasFvarIdx idxs e).mp hin k hk)

private theorem WScoped_unrebaseFvars_of_lt {idxs : List Nat} (hs : StrictlyAsc idxs) :
    ∀ {e : Expr md} {m d : Nat},
      m ≤ idxs.length → WScoped m e →
      (∀ i < m, unrebaseIdx idxs i < d) →
      WScoped d (unrebaseFvars idxs e) := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _ _ _; simp [unrebaseFvars, WScoped]
  | fvar idx ty ih =>
    intro m d hm hw hbd
    simp only [WScoped] at hw
    simp only [unrebaseFvars, WScoped]
    have hidxLen : idx < idxs.length := Nat.lt_of_lt_of_le hw.1 hm
    refine ⟨hbd idx hw.1, ?_⟩
    refine ih (Nat.le_of_lt hidxLen) hw.2 ?_
    intro i hi
    have hiLen : i < idxs.length := Nat.lt_trans hi hidxLen
    rw [unrebaseIdx_lt hiLen, unrebaseIdx_lt hidxLen]
    exact hs.getElem_lt hiLen hidxLen hi
  | app f a ihf iha =>
    intro m d hm hw hbd
    simp only [WScoped] at hw
    simp only [unrebaseFvars, WScoped]
    exact ⟨ihf hm hw.1 hbd, iha hm hw.2 hbd⟩
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    intro m d hm hw hbd
    simp only [WScoped] at hw
    simp only [unrebaseFvars, WScoped]
    exact ⟨iht hm hw.1 hbd, ihb hm hw.2 hbd⟩
  | letE ty val body _ iht ihv ihb =>
    intro m d hm hw hbd
    simp only [WScoped] at hw
    simp only [unrebaseFvars, WScoped]
    exact ⟨iht hm hw.1 hbd, ihv hm hw.2.1 hbd, ihb hm hw.2.2 hbd⟩
  | proj _ _ e ih =>
    intro m d hm hw hbd
    simp only [WScoped] at hw
    simp only [unrebaseFvars, WScoped]
    exact ih hm hw hbd

/-- Strictly order-preserving expansion preserves hereditary well-scopedness
at ambient depth `d` whenever every index in `idxs` is `< d`. -/
theorem WScoped_unrebaseFvars {idxs : List Nat} {d : Nat}
    (hs : StrictlyAsc idxs) (hlt : ∀ x ∈ idxs, x < d)
    {e : Expr md} (hw : WScoped idxs.length e) :
    WScoped d (unrebaseFvars idxs e) :=
  WScoped_unrebaseFvars_of_lt hs (Nat.le_refl _) hw fun _ hi =>
    hlt _ (unrebaseIdx_mem hi)

/-- Unified specification of `rebaseOne` across all fast paths on well-scoped inputs. -/
theorem rebaseOne_spec {e : Expr md} {d : Nat} (hw : WScoped d e) :
    let r := rebaseOne e d
    r.1 = rebaseFvars r.2.1 e ∧
    r.2.1 = collectFvarIdxs e ∧
    r.2.2 = r.2.1.length ∧
    StrictlyAsc r.2.1 ∧
    FvarsIn r.2.1 e ∧
    (∀ i ∈ r.2.1, i < d) ∧
    WScoped r.2.2 r.1 ∧
    unrebaseFvars r.2.1 r.1 = e := by
  have hs := strictlyAsc_collectFvarIdxs e
  have hin := fvarsIn_collectFvarIdxs e
  have hlt := collectFvarIdxs_lt_of_WScoped hw
  have hall := allLt_collectFvarIdxs_of_WScoped hw
  cases hf : hasFvar e with
  | false =>
    have hnil : collectFvarIdxs e = [] := (hasFvar_false_iff e).mp hf
    have hr : rebaseOne e d = (e, [], 0) := by
      unfold rebaseOne; simp only [hf, Bool.not_false, ↓reduceIte]
    dsimp only; rw [hr]
    exact ⟨(rebaseFvars_of_isIdentityIdxs (idxs := []) rfl e).symm,
      hnil.symm, rfl, trivial, hnil ▸ hin, (fun _ h => nomatch h),
      WScoped.of_not_hasFvar hf, unrebaseFvars_of_isIdentityIdxs (idxs := []) rfl e⟩
  | true =>
    cases hid : isIdentityIdxs (collectFvarIdxs e) with
    | true =>
      have hr : rebaseOne e d = (e, collectFvarIdxs e, (collectFvarIdxs e).length) := by
        unfold rebaseOne; dsimp only
        simp only [hf, hall, hid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have heq : rebaseFvars (collectFvarIdxs e) e = e := rebaseFvars_of_isIdentityIdxs hid e
      dsimp only; rw [hr]
      exact ⟨heq.symm, rfl, rfl, hs, hin, hlt,
        Eq.mp (congrArg (WScoped (collectFvarIdxs e).length) heq)
          (WScoped_rebaseFvars hs hw hin),
        unrebaseFvars_of_isIdentityIdxs hid e⟩
    | false =>
      have hr : rebaseOne e d =
          (rebaseFvars (collectFvarIdxs e) e, collectFvarIdxs e, (collectFvarIdxs e).length) := by
        unfold rebaseOne; dsimp only
        simp only [hf, hall, hid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only; rw [hr]
      exact ⟨rfl, rfl, rfl, hs, hin, hlt,
        WScoped_rebaseFvars hs hw hin, unrebaseFvars_rebaseFvars hin⟩

/-- Unified specification of `rebasePair` across all fast paths on well-scoped inputs. -/
theorem rebasePair_spec {a b : Expr md} {d : Nat} (hwa : WScoped d a) (hwb : WScoped d b) :
    let r := rebasePair a b d
    r.1 = rebaseFvars r.2.2.1 a ∧
    r.2.1 = rebaseFvars r.2.2.1 b ∧
    r.2.2.1 = collectFvarIdxs2 a b ∧
    r.2.2.2 = r.2.2.1.length ∧
    StrictlyAsc r.2.2.1 ∧
    FvarsIn r.2.2.1 a ∧
    FvarsIn r.2.2.1 b ∧
    (∀ i ∈ r.2.2.1, i < d) ∧
    WScoped r.2.2.2 r.1 ∧
    WScoped r.2.2.2 r.2.1 ∧
    unrebaseFvars r.2.2.1 r.1 = a ∧
    unrebaseFvars r.2.2.1 r.2.1 = b := by
  have hs := strictlyAsc_collectFvarIdxs2 a b
  have hina := fvarsIn_collectFvarIdxs2_left a b
  have hinb := fvarsIn_collectFvarIdxs2_right a b
  have hlt := collectFvarIdxs2_lt_of_WScoped hwa hwb
  have hall := allLt_collectFvarIdxs2_of_WScoped hwa hwb
  cases hboth : (!hasFvar a && !hasFvar b) with
  | true =>
    have hboth' := hboth
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hboth'
    obtain ⟨hfa, hfb⟩ := hboth'
    have hnil : collectFvarIdxs2 a b = [] := by
      cases hc : collectFvarIdxs2 a b with
      | nil => rfl
      | cons k ks =>
        have hk := (mem_collectFvarIdxs2 a b k).mp (hc ▸ List.mem_cons.mpr (Or.inl rfl))
        rcases hk with ha | hb
        · have ht := (exists_hasFvarIdx_iff_hasFvar a).mp ⟨k, ha⟩
          rw [hfa] at ht; exact nomatch ht
        · have ht := (exists_hasFvarIdx_iff_hasFvar b).mp ⟨k, hb⟩
          rw [hfb] at ht; exact nomatch ht
    have hr : rebasePair a b d = (a, b, [], 0) := by
      unfold rebasePair; simp only [hboth, ↓reduceIte]
    dsimp only; rw [hr]
    exact ⟨(rebaseFvars_of_isIdentityIdxs (idxs := []) rfl a).symm,
      (rebaseFvars_of_isIdentityIdxs (idxs := []) rfl b).symm,
      hnil.symm, rfl, trivial, hnil ▸ hina, hnil ▸ hinb, (fun _ h => nomatch h),
      WScoped.of_not_hasFvar hfa, WScoped.of_not_hasFvar hfb,
      unrebaseFvars_of_isIdentityIdxs (idxs := []) rfl a,
      unrebaseFvars_of_isIdentityIdxs (idxs := []) rfl b⟩
  | false =>
    cases hid : isIdentityIdxs (collectFvarIdxs2 a b) with
    | true =>
      have hr : rebasePair a b d =
          (a, b, collectFvarIdxs2 a b, (collectFvarIdxs2 a b).length) := by
        unfold rebasePair; dsimp only
        simp only [hboth, hall, hid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have heqa : rebaseFvars (collectFvarIdxs2 a b) a = a := rebaseFvars_of_isIdentityIdxs hid a
      have heqb : rebaseFvars (collectFvarIdxs2 a b) b = b := rebaseFvars_of_isIdentityIdxs hid b
      dsimp only; rw [hr]
      exact ⟨heqa.symm, heqb.symm, rfl, rfl, hs, hina, hinb, hlt,
        Eq.mp (congrArg (WScoped (collectFvarIdxs2 a b).length) heqa)
          (WScoped_rebaseFvars hs hwa hina),
        Eq.mp (congrArg (WScoped (collectFvarIdxs2 a b).length) heqb)
          (WScoped_rebaseFvars hs hwb hinb),
        unrebaseFvars_of_isIdentityIdxs hid a, unrebaseFvars_of_isIdentityIdxs hid b⟩
    | false =>
      have hr : rebasePair a b d =
          (rebaseFvars (collectFvarIdxs2 a b) a, rebaseFvars (collectFvarIdxs2 a b) b,
            collectFvarIdxs2 a b, (collectFvarIdxs2 a b).length) := by
        unfold rebasePair; dsimp only
        simp only [hboth, hall, hid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only; rw [hr]
      exact ⟨rfl, rfl, rfl, rfl, hs, hina, hinb, hlt,
        WScoped_rebaseFvars hs hwa hina, WScoped_rebaseFvars hs hwb hinb,
        unrebaseFvars_rebaseFvars hina, unrebaseFvars_rebaseFvars hinb⟩

/-! ## Factoring `unrebaseFvars` into single-slot `Expr.shiftFrom` steps -/

/-- Proof-only hereditary `fvar` renaming by an arbitrary index function. -/
private def mapFvars (f : Nat → Nat) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar idx ty => .fvar (f idx) (mapFvars f ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app fn a => .app (mapFvars f fn) (mapFvars f a)
  | .lam ty body bi => .lam (mapFvars f ty) (mapFvars f body) bi
  | .forallE ty body bi => .forallE (mapFvars f ty) (mapFvars f body) bi
  | .letE ty val body lmeta =>
    .letE (mapFvars f ty) (mapFvars f val) (mapFvars f body) lmeta
  | .lit l => .lit l
  | .proj s i e => .proj s i (mapFvars f e)

private def shiftIdx (p i : Nat) : Nat :=
  if p ≤ i then i + 1 else i

private def unshiftIdx (p i : Nat) : Nat :=
  if p < i then i - 1 else i

private def firstMissing (start : Nat) : List Nat → Nat
  | [] => start
  | x :: xs => if x == start then firstMissing (start + 1) xs else start

private theorem le_firstMissing :
    ∀ (xs : List Nat) (start : Nat), start ≤ firstMissing start xs
  | [], _ => Nat.le_refl _
  | x :: xs, start => by
    unfold firstMissing
    split
    · exact Nat.le_trans (Nat.le_succ start) (le_firstMissing xs (start + 1))
    · exact Nat.le_refl _

private theorem firstMissing_le :
    ∀ (xs : List Nat) (start : Nat), firstMissing start xs ≤ start + xs.length
  | [], start => by simp [firstMissing]
  | x :: xs, start => by
    unfold firstMissing
    split
    · have ih := firstMissing_le xs (start + 1)
      simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

private theorem firstMissing_not_mem :
    ∀ {xs : List Nat} {start : Nat}, StrictlyAsc xs → (∀ y ∈ xs, start ≤ y) →
      firstMissing start xs ∉ xs
  | [], _, _, _ => by simp
  | x :: xs, start, hs, hge => by
    obtain ⟨hxlt, hs'⟩ := hs
    have hxge : start ≤ x := hge x (List.mem_cons.mpr (Or.inl rfl))
    cases h : (x == start) with
    | true =>
      have hxs : x = start := beq_iff_eq.mp h
      subst hxs
      simp only [firstMissing, beq_self_eq_true, ↓reduceIte, List.mem_cons, not_or]
      refine ⟨?_, firstMissing_not_mem hs' (fun y hy => by have := hxlt y hy; omega)⟩
      have hle := le_firstMissing xs (x + 1)
      omega
    | false =>
      have hne : x ≠ start := fun heq => by rw [beq_iff_eq.mpr heq] at h; cases h
      simp only [firstMissing, h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      refine ⟨hne.symm, ?_⟩
      intro hmem
      have := hxlt start hmem
      omega

private theorem unrebaseFvars_eq_mapFvars (idxs : List Nat) :
    ∀ (e : Expr md), unrebaseFvars idxs e = mapFvars (unrebaseIdx idxs) e := by
  intro e
  induction e <;> simp_all [unrebaseFvars, mapFvars]

private theorem mapFvars_comp (g f : Nat → Nat) :
    ∀ (e : Expr md), mapFvars g (mapFvars f e) = mapFvars (fun i => g (f i)) e := by
  intro e
  induction e <;> simp_all [mapFvars]

private theorem mapFvars_congr_of_WScoped {f g : Nat → Nat} :
    ∀ {e : Expr md} {m : Nat}, WScoped m e → (∀ i < m, f i = g i) →
      mapFvars f e = mapFvars g e := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro m hw hfg
    simp only [WScoped] at hw
    simp only [mapFvars, hfg idx hw.1, ih hw.2 (fun i hi => hfg i (Nat.lt_trans hi hw.1))]
  | app f a ihf iha =>
    intro m hw hfg
    simp only [WScoped] at hw
    simp only [mapFvars, ihf hw.1 hfg, iha hw.2 hfg]
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    intro m hw hfg
    simp only [WScoped] at hw
    simp only [mapFvars, iht hw.1 hfg, ihb hw.2 hfg]
  | letE ty val body _ iht ihv ihb =>
    intro m hw hfg
    simp only [WScoped] at hw
    simp only [mapFvars, iht hw.1 hfg, ihv hw.2.1 hfg, ihb hw.2.2 hfg]
  | proj _ _ e ih =>
    intro m hw hfg
    simp only [WScoped] at hw
    simp only [mapFvars, ih hw hfg]
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _; rfl

private theorem mapFvars_id :
    ∀ (e : Expr md), mapFvars (fun i => i) e = e := by
  intro e
  induction e <;> simp_all [mapFvars]

private theorem shiftFrom_eq_mapFvars {p : Nat} :
    ∀ {e : Expr md} {d : Nat}, WScoped d e →
      Expr.shiftFrom p e = mapFvars (shiftIdx p) e := by
  intro e
  induction e with
  | fvar idx ty ih =>
    intro d hw
    simp only [WScoped] at hw
    by_cases hp : p ≤ idx
    · simp only [Expr.shiftFrom, ge_iff_le, if_pos hp, mapFvars, shiftIdx, ih hw.2]
    · simp only [Expr.shiftFrom, ge_iff_le, if_neg hp, mapFvars, shiftIdx]
      congr 1
      have hty : mapFvars (shiftIdx p) ty = mapFvars (fun i => i) ty :=
        mapFvars_congr_of_WScoped hw.2 (fun i hi => by simp only [shiftIdx]; rw [if_neg (by omega)])
      rw [hty, mapFvars_id]
  | app f a ihf iha =>
    intro d hw
    simp only [WScoped] at hw
    simp only [Expr.shiftFrom, mapFvars, ihf hw.1, iha hw.2]
  | lam ty body _ iht ihb | forallE ty body _ iht ihb =>
    intro d hw
    simp only [WScoped] at hw
    simp only [Expr.shiftFrom, mapFvars, iht hw.1, ihb hw.2]
  | letE ty val body _ iht ihv ihb =>
    intro d hw
    simp only [WScoped] at hw
    simp only [Expr.shiftFrom, mapFvars, iht hw.1, ihv hw.2.1, ihb hw.2.2]
  | proj _ _ e ih =>
    intro d hw
    simp only [WScoped] at hw
    simp only [Expr.shiftFrom, mapFvars, ih hw]
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ _; rfl

private theorem shiftFrom_unrebaseFvars_step {p d₁ : Nat} {idxs : List Nat}
    (hs : StrictlyAsc idxs) (hlt : ∀ x ∈ idxs, x < d₁ + 1)
    (hp : p ≤ d₁) (hnot : p ∉ idxs) :
    let idxs' := idxs.map (unshiftIdx p)
    StrictlyAsc idxs' ∧
    (∀ y ∈ idxs', y < d₁) ∧
    (∀ {e : Expr md}, WScoped idxs.length e →
      Expr.shiftFrom p (unrebaseFvars idxs' e) = unrebaseFvars idxs e) := by
  have hs' : StrictlyAsc (idxs.map (unshiftIdx p)) :=
    hs.map_of_strictMono fun a ha b hb hab => by
      have hap : a ≠ p := fun h => hnot (h ▸ ha)
      have hbp : b ≠ p := fun h => hnot (h ▸ hb)
      simp only [unshiftIdx]
      split <;> split <;> omega
  have hlt' : ∀ y ∈ idxs.map (unshiftIdx p), y < d₁ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxd : x < d₁ + 1 := hlt x hx
    have hxp : x ≠ p := fun h => hnot (h ▸ hx)
    simp only [unshiftIdx]
    split <;> omega
  refine ⟨hs', hlt', ?_⟩
  intro e hw
  have hw' : WScoped (idxs.map (unshiftIdx p)).length e := by
    simpa only [List.length_map] using hw
  have hwu : WScoped d₁ (unrebaseFvars (idxs.map (unshiftIdx p)) e) :=
    WScoped_unrebaseFvars hs' hlt' hw'
  rw [shiftFrom_eq_mapFvars hwu, unrebaseFvars_eq_mapFvars, unrebaseFvars_eq_mapFvars,
    mapFvars_comp]
  refine mapFvars_congr_of_WScoped hw ?_
  intro i hi
  have hi' : i < (idxs.map (unshiftIdx p)).length := by simpa only [List.length_map] using hi
  rw [unrebaseIdx_lt hi', unrebaseIdx_lt hi, List.getElem_map]
  have hxmem : idxs[i] ∈ idxs := List.getElem_mem hi
  have hxp : idxs[i] ≠ p := fun h => hnot (h ▸ hxmem)
  simp only [shiftIdx, unshiftIdx]
  split <;> split <;> omega

/-! ## Kernel α-renaming / rebasing invariance (`CheckM`) -/

variable {mode : CheckMode}

private theorem except_map_id_of_eq {α : Type} {f : α → α} (hf : ∀ a, f a = a) :
    ∀ (x : CheckM md α), x.map f = x
  | .error _ => rfl
  | .ok a => congrArg Except.ok (hf a)

private theorem core_unrebase_aux {env : Env md} (henv : EnvWF env) (fuel : Nat) :
    ∀ (gap : Nat) {idxs : List Nat} {d : Nat},
      StrictlyAsc idxs →
      (∀ x ∈ idxs, x < d) →
      d = idxs.length + gap →
      (∀ {e : Expr md}, WScoped idxs.length e →
        whnfCore mode env fuel d (unrebaseFvars idxs e) =
          (whnfCore mode env fuel idxs.length e).map (unrebaseFvars idxs)) ∧
      (∀ {e : Expr md}, WScoped idxs.length e →
        whnf mode env fuel d (unrebaseFvars idxs e) =
          (whnf mode env fuel idxs.length e).map (unrebaseFvars idxs)) ∧
      (∀ {e : Expr md}, WScoped idxs.length e →
        inferTypeCore mode env fuel d (unrebaseFvars idxs e) =
          (inferTypeCore mode env fuel idxs.length e).map (unrebaseFvars idxs)) ∧
      (∀ {e : Expr md}, WScoped idxs.length e →
        inferTypeIO mode env fuel d (unrebaseFvars idxs e) =
          (inferTypeIO mode env fuel idxs.length e).map (unrebaseFvars idxs)) ∧
      (∀ {a b : Expr md}, WScoped idxs.length a → WScoped idxs.length b →
        isDefEqCore mode env fuel d (unrebaseFvars idxs a) (unrebaseFvars idxs b) =
          isDefEqCore mode env fuel idxs.length a b) ∧
      (∀ {e : Expr md}, WScoped idxs.length e →
        annotateCore mode env fuel d (unrebaseFvars idxs e) =
          (annotateCore mode env fuel idxs.length e).map (unrebaseFvars idxs)) := by
  intro gap
  induction gap with
  | zero =>
    intro idxs d hs hlt hgap
    have hd : d = idxs.length := by omega
    subst hd
    have hid : isIdentityIdxs idxs = true :=
      isRangeFrom_of_strictlyAsc_length hs (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hlt
        (by omega)
    have hunr : ∀ x : Expr md, unrebaseFvars idxs x = x := unrebaseFvars_of_isIdentityIdxs hid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e _; rw [hunr e, except_map_id_of_eq hunr]
    · intro e _; rw [hunr e, except_map_id_of_eq hunr]
    · intro e _; rw [hunr e, except_map_id_of_eq hunr]
    · intro e _; rw [hunr e, except_map_id_of_eq hunr]
    · intro a b _ _; rw [hunr a, hunr b]
    · intro e _; rw [hunr e, except_map_id_of_eq hunr]
  | succ gap ih =>
    intro idxs d hs hlt hgap
    let d₁ := idxs.length + gap
    have hd : d = d₁ + 1 := by omega
    subst hd
    let p := firstMissing 0 idxs
    have hpd : p ≤ d₁ := by
      have hle := firstMissing_le idxs 0
      omega
    have hnot : p ∉ idxs := firstMissing_not_mem hs (fun _ _ => Nat.zero_le _)
    let idxs' := idxs.map (unshiftIdx p)
    have hlen : idxs'.length = idxs.length := by simp only [idxs', List.length_map]
    obtain ⟨hs', hlt', hstep⟩ := shiftFrom_unrebaseFvars_step hs hlt hpd hnot
    obtain ⟨ihWC, ihW, ihI, ihIO, ihD, ihA⟩ := ih hs' hlt' (by rw [List.length_map])
    have hsc := shiftClaims (mode := mode) henv fuel
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e hw
      have hw' : WScoped idxs'.length e := hlen.symm ▸ hw
      have hwu : WScoped d₁ (unrebaseFvars idxs' e) := WScoped_unrebaseFvars hs' hlt' hw'
      rw [← hstep hw, hsc.whnfCore hpd hwu, ihWC hw', hlen]
      cases hres : whnfCore mode env fuel idxs.length e with
      | error _ => rfl
      | ok r =>
        exact congrArg Except.ok (hstep (whnfCore_WScoped henv fuel hres hw))
    · intro e hw
      have hw' : WScoped idxs'.length e := hlen.symm ▸ hw
      have hwu : WScoped d₁ (unrebaseFvars idxs' e) := WScoped_unrebaseFvars hs' hlt' hw'
      rw [← hstep hw, hsc.whnf hpd hwu, ihW hw', hlen]
      cases hres : whnf mode env fuel idxs.length e with
      | error _ => rfl
      | ok r =>
        exact congrArg Except.ok (hstep (whnf_WScoped henv fuel hres hw))
    · intro e hw
      have hw' : WScoped idxs'.length e := hlen.symm ▸ hw
      have hwu : WScoped d₁ (unrebaseFvars idxs' e) := WScoped_unrebaseFvars hs' hlt' hw'
      rw [← hstep hw, hsc.infer hpd hwu, ihI hw', hlen]
      cases hres : inferTypeCore mode env fuel idxs.length e with
      | error _ => rfl
      | ok r =>
        exact congrArg Except.ok (hstep (inferTypeCore_WScoped henv fuel hres hw))
    · intro e hw
      have hw' : WScoped idxs'.length e := hlen.symm ▸ hw
      have hwu : WScoped d₁ (unrebaseFvars idxs' e) := WScoped_unrebaseFvars hs' hlt' hw'
      rw [← hstep hw, hsc.inferIO hpd hwu, ihIO hw', hlen]
      cases hres : inferTypeIO mode env fuel idxs.length e with
      | error _ => rfl
      | ok r =>
        exact congrArg Except.ok (hstep (inferTypeIO_WScoped henv fuel hres hw))
    · intro a b hwa hwb
      have hwa' : WScoped idxs'.length a := hlen.symm ▸ hwa
      have hwb' : WScoped idxs'.length b := hlen.symm ▸ hwb
      have hwua : WScoped d₁ (unrebaseFvars idxs' a) := WScoped_unrebaseFvars hs' hlt' hwa'
      have hwub : WScoped d₁ (unrebaseFvars idxs' b) := WScoped_unrebaseFvars hs' hlt' hwb'
      rw [← hstep hwa, ← hstep hwb, hsc.defeq hpd hwua hwub, ihD hwa' hwb', hlen]
    · intro e hw
      have hw' : WScoped idxs'.length e := hlen.symm ▸ hw
      have hwu : WScoped d₁ (unrebaseFvars idxs' e) := WScoped_unrebaseFvars hs' hlt' hw'
      rw [← hstep hw, hsc.annotate hpd hwu, ihA hw', hlen]
      cases hres : annotateCore mode env fuel idxs.length e with
      | error _ => rfl
      | ok r =>
        exact congrArg Except.ok (hstep (annotateCore_WScoped fuel e hres hw))

/-! ### Closed-subterm `depth := 0` invariance (`CheckM`) -/

theorem whnfCore_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    whnfCore mode env fuel d e = whnfCore mode env fuel 0 e :=
  whnfCore_depth_inv henv fuel
    (WScoped.of_not_hasFvar hc).to_wscopedB (WScoped.of_not_hasFvar hc).to_wscopedB

theorem whnf_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    whnf mode env fuel d e = whnf mode env fuel 0 e :=
  whnf_depth_inv henv fuel
    (WScoped.of_not_hasFvar hc).to_wscopedB (WScoped.of_not_hasFvar hc).to_wscopedB

theorem inferTypeCore_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    inferTypeCore mode env fuel d e = inferTypeCore mode env fuel 0 e :=
  inferTypeCore_depth_inv henv fuel
    (WScoped.of_not_hasFvar hc).to_wscopedB (WScoped.of_not_hasFvar hc).to_wscopedB

theorem inferTypeIO_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    inferTypeIO mode env fuel d e = inferTypeIO mode env fuel 0 e :=
  inferTypeIO_depth_inv henv fuel
    (WScoped.of_not_hasFvar hc).to_wscopedB (WScoped.of_not_hasFvar hc).to_wscopedB

theorem isDefEqCore_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {a b : Expr md} (ha : hasFvar a = false) (hb : hasFvar b = false) :
    isDefEqCore mode env fuel d a b = isDefEqCore mode env fuel 0 a b :=
  isDefEqCore_depth_inv henv fuel
    (WScoped.of_not_hasFvar ha).to_wscopedB (WScoped.of_not_hasFvar hb).to_wscopedB
    (WScoped.of_not_hasFvar ha).to_wscopedB (WScoped.of_not_hasFvar hb).to_wscopedB

theorem annotateCore_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    annotateCore mode env fuel d e = annotateCore mode env fuel 0 e :=
  annotateCore_depth_inv henv fuel
    (WScoped.of_not_hasFvar hc).to_wscopedB (WScoped.of_not_hasFvar hc).to_wscopedB

/-! ### Open-term `unrebaseFvars` invariance (`CheckM`) -/

theorem whnfCore_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    whnfCore mode env fuel d (unrebaseFvars idxs e') =
      (whnfCore mode env fuel idxs.length e').map (unrebaseFvars idxs) :=
  (core_unrebase_aux henv fuel (d - idxs.length) hs hlt
    (by have := strictlyAsc_length_le hs hlt; omega)).1 hw

theorem whnf_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    whnf mode env fuel d (unrebaseFvars idxs e') =
      (whnf mode env fuel idxs.length e').map (unrebaseFvars idxs) :=
  (core_unrebase_aux henv fuel (d - idxs.length) hs hlt
    (by have := strictlyAsc_length_le hs hlt; omega)).2.1 hw

theorem inferTypeCore_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    inferTypeCore mode env fuel d (unrebaseFvars idxs e') =
      (inferTypeCore mode env fuel idxs.length e').map (unrebaseFvars idxs) :=
  (core_unrebase_aux henv fuel (d - idxs.length) hs hlt
    (by have := strictlyAsc_length_le hs hlt; omega)).2.2.1 hw

theorem inferTypeIO_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    inferTypeIO mode env fuel d (unrebaseFvars idxs e') =
      (inferTypeIO mode env fuel idxs.length e').map (unrebaseFvars idxs) :=
  (core_unrebase_aux henv fuel (d - idxs.length) hs hlt
    (by have := strictlyAsc_length_le hs hlt; omega)).2.2.2.1 hw

theorem isDefEqCore_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {a' b' : Expr md} (hwa : WScoped idxs.length a') (hwb : WScoped idxs.length b') :
    isDefEqCore mode env fuel d (unrebaseFvars idxs a') (unrebaseFvars idxs b') =
      isDefEqCore mode env fuel idxs.length a' b' :=
  (core_unrebase_aux henv fuel (d - idxs.length) hs hlt
    (by have := strictlyAsc_length_le hs hlt; omega)).2.2.2.2.1 hwa hwb

theorem annotateCore_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    annotateCore mode env fuel d (unrebaseFvars idxs e') =
      (annotateCore mode env fuel idxs.length e').map (unrebaseFvars idxs) :=
  (core_unrebase_aux henv fuel (d - idxs.length) hs hlt
    (by have := strictlyAsc_length_le hs hlt; omega)).2.2.2.2.2 hw

/-! ### Open-term `rebaseFvars` soundness (`CheckM`) -/

theorem whnfCore_rebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e : Expr md} (hw : WScoped d e) (hin : FvarsIn idxs e) :
    whnfCore mode env fuel d e =
      (whnfCore mode env fuel idxs.length (rebaseFvars idxs e)).map (unrebaseFvars idxs) := by
  have h := whnfCore_unrebase (mode := mode) henv fuel hs hlt (WScoped_rebaseFvars hs hw hin)
  rwa [unrebaseFvars_rebaseFvars hin] at h

theorem whnf_rebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e : Expr md} (hw : WScoped d e) (hin : FvarsIn idxs e) :
    whnf mode env fuel d e =
      (whnf mode env fuel idxs.length (rebaseFvars idxs e)).map (unrebaseFvars idxs) := by
  have h := whnf_unrebase (mode := mode) henv fuel hs hlt (WScoped_rebaseFvars hs hw hin)
  rwa [unrebaseFvars_rebaseFvars hin] at h

theorem inferTypeCore_rebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e : Expr md} (hw : WScoped d e) (hin : FvarsIn idxs e) :
    inferTypeCore mode env fuel d e =
      (inferTypeCore mode env fuel idxs.length (rebaseFvars idxs e)).map (unrebaseFvars idxs) := by
  have h := inferTypeCore_unrebase (mode := mode) henv fuel hs hlt (WScoped_rebaseFvars hs hw hin)
  rwa [unrebaseFvars_rebaseFvars hin] at h

theorem inferTypeIO_rebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e : Expr md} (hw : WScoped d e) (hin : FvarsIn idxs e) :
    inferTypeIO mode env fuel d e =
      (inferTypeIO mode env fuel idxs.length (rebaseFvars idxs e)).map (unrebaseFvars idxs) := by
  have h := inferTypeIO_unrebase (mode := mode) henv fuel hs hlt (WScoped_rebaseFvars hs hw hin)
  rwa [unrebaseFvars_rebaseFvars hin] at h

theorem isDefEqCore_rebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {a b : Expr md} (hwa : WScoped d a) (hwb : WScoped d b)
    (hina : FvarsIn idxs a) (hinb : FvarsIn idxs b) :
    isDefEqCore mode env fuel d a b =
      isDefEqCore mode env fuel idxs.length (rebaseFvars idxs a) (rebaseFvars idxs b) := by
  have h := isDefEqCore_unrebase (mode := mode) henv fuel hs hlt
    (WScoped_rebaseFvars hs hwa hina) (WScoped_rebaseFvars hs hwb hinb)
  rwa [unrebaseFvars_rebaseFvars hina, unrebaseFvars_rebaseFvars hinb] at h

theorem annotateCore_rebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e : Expr md} (hw : WScoped d e) (hin : FvarsIn idxs e) :
    annotateCore mode env fuel d e =
      (annotateCore mode env fuel idxs.length (rebaseFvars idxs e)).map (unrebaseFvars idxs) := by
  have h := annotateCore_unrebase (mode := mode) henv fuel hs hlt (WScoped_rebaseFvars hs hw hin)
  rwa [unrebaseFvars_rebaseFvars hin] at h

/-! ### Single-call `rebaseOne` / `rebasePair` soundness (`CheckM`) -/

theorem whnfCore_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    whnfCore mode env fuel d e =
      (whnfCore mode env fuel d' e').map (unrebaseResult idxs) := by
  have hsp := rebaseOne_spec hw
  rw [hr] at hsp
  dsimp only at hsp
  obtain ⟨he', -, hd', hs, hin, hlt, -, -⟩ := hsp
  subst hd'; subst he'
  rw [whnfCore_rebase henv fuel hs hlt hw hin]
  congr 1; funext x; exact (unrebaseResult_eq idxs x).symm

theorem whnf_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    whnf mode env fuel d e =
      (whnf mode env fuel d' e').map (unrebaseResult idxs) := by
  have hsp := rebaseOne_spec hw
  rw [hr] at hsp
  dsimp only at hsp
  obtain ⟨he', -, hd', hs, hin, hlt, -, -⟩ := hsp
  subst hd'; subst he'
  rw [whnf_rebase henv fuel hs hlt hw hin]
  congr 1; funext x; exact (unrebaseResult_eq idxs x).symm

theorem inferTypeCore_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    inferTypeCore mode env fuel d e =
      (inferTypeCore mode env fuel d' e').map (unrebaseResult idxs) := by
  have hsp := rebaseOne_spec hw
  rw [hr] at hsp
  dsimp only at hsp
  obtain ⟨he', -, hd', hs, hin, hlt, -, -⟩ := hsp
  subst hd'; subst he'
  rw [inferTypeCore_rebase henv fuel hs hlt hw hin]
  congr 1; funext x; exact (unrebaseResult_eq idxs x).symm

theorem inferTypeIO_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    inferTypeIO mode env fuel d e =
      (inferTypeIO mode env fuel d' e').map (unrebaseResult idxs) := by
  have hsp := rebaseOne_spec hw
  rw [hr] at hsp
  dsimp only at hsp
  obtain ⟨he', -, hd', hs, hin, hlt, -, -⟩ := hsp
  subst hd'; subst he'
  rw [inferTypeIO_rebase henv fuel hs hlt hw hin]
  congr 1; funext x; exact (unrebaseResult_eq idxs x).symm

theorem annotateCore_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    annotateCore mode env fuel d e =
      (annotateCore mode env fuel d' e').map (unrebaseResult idxs) := by
  have hsp := rebaseOne_spec hw
  rw [hr] at hsp
  dsimp only at hsp
  obtain ⟨he', -, hd', hs, hin, hlt, -, -⟩ := hsp
  subst hd'; subst he'
  rw [annotateCore_rebase henv fuel hs hlt hw hin]
  congr 1; funext x; exact (unrebaseResult_eq idxs x).symm

theorem isDefEqCore_rebasePair {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {a b a' b' : Expr md} {idxs : List Nat} {d' : Nat}
    (hwa : WScoped d a) (hwb : WScoped d b)
    (hr : rebasePair a b d = (a', b', idxs, d')) :
    isDefEqCore mode env fuel d a b = isDefEqCore mode env fuel d' a' b' := by
  have hsp := rebasePair_spec hwa hwb
  rw [hr] at hsp
  dsimp only at hsp
  obtain ⟨ha', hb', -, hd', hs, hina, hinb, hlt, -, -, -, -⟩ := hsp
  subst hd'; subst ha'; subst hb'
  exact isDefEqCore_rebase henv fuel hs hlt hwa hwb hina hinb

/-! ## Kernel α-renaming / rebasing invariance (`SilentM`) -/

private theorem toSilent_except_map {α β : Type} (f : α → β) :
    ∀ (x : CheckM md α), toSilent (x.map f) = f <$> toSilent x
  | .error _ => rfl
  | .ok _ => rfl

private theorem silent_map_id_of_eq {α : Type} {f : α → α} (hf : ∀ a, f a = a) :
    ∀ (x : SilentM md α), f <$> x = x
  | .error _ => rfl
  | .ok a => congrArg SilentM.ok (hf a)

private theorem silent_bind_rel {α α' β β' : Type} {x : SilentM md α} {x' : SilentM md α'}
    {g : α → SilentM md β} {g' : α' → SilentM md β'} (σx : α → α') (σ : β → β')
    (hx : x' = σx <$> x)
    (hg : ∀ a, x = .ok a → g' (σx a) = σ <$> g a) :
    (x' >>= g') = (σ <$> (x >>= g)) := by
  subst hx
  cases x with
  | error _ => rfl
  | ok a => exact hg a rfl

private theorem silent_bind_rel_eq {α β β' : Type} {x x' : SilentM md α}
    {g : α → SilentM md β} {g' : α → SilentM md β'} (σ : β → β')
    (hx : x' = x)
    (hg : ∀ a, x = .ok a → g' a = σ <$> g a) :
    (x' >>= g') = (σ <$> (x >>= g)) := by
  subst hx
  cases x' with
  | error _ => rfl
  | ok a => exact hg a rfl

private theorem toSilent_inferIO (mode : CheckMode) (env : Env md) (F d : Nat) (e : Expr md) :
    toSilent (inferTypeIO mode env F d e) = (coreKnotSilent mode env false F).inferIO d e :=
  (coreKnotSilent_rel mode env F).2.2.2.2.2 d e

private theorem ensureSort_shift_check {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {p d : Nat} (hpd : p ≤ d) {e : Expr md} (hw : WScoped d e) :
    ensureSortCore mode env fuel (d + 1) (Expr.shiftFrom p e) =
      ensureSortCore mode env fuel d e := by
  unfold ensureSortCore ensureSort
  have h := (shiftClaims (mode := mode) henv fuel).whnf hpd hw
  change (whnf mode env fuel (d + 1) (Expr.shiftFrom p e) >>= _) =
    (whnf mode env fuel d e >>= _)
  rw [h]
  cases whnf mode env fuel d e with
  | error _ => rfl
  | ok w =>
    cases w <;> try rfl
    case fvar idx ty =>
      simp only [Except.map, Expr.shiftFrom]
      split <;> rfl

/-- `annotateSilent` preserves `WScoped d` for any `preAnnotated : Bool`. -/
theorem annotateSilent_WScoped {env : Env md} (preAnnotated : Bool) :
    ∀ (fuel : Nat) {d : Nat} {e e' : Expr md},
      annotateSilent mode env preAnnotated fuel d e = .ok e' → WScoped d e → WScoped d e'
  | 0, _, _, _, h, _ => nomatch h
  | fuel + 1, d, e, e', h, hw => by
    cases e with
    | bvar i =>
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.pure_eq, SilentM.ok.injEq] at h
      exact h ▸ hw
    | fvar idx ty =>
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent] at h
      by_cases hlt : idx < d
      · simp only [hlt, ↓reduceIte, SilentM.pure_eq, SilentM.ok.injEq] at h
        exact h ▸ hw
      · simp only [hlt, ↓reduceIte] at h; exact nomatch h
    | sort u =>
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.pure_eq, SilentM.ok.injEq] at h
      exact h ▸ hw
    | const n us =>
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.pure_eq, SilentM.ok.injEq] at h
      exact h ▸ hw
    | lit l =>
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent] at h
      cases l with
      | natVal nv =>
        dsimp only at h
        split at h
        · simp only [SilentM.pure_eq, SilentM.ok.injEq] at h
          exact h ▸ hw
        · exact nomatch h
      | strVal sv =>
        dsimp only at h
        split at h
        · simp only [SilentM.pure_eq, SilentM.ok.injEq] at h
          exact h ▸ hw
        · exact nomatch h
    | app f a =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.bind_eq, SilentM.bind] at h
      cases hf : (coreKnotSilent mode env preAnnotated fuel).annotate d f with
      | error _ => rw [hf] at h; exact nomatch h
      | ok f' =>
        rw [hf] at h; dsimp only at h
        cases ha : (coreKnotSilent mode env preAnnotated fuel).annotate d a with
        | error _ => rw [ha] at h; exact nomatch h
        | ok a' =>
          rw [ha] at h; dsimp only at h
          simp only [SilentM.pure_eq, SilentM.ok.injEq] at h
          subst h
          simp only [WScoped]
          exact ⟨annotateSilent_WScoped preAnnotated fuel hf hw.1,
                 annotateSilent_WScoped preAnnotated fuel ha hw.2⟩
    | forallE ty body mb =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.bind_eq, SilentM.bind] at h
      cases hty : (coreKnotSilent mode env preAnnotated fuel).annotate d ty with
      | error _ => rw [hty] at h; exact nomatch h
      | ok ty' =>
        rw [hty] at h; dsimp only at h
        have hwty' := annotateSilent_WScoped preAnnotated fuel hty hw.1
        cases hb : (coreKnotSilent mode env preAnnotated fuel).annotate (d + 1)
            (body.instantiate1 (.fvar d ty')) with
        | error _ => rw [hb] at h; exact nomatch h
        | ok body' =>
          rw [hb] at h; dsimp only at h
          have hwbody' := annotateSilent_WScoped preAnnotated fuel hb (hwty'.instantiate1 0 hw.2)
          split at h
          · simp only [SilentM.pure_eq, SilentM.ok.injEq] at h
            subst h
            simp only [WScoped]
            exact ⟨hwty', WScoped.abstract1 0 hwbody'⟩
          · cases hpw : annotPwPi (coreKnotSilent mode env preAnnotated fuel) env (d + 1) body' with
            | error _ => rw [hpw] at h; exact nomatch h
            | ok pw =>
              rw [hpw] at h; dsimp only at h
              simp only [SilentM.pure_eq, SilentM.ok.injEq] at h
              subst h
              simp only [WScoped]
              exact ⟨hwty', WScoped.abstract1 0 hwbody'⟩
    | lam ty body mb =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.bind_eq, SilentM.bind] at h
      cases hty : (coreKnotSilent mode env preAnnotated fuel).annotate d ty with
      | error _ => rw [hty] at h; exact nomatch h
      | ok ty' =>
        rw [hty] at h; dsimp only at h
        have hwty' := annotateSilent_WScoped preAnnotated fuel hty hw.1
        cases hb : (coreKnotSilent mode env preAnnotated fuel).annotate (d + 1)
            (body.instantiate1 (.fvar d ty')) with
        | error _ => rw [hb] at h; exact nomatch h
        | ok body' =>
          rw [hb] at h; dsimp only at h
          have hwbody' := annotateSilent_WScoped preAnnotated fuel hb (hwty'.instantiate1 0 hw.2)
          split at h
          · simp only [SilentM.pure_eq, SilentM.ok.injEq] at h
            subst h
            simp only [WScoped]
            exact ⟨hwty', WScoped.abstract1 0 hwbody'⟩
          · cases hpw : annotPwLam (coreKnotSilent mode env preAnnotated fuel) env (d + 1) body' with
            | error _ => rw [hpw] at h; exact nomatch h
            | ok pw =>
              rw [hpw] at h; dsimp only at h
              simp only [SilentM.pure_eq, SilentM.ok.injEq] at h
              subst h
              simp only [WScoped]
              exact ⟨hwty', WScoped.abstract1 0 hwbody'⟩
    | letE ty v b _ =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.bind_eq, SilentM.bind] at h
      cases hty : (coreKnotSilent mode env preAnnotated fuel).annotate d ty with
      | error _ => rw [hty] at h; exact nomatch h
      | ok ty' =>
        rw [hty] at h; dsimp only at h
        cases hity : (coreKnotSilent mode env preAnnotated fuel).infer d ty' with
        | error _ => rw [hity] at h; exact nomatch h
        | ok sty =>
          rw [hity] at h; dsimp only at h
          cases hsort : ensureSort (coreKnotSilent mode env preAnnotated fuel) env d sty with
          | error _ => rw [hsort] at h; exact nomatch h
          | ok _ =>
            rw [hsort] at h; dsimp only at h
            cases hv : (coreKnotSilent mode env preAnnotated fuel).annotate d v with
            | error _ => rw [hv] at h; exact nomatch h
            | ok v' =>
              rw [hv] at h; dsimp only at h
              cases hiv : (coreKnotSilent mode env preAnnotated fuel).infer d v' with
              | error _ => rw [hiv] at h; exact nomatch h
              | ok tv =>
                rw [hiv] at h; dsimp only at h
                cases hde : (coreKnotSilent mode env preAnnotated fuel).defeq d tv ty' with
                | error _ => rw [hde] at h; exact nomatch h
                | ok bde =>
                  rw [hde] at h; dsimp only at h
                  cases bde with
                  | false => exact nomatch h
                  | true =>
                    simp only [↓reduceIte] at h
                    exact annotateSilent_WScoped preAnnotated fuel h
                      (WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
    | proj sn i pe =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent,
        SilentM.bind_eq, SilentM.bind] at h
      cases hpe : (coreKnotSilent mode env preAnnotated fuel).annotate d pe with
      | error _ => rw [hpe] at h; exact nomatch h
      | ok pe' =>
        rw [hpe] at h; dsimp only at h
        cases hinf : (coreKnotSilent mode env preAnnotated fuel).inferIO d pe' with
        | error _ => rw [hinf] at h; exact nomatch h
        | ok tpe =>
          rw [hinf] at h; dsimp only at h
          cases hwh : (coreKnotSilent mode env preAnnotated fuel).whnf d tpe with
          | error _ => rw [hwh] at h; exact nomatch h
          | ok te =>
            rw [hwh] at h; dsimp only at h
            cases hfn : te.getAppFn with
            | const T us =>
              rw [hfn] at h; dsimp only at h
              cases hfp : env.findProj? T i with
              | none => rw [hfp] at h; exact nomatch h
              | some entry =>
                rw [hfp] at h; dsimp only at h
                by_cases hT : T = sn
                · simp only [hT, ↓reduceIte] at h
                  by_cases hlen : te.getAppArgsFast.length = entry.numParams
                  · simp only [hlen, ↓reduceIte, SilentM.pure_eq, SilentM.ok.injEq] at h
                    subst h
                    simp only [WScoped]
                    exact annotateSilent_WScoped preAnnotated fuel hpe hw
                  · simp only [hlen, ↓reduceIte] at h; exact nomatch h
                · simp only [hT, ↓reduceIte] at h; exact nomatch h
            | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ =>
              rw [hfn] at h; exact nomatch h

private theorem annotateSilent_true_shift {env : Env md} (henv : EnvWF env) :
    ∀ (fuel : Nat) {p d : Nat}, p ≤ d → ∀ {e : Expr md}, WScoped d e →
      annotateSilent mode env true fuel (d + 1) (Expr.shiftFrom p e) =
        Expr.shiftFrom p <$> annotateSilent mode env true fuel d e
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, p, d, hpd, e, hw => by
    cases e with
    | bvar i => rfl
    | sort u => rfl
    | const n us => rfl
    | lit l =>
      cases l with
      | natVal nv =>
        simp only [annotateSilent, coreKnotSilent, annotateBodySilent, Expr.shiftFrom]
        cases natLitSupported env with
        | true => simp only [↓reduceIte, SilentM.pure_eq, SilentM.map_ok, Expr.shiftFrom]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, SilentM.map_error]
      | strVal sv =>
        simp only [annotateSilent, coreKnotSilent, annotateBodySilent, Expr.shiftFrom]
        cases strLitSupported env with
        | true => simp only [↓reduceIte, SilentM.pure_eq, SilentM.map_ok, Expr.shiftFrom]
        | false => simp only [Bool.false_eq_true, ↓reduceIte, SilentM.map_error]
    | fvar idx ty =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent]
      by_cases hp : p ≤ idx
      · simp only [Expr.shiftFrom, ge_iff_le, if_pos hp,
          show idx + 1 < d + 1 by omega, hw.1, ↓reduceIte,
          SilentM.pure_eq, SilentM.map_ok]
      · simp only [Expr.shiftFrom, ge_iff_le, if_neg hp,
          show idx < d + 1 by omega, hw.1, ↓reduceIte,
          SilentM.pure_eq, SilentM.map_ok]
    | app f a =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent, Expr.shiftFrom]
      refine silent_bind_rel _ _ (annotateSilent_true_shift henv fuel hpd hw.1) ?_
      intro f' _
      refine silent_bind_rel _ _ (annotateSilent_true_shift henv fuel hpd hw.2) ?_
      intro a' _
      rfl
    | forallE ty body mb =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent, Expr.shiftFrom,
        Bool.true_or, ↓reduceIte, SilentM.pure_eq, SilentM.ok_bind]
      refine silent_bind_rel _ _ (annotateSilent_true_shift henv fuel hpd hw.1) ?_
      intro ty' hty'
      have hwty' : WScoped d ty' := annotateSilent_WScoped true fuel hty' hw.1
      have hopen : WScoped (d + 1) (body.instantiate1 (.fvar d ty')) :=
        hwty'.instantiate1 0 hw.2
      have hbody := annotateSilent_true_shift henv fuel (p := p) (d := d + 1) (by omega) hopen
      rw [shiftFrom_instantiate1 hpd] at hbody
      refine silent_bind_rel _ _ hbody ?_
      intro body' _
      simp only [SilentM.map_ok, Expr.shiftFrom, shiftFrom_abstract1 hpd]
    | lam ty body mb =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent, Expr.shiftFrom,
        Bool.true_or, ↓reduceIte, SilentM.pure_eq, SilentM.ok_bind]
      refine silent_bind_rel _ _ (annotateSilent_true_shift henv fuel hpd hw.1) ?_
      intro ty' hty'
      have hwty' : WScoped d ty' := annotateSilent_WScoped true fuel hty' hw.1
      have hopen : WScoped (d + 1) (body.instantiate1 (.fvar d ty')) :=
        hwty'.instantiate1 0 hw.2
      have hbody := annotateSilent_true_shift henv fuel (p := p) (d := d + 1) (by omega) hopen
      rw [shiftFrom_instantiate1 hpd] at hbody
      refine silent_bind_rel _ _ hbody ?_
      intro body' _
      simp only [SilentM.map_ok, Expr.shiftFrom, shiftFrom_abstract1 hpd]
    | letE ty v b lmeta =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent, Expr.shiftFrom]
      have hsc := shiftClaims (mode := mode) henv fuel
      refine silent_bind_rel _ _ (annotateSilent_true_shift henv fuel hpd hw.1) ?_
      intro ty' hty'
      have hwty' : WScoped d ty' := annotateSilent_WScoped true fuel hty' hw.1
      have hinf1 : (coreKnotSilent mode env true fuel).infer (d + 1) (Expr.shiftFrom p ty') =
          Expr.shiftFrom p <$> (coreKnotSilent mode env true fuel).infer d ty' := by
        rw [coreKnotSilent_infer_indep, coreKnotSilent_infer_indep]
        change inferTypeSilent mode env fuel (d + 1) (Expr.shiftFrom p ty') =
          Expr.shiftFrom p <$> inferTypeSilent mode env fuel d ty'
        rw [← toSilent_inferType, ← toSilent_inferType, hsc.infer hpd hwty', toSilent_except_map]
      refine silent_bind_rel _ _ hinf1 ?_
      intro sty hsty
      have hstyC : inferTypeCore mode env fuel d ty' = .ok sty := by
        rw [coreKnotSilent_infer_indep] at hsty
        change inferTypeSilent mode env fuel d ty' = .ok sty at hsty
        rw [← toSilent_inferType] at hsty
        exact toSilent_eq_ok hsty
      have hwsty : WScoped d sty := inferTypeCore_WScoped henv fuel hstyC hwty'
      have hsort : ensureSort (coreKnotSilent mode env true fuel) env (d + 1) (Expr.shiftFrom p sty) =
          ensureSort (coreKnotSilent mode env true fuel) env d sty := by
        simp only [ensureSort, coreKnotSilent_whnf_indep]
        change ensureSortSilent mode env fuel (d + 1) (Expr.shiftFrom p sty) =
          ensureSortSilent mode env fuel d sty
        rw [← toSilent_ensureSort, ← toSilent_ensureSort, ensureSort_shift_check henv fuel hpd hwsty]
      refine silent_bind_rel_eq _ hsort ?_
      intro _ _
      refine silent_bind_rel _ _ (annotateSilent_true_shift henv fuel hpd hw.2.1) ?_
      intro v' hv'
      have hwv' : WScoped d v' := annotateSilent_WScoped true fuel hv' hw.2.1
      have hinf2 : (coreKnotSilent mode env true fuel).infer (d + 1) (Expr.shiftFrom p v') =
          Expr.shiftFrom p <$> (coreKnotSilent mode env true fuel).infer d v' := by
        rw [coreKnotSilent_infer_indep, coreKnotSilent_infer_indep]
        change inferTypeSilent mode env fuel (d + 1) (Expr.shiftFrom p v') =
          Expr.shiftFrom p <$> inferTypeSilent mode env fuel d v'
        rw [← toSilent_inferType, ← toSilent_inferType, hsc.infer hpd hwv', toSilent_except_map]
      refine silent_bind_rel _ _ hinf2 ?_
      intro tv htv
      have htvC : inferTypeCore mode env fuel d v' = .ok tv := by
        rw [coreKnotSilent_infer_indep] at htv
        change inferTypeSilent mode env fuel d v' = .ok tv at htv
        rw [← toSilent_inferType] at htv
        exact toSilent_eq_ok htv
      have hwtv : WScoped d tv := inferTypeCore_WScoped henv fuel htvC hwv'
      have hdeq : (coreKnotSilent mode env true fuel).defeq (d + 1)
            (Expr.shiftFrom p tv) (Expr.shiftFrom p ty') =
          (coreKnotSilent mode env true fuel).defeq d tv ty' := by
        rw [coreKnotSilent_defeq_indep, coreKnotSilent_defeq_indep]
        change isDefEqSilent mode env fuel (d + 1) (Expr.shiftFrom p tv) (Expr.shiftFrom p ty') =
          isDefEqSilent mode env fuel d tv ty'
        rw [← toSilent_isDefEq, ← toSilent_isDefEq, hsc.defeq hpd hwtv hwty']
      refine silent_bind_rel_eq _ hdeq ?_
      intro bde _
      cases bde with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; rfl
      | true =>
        simp only [↓reduceIte]
        have hbody := annotateSilent_true_shift henv fuel hpd
          (WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
        rwa [shiftFrom_instantiate1_gen] at hbody
    | proj sn i pe =>
      simp only [WScoped] at hw
      simp only [annotateSilent, coreKnotSilent, annotateBodySilent, Expr.shiftFrom]
      have hsc := shiftClaims (mode := mode) henv fuel
      refine silent_bind_rel _ _ (annotateSilent_true_shift henv fuel hpd hw) ?_
      intro pe' hpe'
      have hwpe' : WScoped d pe' := annotateSilent_WScoped true fuel hpe' hw
      have hinf : (coreKnotSilent mode env true fuel).inferIO (d + 1) (Expr.shiftFrom p pe') =
          Expr.shiftFrom p <$> (coreKnotSilent mode env true fuel).inferIO d pe' := by
        rw [coreKnotSilent_inferIO_indep, coreKnotSilent_inferIO_indep,
          ← toSilent_inferIO, ← toSilent_inferIO, hsc.inferIO hpd hwpe', toSilent_except_map]
      refine silent_bind_rel _ _ hinf ?_
      intro tpe htpe
      have htpeC : inferTypeIO mode env fuel d pe' = .ok tpe := by
        rw [coreKnotSilent_inferIO_indep, ← toSilent_inferIO] at htpe
        exact toSilent_eq_ok htpe
      have hwtpe : WScoped d tpe := inferTypeIO_WScoped henv fuel htpeC hwpe'
      have hwh : (coreKnotSilent mode env true fuel).whnf (d + 1) (Expr.shiftFrom p tpe) =
          Expr.shiftFrom p <$> (coreKnotSilent mode env true fuel).whnf d tpe := by
        rw [coreKnotSilent_whnf_indep, coreKnotSilent_whnf_indep]
        change whnfSilent mode env fuel (d + 1) (Expr.shiftFrom p tpe) =
          Expr.shiftFrom p <$> whnfSilent mode env fuel d tpe
        rw [← toSilent_whnf, ← toSilent_whnf, hsc.whnf hpd hwtpe, toSilent_except_map]
      refine silent_bind_rel _ _ hwh ?_
      intro te _
      rw [getAppFn_shiftFrom]
      cases hfn : te.getAppFn with
      | const T us =>
        simp only [Expr.shiftFrom]
        cases env.findProj? T i with
        | none => rfl
        | some entry =>
          dsimp only
          by_cases hT : T = sn
          · simp only [hT, ↓reduceIte, Expr.getAppArgsFast_eq, getAppArgs_shiftFrom, List.length_map]
            by_cases hlen : te.getAppArgs.length = entry.numParams
            · simp only [hlen, ↓reduceIte]; rfl
            · simp only [hlen, ↓reduceIte]; rfl
          · simp only [hT, ↓reduceIte]; rfl
      | fvar idx ty =>
        by_cases hp : p ≤ idx
        · simp only [Expr.shiftFrom, ge_iff_le, if_pos hp]; rfl
        · simp only [Expr.shiftFrom, ge_iff_le, if_neg hp]; rfl
      | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rfl

private theorem annotateSilent_true_unrebase_aux {env : Env md} (henv : EnvWF env) (fuel : Nat) :
    ∀ (gap : Nat) {idxs : List Nat} {d : Nat},
      StrictlyAsc idxs → (∀ x ∈ idxs, x < d) → d = idxs.length + gap →
      ∀ {e : Expr md}, WScoped idxs.length e →
        annotateSilent mode env true fuel d (unrebaseFvars idxs e) =
          unrebaseFvars idxs <$> annotateSilent mode env true fuel idxs.length e := by
  intro gap
  induction gap with
  | zero =>
    intro idxs d hs hlt hgap e _
    have hd : d = idxs.length := by omega
    subst hd
    have hid : isIdentityIdxs idxs = true :=
      isRangeFrom_of_strictlyAsc_length hs (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hlt
        (by omega)
    have hunr : ∀ x : Expr md, unrebaseFvars idxs x = x := unrebaseFvars_of_isIdentityIdxs hid
    rw [hunr e, silent_map_id_of_eq hunr]
  | succ gap ih =>
    intro idxs d hs hlt hgap e hw
    let d₁ := idxs.length + gap
    have hd : d = d₁ + 1 := by omega
    subst hd
    let p := firstMissing 0 idxs
    have hpd : p ≤ d₁ := by
      have hle := firstMissing_le idxs 0
      omega
    have hnot : p ∉ idxs := firstMissing_not_mem hs (fun _ _ => Nat.zero_le _)
    let idxs' := idxs.map (unshiftIdx p)
    have hlen : idxs'.length = idxs.length := by simp only [idxs', List.length_map]
    obtain ⟨hs', hlt', hstep⟩ := shiftFrom_unrebaseFvars_step hs hlt hpd hnot
    have hw' : WScoped idxs'.length e := hlen.symm ▸ hw
    have hwu : WScoped d₁ (unrebaseFvars idxs' e) := WScoped_unrebaseFvars hs' hlt' hw'
    rw [← hstep hw, annotateSilent_true_shift henv fuel hpd hwu,
      ih hs' hlt' (by rw [List.length_map]) hw', hlen]
    cases hres : annotateSilent mode env true fuel idxs.length e with
    | error _ => rfl
    | ok r =>
      exact congrArg SilentM.ok (hstep (annotateSilent_WScoped true fuel hres hw))

/-! ### Closed-subterm `depth := 0` invariance (`SilentM`) -/

theorem whnfCoreSilent_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    whnfCoreSilent mode env fuel d e = whnfCoreSilent mode env fuel 0 e := by
  rw [← toSilent_whnfCore, ← toSilent_whnfCore, whnfCore_closed_depth_zero henv fuel d hc]

theorem whnfSilent_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    whnfSilent mode env fuel d e = whnfSilent mode env fuel 0 e := by
  rw [← toSilent_whnf, ← toSilent_whnf, whnf_closed_depth_zero henv fuel d hc]

theorem inferTypeSilent_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {e : Expr md} (hc : hasFvar e = false) :
    inferTypeSilent mode env fuel d e = inferTypeSilent mode env fuel 0 e := by
  rw [← toSilent_inferType, ← toSilent_inferType, inferTypeCore_closed_depth_zero henv fuel d hc]

theorem inferIOSilent_closed_depth_zero {env : Env md} (henv : EnvWF env)
    (preAnnotated : Bool) (fuel d : Nat) {e : Expr md} (hc : hasFvar e = false) :
    (coreKnotSilent mode env preAnnotated fuel).inferIO d e =
      (coreKnotSilent mode env preAnnotated fuel).inferIO 0 e := by
  rw [coreKnotSilent_inferIO_indep, coreKnotSilent_inferIO_indep,
    ← toSilent_inferIO, ← toSilent_inferIO, inferTypeIO_closed_depth_zero henv fuel d hc]

theorem isDefEqSilent_closed_depth_zero {env : Env md} (henv : EnvWF env) (fuel d : Nat)
    {a b : Expr md} (ha : hasFvar a = false) (hb : hasFvar b = false) :
    isDefEqSilent mode env fuel d a b = isDefEqSilent mode env fuel 0 a b := by
  rw [← toSilent_isDefEq, ← toSilent_isDefEq, isDefEqCore_closed_depth_zero henv fuel d ha hb]

theorem annotateSilent_closed_depth_zero {env : Env md} (henv : EnvWF env)
    (preAnnotated : Bool) (fuel d : Nat) {e : Expr md} (hc : hasFvar e = false) :
    annotateSilent mode env preAnnotated fuel d e =
      annotateSilent mode env preAnnotated fuel 0 e := by
  cases preAnnotated with
  | false =>
    rw [← toSilent_annotate_false, ← toSilent_annotate_false,
      annotateCore_closed_depth_zero henv fuel d hc]
  | true =>
    have h := annotateSilent_true_unrebase_aux (mode := mode) henv fuel d (idxs := []) (d := d)
      trivial (fun _ h => nomatch h) (by simp) (WScoped.of_not_hasFvar hc)
    rw [unrebaseFvars_of_isIdentityIdxs (idxs := []) rfl,
      silent_map_id_of_eq (unrebaseFvars_of_isIdentityIdxs (idxs := []) rfl)] at h
    exact h

/-! ### Open-term `unrebaseFvars` invariance (`SilentM`) -/

theorem whnfCoreSilent_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    whnfCoreSilent mode env fuel d (unrebaseFvars idxs e') =
      unrebaseFvars idxs <$> whnfCoreSilent mode env fuel idxs.length e' := by
  rw [← toSilent_whnfCore, ← toSilent_whnfCore, whnfCore_unrebase henv fuel hs hlt hw,
    toSilent_except_map]

theorem whnfSilent_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    whnfSilent mode env fuel d (unrebaseFvars idxs e') =
      unrebaseFvars idxs <$> whnfSilent mode env fuel idxs.length e' := by
  rw [← toSilent_whnf, ← toSilent_whnf, whnf_unrebase henv fuel hs hlt hw, toSilent_except_map]

theorem inferTypeSilent_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    inferTypeSilent mode env fuel d (unrebaseFvars idxs e') =
      unrebaseFvars idxs <$> inferTypeSilent mode env fuel idxs.length e' := by
  rw [← toSilent_inferType, ← toSilent_inferType, inferTypeCore_unrebase henv fuel hs hlt hw,
    toSilent_except_map]

theorem inferIOSilent_unrebase {env : Env md} (henv : EnvWF env)
    (preAnnotated : Bool) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    (coreKnotSilent mode env preAnnotated fuel).inferIO d (unrebaseFvars idxs e') =
      unrebaseFvars idxs <$>
        (coreKnotSilent mode env preAnnotated fuel).inferIO idxs.length e' := by
  rw [coreKnotSilent_inferIO_indep, coreKnotSilent_inferIO_indep,
    ← toSilent_inferIO, ← toSilent_inferIO, inferTypeIO_unrebase henv fuel hs hlt hw,
    toSilent_except_map]

theorem isDefEqSilent_unrebase {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {a' b' : Expr md} (hwa : WScoped idxs.length a') (hwb : WScoped idxs.length b') :
    isDefEqSilent mode env fuel d (unrebaseFvars idxs a') (unrebaseFvars idxs b') =
      isDefEqSilent mode env fuel idxs.length a' b' := by
  rw [← toSilent_isDefEq, ← toSilent_isDefEq, isDefEqCore_unrebase henv fuel hs hlt hwa hwb]

theorem annotateSilent_unrebase {env : Env md} (henv : EnvWF env)
    (preAnnotated : Bool) (fuel : Nat)
    {idxs : List Nat} {d : Nat} (hs : StrictlyAsc idxs) (hlt : ∀ i ∈ idxs, i < d)
    {e' : Expr md} (hw : WScoped idxs.length e') :
    annotateSilent mode env preAnnotated fuel d (unrebaseFvars idxs e') =
      unrebaseFvars idxs <$> annotateSilent mode env preAnnotated fuel idxs.length e' := by
  cases preAnnotated with
  | false =>
    rw [← toSilent_annotate_false, ← toSilent_annotate_false,
      annotateCore_unrebase henv fuel hs hlt hw, toSilent_except_map]
  | true =>
    exact annotateSilent_true_unrebase_aux henv fuel (d - idxs.length) hs hlt
      (by have := strictlyAsc_length_le hs hlt; omega) hw

/-! ### Single-call `rebaseOne` / `rebasePair` soundness (`SilentM`) -/

theorem whnfCoreSilent_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    whnfCoreSilent mode env fuel d e =
      unrebaseResult idxs <$> whnfCoreSilent mode env fuel d' e' := by
  rw [← toSilent_whnfCore, ← toSilent_whnfCore, whnfCore_rebaseOne henv fuel hw hr,
    toSilent_except_map]

theorem whnfSilent_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    whnfSilent mode env fuel d e =
      unrebaseResult idxs <$> whnfSilent mode env fuel d' e' := by
  rw [← toSilent_whnf, ← toSilent_whnf, whnf_rebaseOne henv fuel hw hr, toSilent_except_map]

theorem inferTypeSilent_rebaseOne {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    inferTypeSilent mode env fuel d e =
      unrebaseResult idxs <$> inferTypeSilent mode env fuel d' e' := by
  rw [← toSilent_inferType, ← toSilent_inferType, inferTypeCore_rebaseOne henv fuel hw hr,
    toSilent_except_map]

theorem inferIOSilent_rebaseOne {env : Env md} (henv : EnvWF env)
    (preAnnotated : Bool) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    (coreKnotSilent mode env preAnnotated fuel).inferIO d e =
      unrebaseResult idxs <$> (coreKnotSilent mode env preAnnotated fuel).inferIO d' e' := by
  rw [coreKnotSilent_inferIO_indep, coreKnotSilent_inferIO_indep,
    ← toSilent_inferIO, ← toSilent_inferIO, inferTypeIO_rebaseOne henv fuel hw hr,
    toSilent_except_map]

theorem isDefEqSilent_rebasePair {env : Env md} (henv : EnvWF env) (fuel : Nat)
    {d : Nat} {a b a' b' : Expr md} {idxs : List Nat} {d' : Nat}
    (hwa : WScoped d a) (hwb : WScoped d b)
    (hr : rebasePair a b d = (a', b', idxs, d')) :
    isDefEqSilent mode env fuel d a b = isDefEqSilent mode env fuel d' a' b' := by
  rw [← toSilent_isDefEq, ← toSilent_isDefEq, isDefEqCore_rebasePair henv fuel hwa hwb hr]

theorem annotateSilent_rebaseOne {env : Env md} (henv : EnvWF env)
    (preAnnotated : Bool) (fuel : Nat)
    {d : Nat} {e e' : Expr md} {idxs : List Nat} {d' : Nat}
    (hw : WScoped d e) (hr : rebaseOne e d = (e', idxs, d')) :
    annotateSilent mode env preAnnotated fuel d e =
      unrebaseResult idxs <$> annotateSilent mode env preAnnotated fuel d' e' := by
  have hsp := rebaseOne_spec hw
  rw [hr] at hsp
  dsimp only at hsp
  obtain ⟨he', -, hd', hs, hin, hlt, hw', hunr⟩ := hsp
  subst hd'
  have h := annotateSilent_unrebase (mode := mode) henv preAnnotated fuel hs hlt hw'
  rw [hunr] at h
  rw [h]
  congr 1; funext x; exact (unrebaseResult_eq idxs x).symm

end Ix.Kernel
