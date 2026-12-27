import Aiur.Mutable.AST
import IxCC.Fir.Semantics

set_option autoImplicit false

/-! # Mutable Aiur Representation for Perceus/FBIP (`IxCCAiur.Mutable.Rep`)

Size-class + arity-bucketed value representation, intrusive reference-counted +
3-bucket free-list heap cell layout, injective naming conventions, constructor
table lookup, and validity proof for lowering `IxCC.Own.Plain` to `Aiur.Mutable`:

- `SizeClass` (`small`, `medium`, `large`):
  - `small`: non-empty dynamic arrays (`Arr`) and constructors with arity `1..2`
  - `medium`: constructors with arity `3..5`
  - `large`: constructors with arity `≥ 6`
- `enum OptCellS { None, Some(&mut CellS) }` (width 2)
- `enum OptCellM { None, Some(&mut CellM) }` (width 2)
- `enum OptCellL { None, Some(&mut CellL) }` (width 2)
- `enum OptCell { None, SomeS(&mut CellS), SomeM(&mut CellM), SomeL(&mut CellL) }` —
  unified reset-slot type (width 2)
- `freeListsTy := (OptCellS, OptCellM, OptCellL)` (width 6), pointed to by a single
  `fl : &mut (OptCellS, OptCellM, OptCellL)` at RAM address 0
- `enum Val { N(Field, Field), E, C0(Field), Arr0, PS(&mut CellS), PM(&mut CellM), PL(&mut CellL) }` —
  uniform tagged value (width 3): 64-bit `Nat`/word as 32-bit limbs `(lo, hi)`,
  erased `E`, nullary constructor tag `C0(idx)`, empty array `Arr0`, and size-class
  typed mutable cell pointers `PS`/`PM`/`PL`
- Arity-bucketed heap object payloads carrying constructor table index `idx : Field`
  as field 0 of `A<k>`, followed by `k` `Val` fields:
  - `enum ObjBodyS { Shell, Arr(Field, &mut [Val]), A1(Field, Val), A2(Field, Val, Val) }` (width 8)
  - `enum ObjBodyM { Shell, A3(Field, Val×3), A4(Field, Val×4), A5(Field, Val×5) }` (width 17)
  - `enum ObjBodyL { Shell, A<k>(Field, Val×k) for k ∈ largeArities ctors }`
- `enum CellS { Live(Field, ObjBodyS), Free(OptCellS) }` (width 10)
- `enum CellM { Live(Field, ObjBodyM), Free(OptCellM) }` (width 19)
- `enum CellL { Live(Field, ObjBodyL), Free(OptCellL) }` (width 3 when `largeArities ctors = []`)

Because recursive references from `CellS`/`CellM`/`CellL` go strictly through
`MutTy.mutPtr` and `MutTy.mutSlice` (both finite-width pointer leaves), every enum
declaration has a finite inline layout (`repEnums_valid`).
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCC.Fir (FunId)
open IxCC.Key (CtorKey)

/-- Full 64-bit `Nat` and fixed-width word (`UInt8`/`UInt16`/`UInt32`/`UInt64`) limit:
values `< 2^64` are represented as 32-bit limb pairs `(lo, hi)` with `lo, hi < limbLimit`. -/
def natLimit : Nat := 2 ^ 64

/-- Exclusive upper bound (`2^32`) for each 32-bit limb of a 64-bit value. -/
def limbLimit : Nat := 2 ^ 32

/-- Exclusive upper bound (`2^31`) for single-`Field` runtime quantities (cell reference
counts, array lengths, capacities, and indices). -/
def rcLimit : Nat := 2 ^ 31

/-- Exclusive upper bound (`2^63`) for public Goldilocks `Field` inputs/outputs at `entryE`. -/
def fieldEntryLimit : Nat := 2 ^ 63

/-! ## Heap Cell Size Classes -/

/-- Size class for the 3-bucket intrusive free-list heap representation. -/
inductive SizeClass where
  /-- Non-empty dynamic arrays (`Arr`) and constructors with arity `1..2`. -/
  | small
  /-- Constructors with arity `3..5`. -/
  | medium
  /-- Constructors with arity `≥ 6`. -/
  | large
  deriving DecidableEq, Repr, Inhabited

/-- Size class of a non-array constructor given its field arity. -/
def sizeClassOfArity (arity : Nat) : SizeClass :=
  if arity ≤ 2 then .small
  else if arity ≤ 5 then .medium
  else .large

/-- Size class of a `Fir.CtorInfo`: arrays (`CtorKey.arr`) always reside in `.small`;
all other constructors follow `sizeClassOfArity ctor.arity`. -/
def sizeClassOfCtor (ctor : IxCC.Fir.CtorInfo) : SizeClass :=
  if ctor.key = .arr ∨ ctor.arity ≤ 2 then .small
  else if ctor.arity ≤ 5 then .medium
  else .large

@[simp] theorem sizeClassOfCtor_arr (n : Nat) :
    sizeClassOfCtor (IxCC.Fir.arrInfo n) = .small := by
  simp [sizeClassOfCtor, IxCC.Fir.arrInfo]

theorem sizeClassOfCtor_of_ne_arr {ctor : IxCC.Fir.CtorInfo} (h : ctor.key ≠ .arr) :
    sizeClassOfCtor ctor = sizeClassOfArity ctor.arity := by
  simp [sizeClassOfCtor, sizeClassOfArity, h]

theorem sizeClassOfArity_eq_small_iff (arity : Nat) :
    sizeClassOfArity arity = .small ↔ arity ≤ 2 := by
  unfold sizeClassOfArity
  split
  · simp [*]
  · split <;> simp <;> omega

theorem sizeClassOfArity_eq_medium_iff (arity : Nat) :
    sizeClassOfArity arity = .medium ↔ 3 ≤ arity ∧ arity ≤ 5 := by
  unfold sizeClassOfArity
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · split
    · constructor
      · intro _; omega
      · intro _; rfl
    · constructor
      · intro h; cases h
      · intro h; omega

theorem sizeClassOfArity_eq_large_iff (arity : Nat) :
    sizeClassOfArity arity = .large ↔ 6 ≤ arity := by
  unfold sizeClassOfArity
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · split
    · constructor
      · intro h; cases h
      · intro h; omega
    · constructor
      · intro _; omega
      · intro _; rfl

theorem sizeClassOfCtor_eq_small_iff (ctor : IxCC.Fir.CtorInfo) :
    sizeClassOfCtor ctor = .small ↔ ctor.key = .arr ∨ ctor.arity ≤ 2 := by
  unfold sizeClassOfCtor
  split
  · simp [*]
  · next h =>
    split
    · constructor
      · intro hc; cases hc
      · intro hc; exact absurd hc h
    · constructor
      · intro hc; cases hc
      · intro hc; exact absurd hc h

theorem sizeClassOfCtor_eq_medium_iff (ctor : IxCC.Fir.CtorInfo) :
    sizeClassOfCtor ctor = .medium ↔ ctor.key ≠ .arr ∧ 3 ≤ ctor.arity ∧ ctor.arity ≤ 5 := by
  by_cases hk : ctor.key = .arr
  · simp [sizeClassOfCtor, hk]
  · rw [sizeClassOfCtor_of_ne_arr hk, sizeClassOfArity_eq_medium_iff]
    simp [hk]

theorem sizeClassOfCtor_eq_large_iff (ctor : IxCC.Fir.CtorInfo) :
    sizeClassOfCtor ctor = .large ↔ ctor.key ≠ .arr ∧ 6 ≤ ctor.arity := by
  by_cases hk : ctor.key = .arr
  · simp [sizeClassOfCtor, hk]
  · rw [sizeClassOfCtor_of_ne_arr hk, sizeClassOfArity_eq_large_iff]
    simp [hk]

/-! ## Injective Naming Helpers -/

/-- Decimal digits of `n`, most significant first (provably injective). -/
def natDigits (n : Nat) : List Char :=
  if _h : n < 10 then [Nat.digitChar n]
  else natDigits (n / 10) ++ [Nat.digitChar (n % 10)]
termination_by n
decreasing_by omega

def funName (f : FunId) : String := String.ofList ('f' :: natDigits f)
def entryName (i : Nat) : String := String.ofList ('m' :: 'a' :: 'i' :: 'n' :: natDigits i)
def jpFunName (f : FunId) (uid : Nat) : String :=
  String.ofList ('j' :: natDigits f ++ '_' :: natDigits uid)
def localName (n : Nat) : String := String.ofList ('l' :: natDigits n)
def entryParamName (n : Nat) : String := String.ofList ('x' :: natDigits n)
def slotName (s : Nat) : String := String.ofList ('s' :: natDigits s)
def bodyCtorName (idx : Nat) : String := String.ofList ('B' :: natDigits idx)
def bodyCtorOfIdx (idx : Nat) : String := bodyCtorName idx
def arityCtorName (k : Nat) : String := String.ofList ('A' :: natDigits k)
def fieldPatName (j : Nat) : String := String.ofList ('_' :: 'f' :: natDigits j)
def flParamName : String := "fl"

private theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : Nat.digitChar a = Nat.digitChar b) : a = b := by
  have : ∀ x : Fin 10, ∀ y : Fin 10, Nat.digitChar x.1 = Nat.digitChar y.1 → x = y := by decide
  have := this ⟨a, ha⟩ ⟨b, hb⟩ h
  exact congrArg Fin.val this

private theorem digitChar_ne_underscore {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ '_' := by
  have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ '_' := by decide
  exact this ⟨a, ha⟩

private theorem digitChar_ne_l {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ 'l' := by
  have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ 'l' := by decide
  exact this ⟨a, ha⟩

private theorem digitChar_ne_r {a : Nat} (ha : a < 10) : Nat.digitChar a ≠ 'r' := by
  have : ∀ x : Fin 10, Nat.digitChar x.1 ≠ 'r' := by decide
  exact this ⟨a, ha⟩

private theorem natDigits_of_lt_ten {n : Nat} (h : n < 10) :
    natDigits n = [Nat.digitChar n] := by
  unfold natDigits
  simp [h]

theorem natDigits_ne_nil (n : Nat) : natDigits n ≠ [] := by
  unfold natDigits
  split <;> simp

theorem natDigits_no_underscore : ∀ n c, c ∈ natDigits n → c ≠ '_' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_underscore ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_underscore (Nat.mod_lt n (by omega))

theorem natDigits_no_l : ∀ n c, c ∈ natDigits n → c ≠ 'l' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_l ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_l (Nat.mod_lt n (by omega))

theorem natDigits_no_r : ∀ n c, c ∈ natDigits n → c ≠ 'r' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    unfold natDigits at hc
    split at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_r ‹_›
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hl | rfl
      · exact ih (n / 10) (by omega) c hl
      · exact digitChar_ne_r (Nat.mod_lt n (by omega))

theorem natDigits_inj : ∀ {i j : Nat}, natDigits i = natDigits j → i = j := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro j h
    unfold natDigits at h
    split at h <;> split at h
    · simp only [List.cons.injEq, and_true] at h
      exact digitChar_inj ‹_› ‹_› h
    · next hi hj =>
      have hlen := congrArg List.length h
      simp only [List.length_singleton, List.length_append] at hlen
      have hpos : 0 < (natDigits (j / 10)).length :=
        List.length_pos_of_ne_nil (natDigits_ne_nil (j / 10))
      omega
    · next hi hj =>
      have hlen := congrArg List.length h
      simp only [List.length_singleton, List.length_append] at hlen
      have hpos : 0 < (natDigits (i / 10)).length :=
        List.length_pos_of_ne_nil (natDigits_ne_nil (i / 10))
      omega
    · next hi hj =>
      have hl := List.append_inj_right' h rfl
      simp only [List.cons.injEq, and_true] at hl
      have hmod : i % 10 = j % 10 :=
        digitChar_inj (Nat.mod_lt i (by omega)) (Nat.mod_lt j (by omega)) hl
      rw [hl] at h
      have hp := List.append_cancel_right h
      have hdiv : i / 10 = j / 10 := ih (i / 10) (by omega) hp
      omega

private theorem split_at_sep {α : Type} {sep : α} :
    ∀ {a₁ a₂ b₁ b₂ : List α},
      (∀ x ∈ a₁, x ≠ sep) → (∀ x ∈ a₂, x ≠ sep) →
      a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂ → a₁ = a₂ ∧ b₁ = b₂
  | [], [], _, _, _, _, h => by simpa using h
  | [], x :: _, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (h2 x List.mem_cons_self)
  | x :: _, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (h1 x List.mem_cons_self)
  | x :: xs, y :: ys, b₁, b₂, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, htail⟩ := h
    obtain ⟨ha, hb⟩ := split_at_sep
      (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htail
    exact ⟨congrArg (x :: ·) ha, hb⟩

theorem funName_inj {i j : FunId} (h : funName i = funName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [funName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem entryName_inj {i j : Nat} (h : entryName i = entryName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [entryName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem jpFunName_inj {f₁ f₂ : FunId} {u₁ u₂ : Nat}
    (h : jpFunName f₁ u₁ = jpFunName f₂ u₂) : f₁ = f₂ ∧ u₁ = u₂ := by
  have h1 := congrArg String.toList h
  simp only [jpFunName, String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h1
  obtain ⟨hf, hu⟩ := split_at_sep (natDigits_no_underscore f₁) (natDigits_no_underscore f₂) h1
  exact ⟨natDigits_inj hf, natDigits_inj hu⟩

theorem localName_inj {i j : Nat} (h : localName i = localName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [localName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem entryParamName_inj {i j : Nat} (h : entryParamName i = entryParamName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [entryParamName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem slotName_inj {i j : Nat} (h : slotName i = slotName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [slotName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem bodyCtorName_inj {i j : Nat} (h : bodyCtorName i = bodyCtorName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [bodyCtorName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem bodyCtorOfIdx_inj {i j : Nat} (h : bodyCtorOfIdx i = bodyCtorOfIdx j) : i = j :=
  bodyCtorName_inj h

theorem arityCtorName_inj {i j : Nat} (h : arityCtorName i = arityCtorName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [arityCtorName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem fieldPatName_inj {i j : Nat} (h : fieldPatName i = fieldPatName j) : i = j := by
  have h1 := congrArg String.toList h
  simp only [fieldPatName, String.toList_ofList, List.cons.injEq, true_and] at h1
  exact natDigits_inj h1

theorem bodyCtorName_ne_shell (idx : Nat) : bodyCtorName idx ≠ "Shell" := by
  intro h
  have h1 := congrArg String.toList h
  simp [bodyCtorName] at h1

theorem bodyCtorName_ne_arr (idx : Nat) : bodyCtorName idx ≠ "Arr" := by
  intro h
  have h1 := congrArg String.toList h
  simp [bodyCtorName] at h1

theorem arityCtorName_ne_shell (k : Nat) : arityCtorName k ≠ "Shell" := by
  intro h
  have h1 := congrArg String.toList h
  simp [arityCtorName] at h1

theorem arityCtorName_ne_arr (k : Nat) : arityCtorName k ≠ "Arr" := by
  intro h
  have h1 := congrArg String.toList h
  simp only [arityCtorName, String.toList_ofList] at h1
  have h2 : natDigits k = ['r', 'r'] := by
    have : 'A' :: natDigits k = ['A', 'r', 'r'] := h1
    exact (List.cons.inj this).2
  have hr : 'r' ∈ natDigits k := by rw [h2]; exact List.mem_cons_self
  exact natDigits_no_r k 'r' hr rfl

@[simp] theorem arityCtorName_one : arityCtorName 1 = "A1" := by
  rw [arityCtorName, natDigits_of_lt_ten (by omega)]; rfl

@[simp] theorem arityCtorName_two : arityCtorName 2 = "A2" := by
  rw [arityCtorName, natDigits_of_lt_ten (by omega)]; rfl

@[simp] theorem arityCtorName_three : arityCtorName 3 = "A3" := by
  rw [arityCtorName, natDigits_of_lt_ten (by omega)]; rfl

@[simp] theorem arityCtorName_four : arityCtorName 4 = "A4" := by
  rw [arityCtorName, natDigits_of_lt_ten (by omega)]; rfl

@[simp] theorem arityCtorName_five : arityCtorName 5 = "A5" := by
  rw [arityCtorName, natDigits_of_lt_ten (by omega)]; rfl

theorem localName_ne_slotName (n s : Nat) : localName n ≠ slotName s := by
  intro h
  have h1 := congrArg String.toList h
  simp [localName, slotName] at h1

theorem localName_ne_fl (n : Nat) : localName n ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [localName, flParamName] at h1

theorem slotName_ne_fl (s : Nat) : slotName s ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [slotName, flParamName] at h1

theorem entryParamName_ne_fl (n : Nat) : entryParamName n ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [entryParamName, flParamName] at h1

theorem funName_ne_fl (f : FunId) : funName f ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp only [funName, flParamName, String.toList_ofList] at h1
  have h2 : natDigits f = ['l'] := by
    have : 'f' :: natDigits f = ['f', 'l'] := h1
    exact (List.cons.inj this).2
  have hl : 'l' ∈ natDigits f := by rw [h2]; exact List.mem_cons_self
  exact natDigits_no_l f 'l' hl rfl

theorem funName_ne_entryName (f : FunId) (i : Nat) : funName f ≠ entryName i := by
  intro h
  have h1 := congrArg String.toList h
  simp [funName, entryName] at h1

theorem funName_ne_jpFunName (f g : FunId) (uid : Nat) : funName f ≠ jpFunName g uid := by
  intro h
  have h1 := congrArg String.toList h
  simp [funName, jpFunName] at h1

theorem entryName_ne_jpFunName (i : Nat) (f : FunId) (uid : Nat) :
    entryName i ≠ jpFunName f uid := by
  intro h
  have h1 := congrArg String.toList h
  simp [entryName, jpFunName] at h1

theorem fieldPatName_ne_fl (j : Nat) : fieldPatName j ≠ flParamName := by
  intro h
  have h1 := congrArg String.toList h
  simp [fieldPatName, flParamName] at h1

theorem fieldPatName_ne_localName (j n : Nat) : fieldPatName j ≠ localName n := by
  intro h
  have h1 := congrArg String.toList h
  simp [fieldPatName, localName] at h1

theorem fieldPatName_ne_slotName (j s : Nat) : fieldPatName j ≠ slotName s := by
  intro h
  have h1 := congrArg String.toList h
  simp [fieldPatName, slotName] at h1

/-! ## Distinct Large Arities (`arity ≥ 6`) -/

/-- Insert `k` into a strictly ascending list of `Nat`, preserving strict order and deduplicating. -/
def insertNatSorted (k : Nat) : List Nat → List Nat
  | [] => [k]
  | x :: xs =>
    if k < x then k :: x :: xs
    else if k = x then x :: xs
    else x :: insertNatSorted k xs

theorem mem_insertNatSorted_iff (k a : Nat) :
    ∀ (xs : List Nat), a ∈ insertNatSorted k xs ↔ a = k ∨ a ∈ xs
  | [] => by simp [insertNatSorted]
  | x :: xs => by
    unfold insertNatSorted
    split
    · simp
    · split
      · next _ heq =>
        subst heq
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact h
      · simp only [List.mem_cons, mem_insertNatSorted_iff k a xs]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem insertNatSorted_pairwise_lt (k : Nat) :
    ∀ {xs : List Nat}, xs.Pairwise (· < ·) → (insertNatSorted k xs).Pairwise (· < ·)
  | [], _ => by simp [insertNatSorted]
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    unfold insertNatSorted
    split
    · next hlt =>
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hlt
      · exact Nat.lt_trans hlt (h.1 y hy')
    · split
      · exact List.pairwise_cons.mpr h
      · next hnotlt hne =>
        have hxk : x < k := by omega
        rw [List.pairwise_cons]
        refine ⟨?_, insertNatSorted_pairwise_lt k h.2⟩
        intro y hy
        rw [mem_insertNatSorted_iff] at hy
        rcases hy with rfl | hy'
        · exact hxk
        · exact h.1 y hy'

/-- Sorted, deduplicated list of distinct large constructor arities (`≥ 6`) present in `ctors`. -/
def largeArities : List IxCC.Lam.CtorInfo → List Nat
  | [] => []
  | info :: rest =>
    if 6 ≤ info.arity then insertNatSorted info.arity (largeArities rest)
    else largeArities rest

@[simp] theorem largeArities_nil : largeArities [] = [] := rfl

theorem largeArities_pairwise_lt :
    ∀ (ctors : List IxCC.Lam.CtorInfo), (largeArities ctors).Pairwise (· < ·)
  | [] => List.Pairwise.nil
  | info :: rest => by
    unfold largeArities
    split
    · exact insertNatSorted_pairwise_lt info.arity (largeArities_pairwise_lt rest)
    · exact largeArities_pairwise_lt rest

theorem largeArities_nodup (ctors : List IxCC.Lam.CtorInfo) :
    (largeArities ctors).Nodup :=
  (largeArities_pairwise_lt ctors).imp (fun h => Nat.ne_of_lt h)

theorem mem_largeArities_iff {ctors : List IxCC.Lam.CtorInfo} {k : Nat} :
    k ∈ largeArities ctors ↔ 6 ≤ k ∧ ∃ e ∈ ctors, e.arity = k := by
  induction ctors with
  | nil => simp [largeArities]
  | cons info rest ih =>
    unfold largeArities
    split
    · next h6 =>
      rw [mem_insertNatSorted_iff, ih]
      constructor
      · rintro (rfl | ⟨hk6, e, he, har⟩)
        · exact ⟨h6, info, List.mem_cons_self, rfl⟩
        · exact ⟨hk6, e, List.mem_cons_of_mem info he, har⟩
      · rintro ⟨hk6, e, he, har⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact Or.inl har.symm
        · exact Or.inr ⟨hk6, e, he', har⟩
    · next hlt =>
      rw [ih]
      constructor
      · rintro ⟨hk6, e, he, har⟩
        exact ⟨hk6, e, List.mem_cons_of_mem info he, har⟩
      · rintro ⟨hk6, e, he, har⟩
        rcases List.mem_cons.mp he with rfl | he'
        · omega
        · exact ⟨hk6, e, he', har⟩

theorem largeArities_eq_nil_of_lt {ctors : List IxCC.Lam.CtorInfo}
    (h : ∀ e ∈ ctors, e.arity < 6) : largeArities ctors = [] := by
  cases hlar : largeArities ctors with
  | nil => rfl
  | cons k ks =>
    have hk : k ∈ largeArities ctors := by rw [hlar]; exact List.mem_cons_self
    obtain ⟨hk6, e, he, rfl⟩ := mem_largeArities_iff.mp hk
    exact absurd (h e he) (by omega)

/-! ## `Aiur.Mutable` Types and Enum Declarations -/

def optCellSEnumName : String := "OptCellS"
def optCellMEnumName : String := "OptCellM"
def optCellLEnumName : String := "OptCellL"
def optCellEnumName : String := "OptCell"
def valEnumName : String := "Val"
def objBodySEnumName : String := "ObjBodyS"
def objBodyMEnumName : String := "ObjBodyM"
def objBodyLEnumName : String := "ObjBodyL"
def cellSEnumName : String := "CellS"
def cellMEnumName : String := "CellM"
def cellLEnumName : String := "CellL"

def optCellSTy : MutTy := .enum optCellSEnumName
def optCellMTy : MutTy := .enum optCellMEnumName
def optCellLTy : MutTy := .enum optCellLEnumName
def optCellTy : MutTy := .enum optCellEnumName
def freeListsTy : MutTy := .tuple [optCellSTy, optCellMTy, optCellLTy]
def mutFreeListsTy : MutTy := .mutPtr freeListsTy
def valTy : MutTy := .enum valEnumName
def mutValSliceTy : MutTy := .mutSlice valTy
def objBodySTy : MutTy := .enum objBodySEnumName
def objBodyMTy : MutTy := .enum objBodyMEnumName
def objBodyLTy : MutTy := .enum objBodyLEnumName
def cellSTy : MutTy := .enum cellSEnumName
def cellMTy : MutTy := .enum cellMEnumName
def cellLTy : MutTy := .enum cellLEnumName
def mutCellSTy : MutTy := .mutPtr cellSTy
def mutCellMTy : MutTy := .mutPtr cellMTy
def mutCellLTy : MutTy := .mutPtr cellLTy
def unitTy : MutTy := .tuple []

def optCellEnumNameOf : SizeClass → String
  | .small => optCellSEnumName
  | .medium => optCellMEnumName
  | .large => optCellLEnumName

def objBodyEnumNameOf : SizeClass → String
  | .small => objBodySEnumName
  | .medium => objBodyMEnumName
  | .large => objBodyLEnumName

def cellEnumNameOf : SizeClass → String
  | .small => cellSEnumName
  | .medium => cellMEnumName
  | .large => cellLEnumName

def optCellTyOf : SizeClass → MutTy
  | .small => optCellSTy
  | .medium => optCellMTy
  | .large => optCellLTy

def objBodyTyOf : SizeClass → MutTy
  | .small => objBodySTy
  | .medium => objBodyMTy
  | .large => objBodyLTy

def cellTyOf : SizeClass → MutTy
  | .small => cellSTy
  | .medium => cellMTy
  | .large => cellLTy

def mutCellTyOf : SizeClass → MutTy
  | .small => mutCellSTy
  | .medium => mutCellMTy
  | .large => mutCellLTy

def valPtrCtorOf : SizeClass → String
  | .small => "PS"
  | .medium => "PM"
  | .large => "PL"

def optSomeCtorOf : SizeClass → String
  | .small => "SomeS"
  | .medium => "SomeM"
  | .large => "SomeL"

def freeListsIdxOf : SizeClass → Nat
  | .small => 0
  | .medium => 1
  | .large => 2

theorem valPtrCtorOf_inj {a b : SizeClass} (h : valPtrCtorOf a = valPtrCtorOf b) : a = b := by
  cases a <;> cases b <;> simp [valPtrCtorOf] at h ⊢

theorem optSomeCtorOf_inj {a b : SizeClass} (h : optSomeCtorOf a = optSomeCtorOf b) : a = b := by
  cases a <;> cases b <;> simp [optSomeCtorOf] at h ⊢

theorem objBodyEnumNameOf_inj {a b : SizeClass}
    (h : objBodyEnumNameOf a = objBodyEnumNameOf b) : a = b := by
  cases a <;> cases b <;> simp [objBodyEnumNameOf, objBodySEnumName, objBodyMEnumName,
    objBodyLEnumName] at h ⊢

theorem cellEnumNameOf_inj {a b : SizeClass}
    (h : cellEnumNameOf a = cellEnumNameOf b) : a = b := by
  cases a <;> cases b <;> simp [cellEnumNameOf, cellSEnumName, cellMEnumName,
    cellLEnumName] at h ⊢

theorem optCellEnumNameOf_inj {a b : SizeClass}
    (h : optCellEnumNameOf a = optCellEnumNameOf b) : a = b := by
  cases a <;> cases b <;> simp [optCellEnumNameOf, optCellSEnumName, optCellMEnumName,
    optCellLEnumName] at h ⊢

theorem optSomeCtorOf_ne_none (sc : SizeClass) : optSomeCtorOf sc ≠ "None" := by
  cases sc <;> decide

theorem valPtrCtorOf_ne_N (sc : SizeClass) : valPtrCtorOf sc ≠ "N" := by
  cases sc <;> decide

theorem valPtrCtorOf_ne_E (sc : SizeClass) : valPtrCtorOf sc ≠ "E" := by
  cases sc <;> decide

theorem valPtrCtorOf_ne_C0 (sc : SizeClass) : valPtrCtorOf sc ≠ "C0" := by
  cases sc <;> decide

theorem valPtrCtorOf_ne_Arr0 (sc : SizeClass) : valPtrCtorOf sc ≠ "Arr0" := by
  cases sc <;> decide

def optCellSDecl : MutEnumDecl :=
  { name := optCellSEnumName
    constructors := [
      { name := "None", fields := [] },
      { name := "Some", fields := [mutCellSTy] }
    ] }

def optCellMDecl : MutEnumDecl :=
  { name := optCellMEnumName
    constructors := [
      { name := "None", fields := [] },
      { name := "Some", fields := [mutCellMTy] }
    ] }

def optCellLDecl : MutEnumDecl :=
  { name := optCellLEnumName
    constructors := [
      { name := "None", fields := [] },
      { name := "Some", fields := [mutCellLTy] }
    ] }

def optCellDecl : MutEnumDecl :=
  { name := optCellEnumName
    constructors := [
      { name := "None", fields := [] },
      { name := "SomeS", fields := [mutCellSTy] },
      { name := "SomeM", fields := [mutCellMTy] },
      { name := "SomeL", fields := [mutCellLTy] }
    ] }

def valDecl : MutEnumDecl :=
  { name := valEnumName
    constructors := [
      { name := "N", fields := [.field, .field] },
      { name := "E", fields := [] },
      { name := "C0", fields := [.field] },
      { name := "Arr0", fields := [] },
      { name := "PS", fields := [mutCellSTy] },
      { name := "PM", fields := [mutCellMTy] },
      { name := "PL", fields := [mutCellLTy] }
    ] }

def objBodySDecl : MutEnumDecl :=
  { name := objBodySEnumName
    constructors := [
      { name := "Shell", fields := [] },
      { name := "Arr", fields := [.field, mutValSliceTy] },
      { name := "A1", fields := [.field, valTy] },
      { name := "A2", fields := [.field, valTy, valTy] }
    ] }

def objBodyMDecl : MutEnumDecl :=
  { name := objBodyMEnumName
    constructors := [
      { name := "Shell", fields := [] },
      { name := "A3", fields := .field :: List.replicate 3 valTy },
      { name := "A4", fields := .field :: List.replicate 4 valTy },
      { name := "A5", fields := .field :: List.replicate 5 valTy }
    ] }

/-- Arity-bucketed large constructor payloads `A<k>(Field, Val × k)` for each distinct
large arity `k ≥ 6` present in `ctors`. -/
def largePayloadCtorDecls (ctors : List IxCC.Lam.CtorInfo) : List MutConstructorDecl :=
  (largeArities ctors).map fun k =>
    { name := arityCtorName k, fields := .field :: List.replicate k valTy }

def objBodyLDecl (ctors : List IxCC.Lam.CtorInfo) : MutEnumDecl :=
  { name := objBodyLEnumName
    constructors :=
      { name := "Shell", fields := [] } ::
      largePayloadCtorDecls ctors }

def cellSDecl : MutEnumDecl :=
  { name := cellSEnumName
    constructors := [
      { name := "Live", fields := [.field, objBodySTy] },
      { name := "Free", fields := [optCellSTy] }
    ] }

def cellMDecl : MutEnumDecl :=
  { name := cellMEnumName
    constructors := [
      { name := "Live", fields := [.field, objBodyMTy] },
      { name := "Free", fields := [optCellMTy] }
    ] }

def cellLDecl : MutEnumDecl :=
  { name := cellLEnumName
    constructors := [
      { name := "Live", fields := [.field, objBodyLTy] },
      { name := "Free", fields := [optCellLTy] }
    ] }

/-- Complete `Aiur.Mutable` enum declarations for the 3-bucket size-class Perceus/FBIP
heap representation. -/
def repEnums (ctors : List IxCC.Lam.CtorInfo) : MutDeclarations :=
  [optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl,
   valDecl,
   objBodySDecl, objBodyMDecl, objBodyLDecl ctors,
   cellSDecl, cellMDecl, cellLDecl]

/-! ## Constructor Table Lookup and Distinctness -/

/-- Decidable duplicate detector (returns `true` iff every element is distinct). -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

theorem allDistinct_iff_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α), allDistinct l = true ↔ l.Nodup
  | [] => by simp [allDistinct]
  | x :: xs => by
    have hmem : (xs.contains x = false) ↔ x ∉ xs := by simp
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', hmem,
      List.nodup_cons, allDistinct_iff_nodup xs]

def ctorEntryAux : Nat → List IxCC.Lam.CtorInfo → CtorKey → Option (Nat × IxCC.Lam.CtorInfo)
  | _, [], _ => none
  | idx, e :: rest, k =>
    if e.key == k then some (idx, e) else ctorEntryAux (idx + 1) rest k

def ctorEntry? (ctors : List IxCC.Lam.CtorInfo) (key : CtorKey) :
    Option (Nat × IxCC.Lam.CtorInfo) :=
  ctorEntryAux 0 ctors key

def ctorIdx? (ctors : List IxCC.Lam.CtorInfo) (key : CtorKey) : Option Nat :=
  (ctorEntry? ctors key).map Prod.fst

theorem ctorEntryAux_sound :
    ∀ (base : Nat) (l : List IxCC.Lam.CtorInfo) (k : CtorKey)
      (idx : Nat) (e : IxCC.Lam.CtorInfo),
      ctorEntryAux base l k = some (idx, e) →
      base ≤ idx ∧ l[idx - base]? = some e ∧ e.key = k
  | _, [], _, _, _, h => by simp [ctorEntryAux] at h
  | base, x :: xs, k, idx, e, h => by
    unfold ctorEntryAux at h
    by_cases hk : x.key = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, by simp, hk⟩
    · simp only [hk, beq_iff_eq, ↓reduceIte] at h
      obtain ⟨hle, hget, heq⟩ := ctorEntryAux_sound (base + 1) xs k idx e h
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      refine ⟨by omega, ?_, heq⟩
      rw [hsub]
      simpa using hget

theorem ctorEntry?_sound {ctors : List IxCC.Lam.CtorInfo} {k : CtorKey}
    {idx : Nat} {e : IxCC.Lam.CtorInfo}
    (h : ctorEntry? ctors k = some (idx, e)) :
    ctors[idx]? = some e ∧ e.key = k := by
  obtain ⟨_, hget, heq⟩ := ctorEntryAux_sound 0 ctors k idx e h
  simpa using ⟨hget, heq⟩

theorem ctorEntryAux_complete :
    ∀ (base : Nat) (l : List IxCC.Lam.CtorInfo) (k : CtorKey)
      (j : Nat) (e : IxCC.Lam.CtorInfo),
      (l.map (·.key)).Nodup → l[j]? = some e → e.key = k →
      ctorEntryAux base l k = some (base + j, e)
  | _, [], _, _, _, _, hget, _ => by simp at hget
  | base, x :: xs, k, 0, e, _, hget, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp [ctorEntryAux, hk]
  | base, x :: xs, k, j + 1, e, hnd, hget, hk => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmem : e ∈ xs := List.mem_of_getElem? hget
    have hne : x.key ≠ k := by
      intro heq
      apply hnd.1
      rw [heq, ← hk]
      exact List.mem_map.mpr ⟨e, hmem, rfl⟩
    unfold ctorEntryAux
    simp only [hne, beq_iff_eq, ↓reduceIte]
    have ih := ctorEntryAux_complete (base + 1) xs k j e hnd.2 hget hk
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem ctorEntry?_complete {ctors : List IxCC.Lam.CtorInfo} {idx : Nat}
    {e : IxCC.Lam.CtorInfo} (hnd : (ctors.map (·.key)).Nodup)
    (hget : ctors[idx]? = some e) :
    ctorEntry? ctors e.key = some (idx, e) := by
  simpa [ctorEntry?] using ctorEntryAux_complete 0 ctors e.key idx e hnd hget rfl

theorem ctorIdx?_sound {ctors : List IxCC.Lam.CtorInfo} {k : CtorKey} {idx : Nat}
    (h : ctorIdx? ctors k = some idx) :
    ∃ e, ctors[idx]? = some e ∧ e.key = k := by
  unfold ctorIdx? at h
  cases he : ctorEntry? ctors k with
  | none => simp [he] at h
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨p.2, ctorEntry?_sound he⟩

theorem ctorIdx?_inj {ctors : List IxCC.Lam.CtorInfo} {k₁ k₂ : CtorKey} {idx : Nat}
    (h₁ : ctorIdx? ctors k₁ = some idx) (h₂ : ctorIdx? ctors k₂ = some idx) :
    k₁ = k₂ := by
  obtain ⟨e₁, hg₁, hk₁⟩ := ctorIdx?_sound h₁
  obtain ⟨e₂, hg₂, hk₂⟩ := ctorIdx?_sound h₂
  rw [hg₁, Option.some.injEq] at hg₂
  subst hg₂
  exact hk₁.symm.trans hk₂

/-! ## Enum and Constructor Lookup Proofs for `repEnums` -/

@[simp] theorem repEnums_findEnum_optCellS (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? optCellSEnumName = some optCellSDecl := rfl

@[simp] theorem repEnums_findEnum_optCellM (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? optCellMEnumName = some optCellMDecl := rfl

@[simp] theorem repEnums_findEnum_optCellL (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? optCellLEnumName = some optCellLDecl := rfl

@[simp] theorem repEnums_findEnum_optCell (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? optCellEnumName = some optCellDecl := rfl

@[simp] theorem repEnums_findEnum_val (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? valEnumName = some valDecl := rfl

@[simp] theorem repEnums_findEnum_objBodyS (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? objBodySEnumName = some objBodySDecl := rfl

@[simp] theorem repEnums_findEnum_objBodyM (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? objBodyMEnumName = some objBodyMDecl := rfl

@[simp] theorem repEnums_findEnum_objBodyL (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? objBodyLEnumName = some (objBodyLDecl ctors) := rfl

@[simp] theorem repEnums_findEnum_cellS (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? cellSEnumName = some cellSDecl := rfl

@[simp] theorem repEnums_findEnum_cellM (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? cellMEnumName = some cellMDecl := rfl

@[simp] theorem repEnums_findEnum_cellL (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findEnum? cellLEnumName = some cellLDecl := rfl

@[simp] theorem repEnums_findConstructor_optCellS_none (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellSEnumName "None" =
      some { name := "None", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_optCellS_some (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellSEnumName "Some" =
      some { name := "Some", fields := [mutCellSTy] } := rfl

@[simp] theorem repEnums_findConstructor_optCellM_none (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellMEnumName "None" =
      some { name := "None", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_optCellM_some (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellMEnumName "Some" =
      some { name := "Some", fields := [mutCellMTy] } := rfl

@[simp] theorem repEnums_findConstructor_optCellL_none (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellLEnumName "None" =
      some { name := "None", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_optCellL_some (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellLEnumName "Some" =
      some { name := "Some", fields := [mutCellLTy] } := rfl

theorem repEnums_findConstructor_optCellS (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? optCellSEnumName ctor =
      optCellSDecl.constructors.find? (·.name == ctor) := rfl

theorem repEnums_findConstructor_optCellM (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? optCellMEnumName ctor =
      optCellMDecl.constructors.find? (·.name == ctor) := rfl

theorem repEnums_findConstructor_optCellL (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? optCellLEnumName ctor =
      optCellLDecl.constructors.find? (·.name == ctor) := rfl

@[simp] theorem repEnums_findConstructor_optCellOf_none (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) :
    (repEnums ctors).findConstructor? (optCellEnumNameOf sc) "None" =
      some { name := "None", fields := [] } := by
  cases sc <;> rfl

@[simp] theorem repEnums_findConstructor_optCellOf_some (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) :
    (repEnums ctors).findConstructor? (optCellEnumNameOf sc) "Some" =
      some { name := "Some", fields := [mutCellTyOf sc] } := by
  cases sc <;> rfl

@[simp] theorem repEnums_findConstructor_optCell_none (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellEnumName "None" =
      some { name := "None", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_optCell_someS (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellEnumName "SomeS" =
      some { name := "SomeS", fields := [mutCellSTy] } := rfl

@[simp] theorem repEnums_findConstructor_optCell_someM (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellEnumName "SomeM" =
      some { name := "SomeM", fields := [mutCellMTy] } := rfl

@[simp] theorem repEnums_findConstructor_optCell_someL (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? optCellEnumName "SomeL" =
      some { name := "SomeL", fields := [mutCellLTy] } := rfl

@[simp] theorem repEnums_findConstructor_optCell_someOf (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) :
    (repEnums ctors).findConstructor? optCellEnumName (optSomeCtorOf sc) =
      some { name := optSomeCtorOf sc, fields := [mutCellTyOf sc] } := by
  cases sc <;> rfl

theorem repEnums_findConstructor_optCell (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? optCellEnumName ctor =
      optCellDecl.constructors.find? (·.name == ctor) := rfl

@[simp] theorem repEnums_findConstructor_val_N (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? valEnumName "N" =
      some { name := "N", fields := [.field, .field] } := rfl

@[simp] theorem repEnums_findConstructor_val_E (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? valEnumName "E" =
      some { name := "E", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_val_C0 (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? valEnumName "C0" =
      some { name := "C0", fields := [.field] } := rfl

@[simp] theorem repEnums_findConstructor_val_Arr0 (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? valEnumName "Arr0" =
      some { name := "Arr0", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_val_PS (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? valEnumName "PS" =
      some { name := "PS", fields := [mutCellSTy] } := rfl

@[simp] theorem repEnums_findConstructor_val_PM (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? valEnumName "PM" =
      some { name := "PM", fields := [mutCellMTy] } := rfl

@[simp] theorem repEnums_findConstructor_val_PL (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? valEnumName "PL" =
      some { name := "PL", fields := [mutCellLTy] } := rfl

@[simp] theorem repEnums_findConstructor_val_ptrOf (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) :
    (repEnums ctors).findConstructor? valEnumName (valPtrCtorOf sc) =
      some { name := valPtrCtorOf sc, fields := [mutCellTyOf sc] } := by
  cases sc <;> rfl

theorem repEnums_findConstructor_val (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? valEnumName ctor =
      valDecl.constructors.find? (·.name == ctor) := rfl

@[simp] theorem repEnums_findConstructor_cellS_live (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? cellSEnumName "Live" =
      some { name := "Live", fields := [.field, objBodySTy] } := rfl

@[simp] theorem repEnums_findConstructor_cellS_free (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? cellSEnumName "Free" =
      some { name := "Free", fields := [optCellSTy] } := rfl

@[simp] theorem repEnums_findConstructor_cellM_live (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? cellMEnumName "Live" =
      some { name := "Live", fields := [.field, objBodyMTy] } := rfl

@[simp] theorem repEnums_findConstructor_cellM_free (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? cellMEnumName "Free" =
      some { name := "Free", fields := [optCellMTy] } := rfl

@[simp] theorem repEnums_findConstructor_cellL_live (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? cellLEnumName "Live" =
      some { name := "Live", fields := [.field, objBodyLTy] } := rfl

@[simp] theorem repEnums_findConstructor_cellL_free (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? cellLEnumName "Free" =
      some { name := "Free", fields := [optCellLTy] } := rfl

@[simp] theorem repEnums_findConstructor_cellOf_live (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) :
    (repEnums ctors).findConstructor? (cellEnumNameOf sc) "Live" =
      some { name := "Live", fields := [.field, objBodyTyOf sc] } := by
  cases sc <;> rfl

@[simp] theorem repEnums_findConstructor_cellOf_free (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) :
    (repEnums ctors).findConstructor? (cellEnumNameOf sc) "Free" =
      some { name := "Free", fields := [optCellTyOf sc] } := by
  cases sc <;> rfl

theorem repEnums_findConstructor_cellS (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? cellSEnumName ctor =
      cellSDecl.constructors.find? (·.name == ctor) := rfl

theorem repEnums_findConstructor_cellM (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? cellMEnumName ctor =
      cellMDecl.constructors.find? (·.name == ctor) := rfl

theorem repEnums_findConstructor_cellL (ctors : List IxCC.Lam.CtorInfo) (ctor : String) :
    (repEnums ctors).findConstructor? cellLEnumName ctor =
      cellLDecl.constructors.find? (·.name == ctor) := rfl

@[simp] theorem repEnums_findConstructor_bodyS_shell (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodySEnumName "Shell" =
      some { name := "Shell", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_bodyS_arr (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodySEnumName "Arr" =
      some { name := "Arr", fields := [.field, mutValSliceTy] } := rfl

@[simp] theorem repEnums_findConstructor_bodyS_A1 (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodySEnumName "A1" =
      some { name := "A1", fields := [.field, valTy] } := rfl

@[simp] theorem repEnums_findConstructor_bodyS_A2 (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodySEnumName "A2" =
      some { name := "A2", fields := [.field, valTy, valTy] } := rfl

theorem repEnums_findConstructor_bodyS {ctors : List IxCC.Lam.CtorInfo} {k : Nat}
    (hlo : 1 ≤ k) (hhi : k ≤ 2) :
    (repEnums ctors).findConstructor? objBodySEnumName (arityCtorName k) =
      some { name := arityCtorName k, fields := .field :: List.replicate k valTy } := by
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · simp [arityCtorName_one]
  · simp [arityCtorName_two]

@[simp] theorem repEnums_findConstructor_bodyM_shell (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodyMEnumName "Shell" =
      some { name := "Shell", fields := [] } := rfl

@[simp] theorem repEnums_findConstructor_bodyM_A3 (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodyMEnumName "A3" =
      some { name := "A3", fields := .field :: List.replicate 3 valTy } := rfl

@[simp] theorem repEnums_findConstructor_bodyM_A4 (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodyMEnumName "A4" =
      some { name := "A4", fields := .field :: List.replicate 4 valTy } := rfl

@[simp] theorem repEnums_findConstructor_bodyM_A5 (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodyMEnumName "A5" =
      some { name := "A5", fields := .field :: List.replicate 5 valTy } := rfl

theorem repEnums_findConstructor_bodyM {ctors : List IxCC.Lam.CtorInfo} {k : Nat}
    (hlo : 3 ≤ k) (hhi : k ≤ 5) :
    (repEnums ctors).findConstructor? objBodyMEnumName (arityCtorName k) =
      some { name := arityCtorName k, fields := .field :: List.replicate k valTy } := by
  have hk : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk with rfl | rfl | rfl
  · simp [arityCtorName_three]
  · simp [arityCtorName_four]
  · simp [arityCtorName_five]

@[simp] theorem repEnums_findConstructor_bodyL_shell (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).findConstructor? objBodyLEnumName "Shell" =
      some { name := "Shell", fields := [] } := rfl

private theorem largePayloadCtorDecls_find? :
    ∀ (ks : List Nat) (k : Nat), k ∈ ks →
      (ks.map fun j =>
        ({ name := arityCtorName j, fields := .field :: List.replicate j valTy } :
          MutConstructorDecl)).find? (·.name == arityCtorName k) =
        some { name := arityCtorName k, fields := .field :: List.replicate k valTy }
  | [], _, hk => absurd hk List.not_mem_nil
  | x :: xs, k, hk => by
    simp only [List.map_cons, List.find?_cons]
    by_cases hxk : x = k
    · subst hxk
      simp
    · have hne : arityCtorName x ≠ arityCtorName k :=
        fun heq => hxk (arityCtorName_inj heq)
      have hbeq : (arityCtorName x == arityCtorName k) = false := beq_false_of_ne hne
      rw [hbeq]
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact absurd rfl hxk
      · exact largePayloadCtorDecls_find? xs k hmem

theorem repEnums_findConstructor_bodyL {ctors : List IxCC.Lam.CtorInfo} {k : Nat}
    (hk : k ∈ largeArities ctors) :
    (repEnums ctors).findConstructor? objBodyLEnumName (arityCtorName k) =
      some { name := arityCtorName k, fields := .field :: List.replicate k valTy } := by
  unfold MutDeclarations.findConstructor?
  rw [repEnums_findEnum_objBodyL]
  simp only [bind, Option.bind, objBodyLDecl, largePayloadCtorDecls, List.find?_cons]
  have hneShell : ("Shell" == arityCtorName k) = false :=
    beq_false_of_ne (Ne.symm (arityCtorName_ne_shell k))
  rw [hneShell]
  exact largePayloadCtorDecls_find? (largeArities ctors) k hk

theorem repEnums_findConstructor_bodyL_of_mem {ctors : List IxCC.Lam.CtorInfo}
    {info : IxCC.Lam.CtorInfo} (hmem : info ∈ ctors) (h6 : 6 ≤ info.arity) :
    (repEnums ctors).findConstructor? objBodyLEnumName (arityCtorName info.arity) =
      some { name := arityCtorName info.arity,
             fields := .field :: List.replicate info.arity valTy } :=
  repEnums_findConstructor_bodyL (mem_largeArities_iff.mpr ⟨h6, info, hmem, rfl⟩)

@[simp] theorem repEnums_findConstructor_bodyOf_shell (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) :
    (repEnums ctors).findConstructor? (objBodyEnumNameOf sc) "Shell" =
      some { name := "Shell", fields := [] } := by
  cases sc <;> rfl

theorem repEnums_findConstructor_bodyOf {ctors : List IxCC.Lam.CtorInfo}
    {info : IxCC.Lam.CtorInfo} (hmem : info ∈ ctors) (hpos : info.arity > 0) :
    (repEnums ctors).findConstructor? (objBodyEnumNameOf (sizeClassOfArity info.arity))
        (arityCtorName info.arity) =
      some { name := arityCtorName info.arity,
             fields := .field :: List.replicate info.arity valTy } := by
  unfold sizeClassOfArity
  split
  · exact repEnums_findConstructor_bodyS (by omega) ‹_›
  · split
    · exact repEnums_findConstructor_bodyM (by omega) ‹_›
    · exact repEnums_findConstructor_bodyL_of_mem hmem (by omega)

theorem repEnums_findConstructor_bodyOf_getElem? {ctors : List IxCC.Lam.CtorInfo} {idx : Nat}
    {info : IxCC.Lam.CtorInfo} (hget : ctors[idx]? = some info) (hpos : info.arity > 0) :
    (repEnums ctors).findConstructor? (objBodyEnumNameOf (sizeClassOfArity info.arity))
        (arityCtorName info.arity) =
      some { name := arityCtorName info.arity,
             fields := .field :: List.replicate info.arity valTy } :=
  repEnums_findConstructor_bodyOf (List.mem_of_getElem? hget) hpos

/-! ## Validity and Inline Layout Proofs for `repEnums` -/

private theorem duplicateName_none_of_nodup :
    ∀ (xs seen : List String), xs.Nodup → (∀ x ∈ xs, x ∉ seen) →
      Aiur.duplicateName xs seen = none
  | [], _, _, _ => rfl
  | x :: xs, seen, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    have hx : x ∉ seen := hdisj x List.mem_cons_self
    simp only [Aiur.duplicateName, hx, ↓reduceIte]
    apply duplicateName_none_of_nodup xs (x :: seen) hnd.2
    intro y hy
    simp only [List.mem_cons, not_or]
    exact ⟨fun heq => hnd.1 (heq ▸ hy), hdisj y (List.mem_cons_of_mem x hy)⟩

private theorem checkNames_optCellSTy (ctors : List IxCC.Lam.CtorInfo) :
    optCellSTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, optCellSTy]

private theorem checkNames_optCellMTy (ctors : List IxCC.Lam.CtorInfo) :
    optCellMTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, optCellMTy]

private theorem checkNames_optCellLTy (ctors : List IxCC.Lam.CtorInfo) :
    optCellLTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, optCellLTy]

private theorem checkNames_optCellTy (ctors : List IxCC.Lam.CtorInfo) :
    optCellTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, optCellTy]

private theorem checkNames_freeListsTy (ctors : List IxCC.Lam.CtorInfo) :
    freeListsTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, freeListsTy, List.forIn_cons, List.forIn_nil,
    checkNames_optCellSTy, checkNames_optCellMTy, checkNames_optCellLTy,
    bind, Except.bind, pure, Except.pure]

private theorem checkNames_valTy (ctors : List IxCC.Lam.CtorInfo) :
    valTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, valTy]

private theorem checkNames_mutValSliceTy (ctors : List IxCC.Lam.CtorInfo) :
    mutValSliceTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, mutValSliceTy, valTy]

private theorem checkNames_objBodySTy (ctors : List IxCC.Lam.CtorInfo) :
    objBodySTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, objBodySTy]

private theorem checkNames_objBodyMTy (ctors : List IxCC.Lam.CtorInfo) :
    objBodyMTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, objBodyMTy]

private theorem checkNames_objBodyLTy (ctors : List IxCC.Lam.CtorInfo) :
    objBodyLTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, objBodyLTy]

private theorem checkNames_cellSTy (ctors : List IxCC.Lam.CtorInfo) :
    cellSTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, cellSTy]

private theorem checkNames_cellMTy (ctors : List IxCC.Lam.CtorInfo) :
    cellMTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, cellMTy]

private theorem checkNames_cellLTy (ctors : List IxCC.Lam.CtorInfo) :
    cellLTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, cellLTy]

private theorem checkNames_mutCellSTy (ctors : List IxCC.Lam.CtorInfo) :
    mutCellSTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, mutCellSTy, cellSTy]

private theorem checkNames_mutCellMTy (ctors : List IxCC.Lam.CtorInfo) :
    mutCellMTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, mutCellMTy, cellMTy]

private theorem checkNames_mutCellLTy (ctors : List IxCC.Lam.CtorInfo) :
    mutCellLTy.checkNames (repEnums ctors) = .ok () := by
  simp [MutTy.checkNames, mutCellLTy, cellLTy]

private theorem forIn_yield_ok {α ε : Type} {f : α → PUnit → Except ε (ForInStep PUnit)} :
    ∀ (xs : List α), (∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) →
      forIn xs PUnit.unit f = .ok PUnit.unit
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hrest := forIn_yield_ok xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simpa [List.forIn_cons, hx, bind, Except.bind] using hrest

private theorem checkMutEnum_optCellS (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) optCellSDecl = .ok () := by
  unfold checkMutEnum
  simp [optCellSDecl, optCellSEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    checkNames_mutCellSTy, bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_optCellM (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) optCellMDecl = .ok () := by
  unfold checkMutEnum
  simp [optCellMDecl, optCellMEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    checkNames_mutCellMTy, bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_optCellL (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) optCellLDecl = .ok () := by
  unfold checkMutEnum
  simp [optCellLDecl, optCellLEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    checkNames_mutCellLTy, bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_optCell (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) optCellDecl = .ok () := by
  unfold checkMutEnum
  simp [optCellDecl, optCellEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    checkNames_mutCellSTy, checkNames_mutCellMTy, checkNames_mutCellLTy,
    bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_val (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) valDecl = .ok () := by
  unfold checkMutEnum
  simp [valDecl, valEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_mutCellSTy, checkNames_mutCellMTy, checkNames_mutCellLTy,
    bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_objBodyS (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) objBodySDecl = .ok () := by
  unfold checkMutEnum
  simp [objBodySDecl, objBodySEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_mutValSliceTy, checkNames_valTy,
    bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_objBodyM (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) objBodyMDecl = .ok () := by
  unfold checkMutEnum
  simp [objBodyMDecl, objBodyMEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_valTy, bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_objBodyL (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) (objBodyLDecl ctors) = .ok () := by
  have hnodup : ((objBodyLDecl ctors).constructors.map MutConstructorDecl.name).Nodup := by
    simp only [objBodyLDecl, largePayloadCtorDecls, List.map_cons, List.map_map,
      Function.comp_def, List.nodup_cons]
    refine ⟨?_, (largeArities_nodup ctors).map (fun _ _ h => arityCtorName_inj h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    exact arityCtorName_ne_shell k hk
  have hdup : Aiur.duplicateName
      ((objBodyLDecl ctors).constructors.map MutConstructorDecl.name) [] = none :=
    duplicateName_none_of_nodup _ [] hnodup (fun _ _ => List.not_mem_nil)
  have hne : (objBodyLDecl ctors).name ≠ "Field" := by
    change objBodyLEnumName ≠ "Field"
    decide
  have hneEmpty : (objBodyLDecl ctors).constructors.isEmpty = false := rfl
  unfold checkMutEnum
  simp only [hne, ↓reduceIte, hneEmpty, Bool.false_eq_true, hdup,
    bind, Except.bind, pure, Except.pure]
  have hloop :
      forIn (m := Except Aiur.DeclError) (objBodyLDecl ctors).constructors PUnit.unit
        (fun ctor _ => do
          for type in ctor.fields do type.checkNames (repEnums ctors)
          pure (ForInStep.yield PUnit.unit)) = .ok () := by
    apply forIn_yield_ok
    intro ctor hctor
    have hinner :
        forIn (m := Except Aiur.DeclError) ctor.fields PUnit.unit
          (fun ty _ => do ty.checkNames (repEnums ctors); pure (ForInStep.yield PUnit.unit)) =
          .ok () := by
      apply forIn_yield_ok
      intro ty hty
      simp only [objBodyLDecl, largePayloadCtorDecls, List.mem_cons, List.mem_map] at hctor
      rcases hctor with rfl | ⟨k, _, rfl⟩
      · simp at hty
      · rcases List.mem_cons.mp hty with rfl | hrep
        · simp [MutTy.checkNames, bind, Except.bind, pure, Except.pure]
        · rw [List.eq_of_mem_replicate hrep]
          simp [checkNames_valTy, bind, Except.bind, pure, Except.pure]
    simp only [bind, Except.bind, pure, Except.pure] at hinner ⊢
    rw [hinner]
  simp only [bind, Except.bind, pure, Except.pure] at hloop ⊢
  rw [hloop]

private theorem checkMutEnum_cellS (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) cellSDecl = .ok () := by
  unfold checkMutEnum
  simp [cellSDecl, cellSEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_objBodySTy, checkNames_optCellSTy,
    bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_cellM (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) cellMDecl = .ok () := by
  unfold checkMutEnum
  simp [cellMDecl, cellMEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_objBodyMTy, checkNames_optCellMTy,
    bind, Except.bind, pure, Except.pure]

private theorem checkMutEnum_cellL (ctors : List IxCC.Lam.CtorInfo) :
    checkMutEnum (repEnums ctors) cellLDecl = .ok () := by
  unfold checkMutEnum
  simp [cellLDecl, cellLEnumName, Aiur.duplicateName, List.forIn_cons, List.forIn_nil,
    MutTy.checkNames, checkNames_objBodyLTy, checkNames_optCellLTy,
    bind, Except.bind, pure, Except.pure]

private def optCellSLayout : MutLayout :=
  .enum optCellSEnumName [
    ("None", .tuple []),
    ("Some", .tuple [.mutPtr cellSTy])
  ]

private def optCellMLayout : MutLayout :=
  .enum optCellMEnumName [
    ("None", .tuple []),
    ("Some", .tuple [.mutPtr cellMTy])
  ]

private def optCellLLayout : MutLayout :=
  .enum optCellLEnumName [
    ("None", .tuple []),
    ("Some", .tuple [.mutPtr cellLTy])
  ]

private def optCellLayout : MutLayout :=
  .enum optCellEnumName [
    ("None", .tuple []),
    ("SomeS", .tuple [.mutPtr cellSTy]),
    ("SomeM", .tuple [.mutPtr cellMTy]),
    ("SomeL", .tuple [.mutPtr cellLTy])
  ]

private def valLayout : MutLayout :=
  .enum valEnumName [
    ("N", .tuple [.field, .field]),
    ("E", .tuple []),
    ("C0", .tuple [.field]),
    ("Arr0", .tuple []),
    ("PS", .tuple [.mutPtr cellSTy]),
    ("PM", .tuple [.mutPtr cellMTy]),
    ("PL", .tuple [.mutPtr cellLTy])
  ]

private def objBodySLayout : MutLayout :=
  .enum objBodySEnumName [
    ("Shell", .tuple []),
    ("Arr", .tuple [.field, .mutSlice valTy]),
    ("A1", .tuple [.field, valLayout]),
    ("A2", .tuple [.field, valLayout, valLayout])
  ]

private def objBodyMLayout : MutLayout :=
  .enum objBodyMEnumName [
    ("Shell", .tuple []),
    ("A3", .tuple (.field :: List.replicate 3 valLayout)),
    ("A4", .tuple (.field :: List.replicate 4 valLayout)),
    ("A5", .tuple (.field :: List.replicate 5 valLayout))
  ]

private def objBodyLLayout (ctors : List IxCC.Lam.CtorInfo) : MutLayout :=
  .enum objBodyLEnumName
    (("Shell", .tuple []) ::
      (largeArities ctors).map fun k =>
        (arityCtorName k, .tuple (.field :: List.replicate k valLayout)))

private def cellSLayout : MutLayout :=
  .enum cellSEnumName [
    ("Live", .tuple [.field, objBodySLayout]),
    ("Free", .tuple [optCellSLayout])
  ]

private def cellMLayout : MutLayout :=
  .enum cellMEnumName [
    ("Live", .tuple [.field, objBodyMLayout]),
    ("Free", .tuple [optCellMLayout])
  ]

private def cellLLayout (ctors : List IxCC.Lam.CtorInfo) : MutLayout :=
  .enum cellLEnumName [
    ("Live", .tuple [.field, objBodyLLayout ctors]),
    ("Free", .tuple [optCellLLayout])
  ]

private theorem expand_field (decls : MutDeclarations) (d : Nat) :
    decls.expand d .field = .ok .field := by
  cases d <;> simp [MutDeclarations.expand, MutTy.layoutWith]

private theorem expand_mutPtr (decls : MutDeclarations) (d : Nat) (t : MutTy) :
    decls.expand d (.mutPtr t) = .ok (.mutPtr t) := by
  cases d <;> simp [MutDeclarations.expand, MutTy.layoutWith]

private theorem expand_mutSlice (decls : MutDeclarations) (d : Nat) (t : MutTy) :
    decls.expand d (.mutSlice t) = .ok (.mutSlice t) := by
  cases d <;> simp [MutDeclarations.expand, MutTy.layoutWith]

private theorem expand_optCellSTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 1) optCellSTy = .ok optCellSLayout := by
  simp [MutDeclarations.expand, MutTy.layoutWith, optCellSTy, optCellSDecl, optCellSLayout,
    mutCellSTy, expand_mutPtr, List.mapM_cons, List.mapM_nil,
    bind, Except.bind, pure, Except.pure]

private theorem expand_optCellMTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 1) optCellMTy = .ok optCellMLayout := by
  simp [MutDeclarations.expand, MutTy.layoutWith, optCellMTy, optCellMDecl, optCellMLayout,
    mutCellMTy, expand_mutPtr, List.mapM_cons, List.mapM_nil,
    bind, Except.bind, pure, Except.pure]

private theorem expand_optCellLTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 1) optCellLTy = .ok optCellLLayout := by
  simp [MutDeclarations.expand, MutTy.layoutWith, optCellLTy, optCellLDecl, optCellLLayout,
    mutCellLTy, expand_mutPtr, List.mapM_cons, List.mapM_nil,
    bind, Except.bind, pure, Except.pure]

private theorem expand_optCellTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 1) optCellTy = .ok optCellLayout := by
  simp [MutDeclarations.expand, MutTy.layoutWith, optCellTy, optCellDecl, optCellLayout,
    mutCellSTy, mutCellMTy, mutCellLTy, expand_mutPtr, List.mapM_cons, List.mapM_nil,
    bind, Except.bind, pure, Except.pure]

private theorem expand_valTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 1) valTy = .ok valLayout := by
  simp [MutDeclarations.expand, MutTy.layoutWith, valTy, valDecl, valLayout,
    mutCellSTy, mutCellMTy, mutCellLTy, expand_field, expand_mutPtr,
    List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure]

private theorem expand_objBodySTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 2) objBodySTy = .ok objBodySLayout := by
  have hf := expand_field (repEnums ctors) (d + 1)
  have hs := expand_mutSlice (repEnums ctors) (d + 1) valTy
  have hv := expand_valTy ctors d
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, objBodySTy, repEnums_findEnum_objBodyS, objBodySDecl,
    objBodySLayout, mutValSliceTy, List.mapM_cons, List.mapM_nil, hf, hs, hv,
    bind, Except.bind, pure, Except.pure]

private theorem expand_objBodyMTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 2) objBodyMTy = .ok objBodyMLayout := by
  have hf := expand_field (repEnums ctors) (d + 1)
  have hv := expand_valTy ctors d
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, objBodyMTy, repEnums_findEnum_objBodyM, objBodyMDecl,
    objBodyMLayout, List.replicate_succ, List.replicate_zero, List.mapM_cons, List.mapM_nil,
    hf, hv, bind, Except.bind, pure, Except.pure]

private theorem mapM_expand_replicate_valTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    ∀ (k : Nat),
      (List.replicate k valTy).mapM ((repEnums ctors).expand (d + 1)) =
        .ok (List.replicate k valLayout)
  | 0 => rfl
  | k + 1 => by
    simp [List.replicate_succ, List.mapM_cons, expand_valTy,
      mapM_expand_replicate_valTy ctors d k, bind, Except.bind, pure, Except.pure]

private theorem expand_objBodyLTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 2) objBodyLTy = .ok (objBodyLLayout ctors) := by
  let step : MutConstructorDecl → Except Aiur.DeclError (String × MutLayout) := fun ctor => do
    return (ctor.name, MutLayout.tuple (← ctor.fields.mapM ((repEnums ctors).expand (d + 1))))
  have hmap : ∀ (ks : List Nat),
      (ks.map fun k =>
        ({ name := arityCtorName k, fields := .field :: List.replicate k valTy } :
          MutConstructorDecl)).mapM step =
        .ok (ks.map fun k =>
          (arityCtorName k, MutLayout.tuple (.field :: List.replicate k valLayout))) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have hstep : step { name := arityCtorName k, fields := .field :: List.replicate k valTy } =
          .ok (arityCtorName k, MutLayout.tuple (.field :: List.replicate k valLayout)) := by
        simp [step, List.mapM_cons, expand_field, mapM_expand_replicate_valTy,
          bind, Except.bind, pure, Except.pure]
      simp [List.map_cons, List.mapM_cons, hstep, ih, bind, Except.bind, pure, Except.pure]
  have hshell : step { name := "Shell", fields := [] } = .ok ("Shell", .tuple []) := rfl
  have hall : (objBodyLDecl ctors).constructors.mapM step =
      .ok (("Shell", .tuple []) ::
        (largeArities ctors).map fun k =>
          (arityCtorName k, MutLayout.tuple (.field :: List.replicate k valLayout))) := by
    simp only [objBodyLDecl, largePayloadCtorDecls, List.mapM_cons, hshell, hmap,
      bind, Except.bind, pure, Except.pure]
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, objBodyLTy, repEnums_findEnum_objBodyL]
  change (do
    let constructors ← (objBodyLDecl ctors).constructors.mapM step
    return MutLayout.enum objBodyLEnumName constructors) = _
  rw [hall]
  rfl

private theorem expand_cellSTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 3) cellSTy = .ok cellSLayout := by
  have hopt : (repEnums ctors).expand (d + 2) optCellSTy = .ok optCellSLayout :=
    expand_optCellSTy ctors (d + 1)
  have hbody : (repEnums ctors).expand (d + 2) objBodySTy = .ok objBodySLayout :=
    expand_objBodySTy ctors d
  have hfield : (repEnums ctors).expand (d + 2) .field = .ok .field :=
    expand_field (repEnums ctors) (d + 2)
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, cellSTy, repEnums_findEnum_cellS, cellSDecl, cellSLayout,
    List.mapM_cons, List.mapM_nil, hfield, hbody, hopt, bind, Except.bind, pure, Except.pure]

private theorem expand_cellMTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 3) cellMTy = .ok cellMLayout := by
  have hopt : (repEnums ctors).expand (d + 2) optCellMTy = .ok optCellMLayout :=
    expand_optCellMTy ctors (d + 1)
  have hbody : (repEnums ctors).expand (d + 2) objBodyMTy = .ok objBodyMLayout :=
    expand_objBodyMTy ctors d
  have hfield : (repEnums ctors).expand (d + 2) .field = .ok .field :=
    expand_field (repEnums ctors) (d + 2)
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, cellMTy, repEnums_findEnum_cellM, cellMDecl, cellMLayout,
    List.mapM_cons, List.mapM_nil, hfield, hbody, hopt, bind, Except.bind, pure, Except.pure]

private theorem expand_cellLTy (ctors : List IxCC.Lam.CtorInfo) (d : Nat) :
    (repEnums ctors).expand (d + 3) cellLTy = .ok (cellLLayout ctors) := by
  have hopt : (repEnums ctors).expand (d + 2) optCellLTy = .ok optCellLLayout :=
    expand_optCellLTy ctors (d + 1)
  have hbody : (repEnums ctors).expand (d + 2) objBodyLTy = .ok (objBodyLLayout ctors) :=
    expand_objBodyLTy ctors d
  have hfield : (repEnums ctors).expand (d + 2) .field = .ok .field :=
    expand_field (repEnums ctors) (d + 2)
  unfold MutDeclarations.expand
  simp only [MutTy.layoutWith, cellLTy, repEnums_findEnum_cellL, cellLDecl, cellLLayout,
    List.mapM_cons, List.mapM_nil, hfield, hbody, hopt, bind, Except.bind, pure, Except.pure]

private theorem layout_optCellSTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout optCellSTy = .ok optCellSLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_optCellSTy]
  exact expand_optCellSTy ctors 11

private theorem layout_optCellMTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout optCellMTy = .ok optCellMLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_optCellMTy]
  exact expand_optCellMTy ctors 11

private theorem layout_optCellLTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout optCellLTy = .ok optCellLLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_optCellLTy]
  exact expand_optCellLTy ctors 11

private theorem layout_optCellTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout optCellTy = .ok optCellLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_optCellTy]
  exact expand_optCellTy ctors 11

private theorem layout_freeListsTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout freeListsTy =
      .ok (.tuple [optCellSLayout, optCellMLayout, optCellLLayout]) := by
  unfold MutDeclarations.layout
  rw [checkNames_freeListsTy]
  have hs : (repEnums ctors).expand 12 optCellSTy = .ok optCellSLayout :=
    expand_optCellSTy ctors 11
  have hm : (repEnums ctors).expand 12 optCellMTy = .ok optCellMLayout :=
    expand_optCellMTy ctors 11
  have hl : (repEnums ctors).expand 12 optCellLTy = .ok optCellLLayout :=
    expand_optCellLTy ctors 11
  change (repEnums ctors).expand 12 (.tuple [optCellSTy, optCellMTy, optCellLTy]) = _
  unfold MutDeclarations.expand at hs hm hl ⊢
  simp only [MutTy.layoutWith, List.mapM_cons, List.mapM_nil]
  rw [hs, hm, hl]
  rfl

private theorem layout_valTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout valTy = .ok valLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_valTy]
  exact expand_valTy ctors 11

private theorem layout_objBodySTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout objBodySTy = .ok objBodySLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_objBodySTy]
  exact expand_objBodySTy ctors 10

private theorem layout_objBodyMTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout objBodyMTy = .ok objBodyMLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_objBodyMTy]
  exact expand_objBodyMTy ctors 10

private theorem layout_objBodyLTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout objBodyLTy = .ok (objBodyLLayout ctors) := by
  unfold MutDeclarations.layout
  rw [checkNames_objBodyLTy]
  exact expand_objBodyLTy ctors 10

private theorem layout_cellSTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout cellSTy = .ok cellSLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_cellSTy]
  exact expand_cellSTy ctors 9

private theorem layout_cellMTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout cellMTy = .ok cellMLayout := by
  unfold MutDeclarations.layout
  rw [checkNames_cellMTy]
  exact expand_cellMTy ctors 9

private theorem layout_cellLTy (ctors : List IxCC.Lam.CtorInfo) :
    (repEnums ctors).layout cellLTy = .ok (cellLLayout ctors) := by
  unfold MutDeclarations.layout
  rw [checkNames_cellLTy]
  exact expand_cellLTy ctors 9

/-- For every constructor table `ctors`, `repEnums ctors` passes `checkMutDeclarations`:
unique enum and constructor names, known field types, and finite inline layouts. -/
theorem repEnums_valid (ctors : List IxCC.Lam.CtorInfo) :
    checkMutDeclarations (repEnums ctors) = .ok () := by
  have hdup : Aiur.duplicateName ((repEnums ctors).map MutEnumDecl.name) [] = none := rfl
  unfold checkMutDeclarations
  rw [hdup]
  simp only [bind, Except.bind, pure, Except.pure]
  have hfor1 :
      forIn (m := Except Aiur.DeclError) (repEnums ctors) PUnit.unit
        (fun decl _ => do
          checkMutEnum (repEnums ctors) decl
          pure (ForInStep.yield PUnit.unit)) = .ok () := by
    apply forIn_yield_ok
    intro decl hdecl
    simp only [repEnums, List.mem_cons, List.not_mem_nil, or_false] at hdecl
    rcases hdecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [checkMutEnum_optCellS, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_optCellM, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_optCellL, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_optCell, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_val, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_objBodyS, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_objBodyM, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_objBodyL, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_cellS, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_cellM, bind, Except.bind, pure, Except.pure]
    · simp [checkMutEnum_cellL, bind, Except.bind, pure, Except.pure]
  have hfor2 :
      forIn (m := Except Aiur.DeclError) (repEnums ctors) PUnit.unit
        (fun decl _ => do
          let _ ← (repEnums ctors).layout (.enum decl.name)
          pure (ForInStep.yield PUnit.unit)) = .ok () := by
    apply forIn_yield_ok
    intro decl hdecl
    simp only [repEnums, List.mem_cons, List.not_mem_nil, or_false] at hdecl
    rcases hdecl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show MutTy.enum optCellSDecl.name = optCellSTy from rfl, layout_optCellSTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum optCellMDecl.name = optCellMTy from rfl, layout_optCellMTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum optCellLDecl.name = optCellLTy from rfl, layout_optCellLTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum optCellDecl.name = optCellTy from rfl, layout_optCellTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum valDecl.name = valTy from rfl, layout_valTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum objBodySDecl.name = objBodySTy from rfl, layout_objBodySTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum objBodyMDecl.name = objBodyMTy from rfl, layout_objBodyMTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum (objBodyLDecl ctors).name = objBodyLTy from rfl, layout_objBodyLTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum cellSDecl.name = cellSTy from rfl, layout_cellSTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum cellMDecl.name = cellMTy from rfl, layout_cellMTy,
        bind, Except.bind, pure, Except.pure]
    · simp only [show MutTy.enum cellLDecl.name = cellLTy from rfl, layout_cellLTy,
        bind, Except.bind, pure, Except.pure]
  simp only [bind, Except.bind, pure, Except.pure] at hfor1 hfor2 ⊢
  rw [hfor1, hfor2]

/-- Certified inline field widths for the fixed-width representation types. -/
theorem repEnums_val_width (ctors : List IxCC.Lam.CtorInfo) :
    ∃ l, (repEnums ctors).layout valTy = .ok l ∧ l.width = 3 :=
  ⟨valLayout, layout_valTy ctors, by simp [valLayout, MutLayout.width, MutLayout.tagWidth]⟩

theorem repEnums_optCell_width (ctors : List IxCC.Lam.CtorInfo) :
    ∃ l, (repEnums ctors).layout optCellTy = .ok l ∧ l.width = 2 :=
  ⟨optCellLayout, layout_optCellTy ctors, by simp [optCellLayout, MutLayout.width, MutLayout.tagWidth]⟩

theorem repEnums_freeLists_width (ctors : List IxCC.Lam.CtorInfo) :
    ∃ l, (repEnums ctors).layout freeListsTy = .ok l ∧ l.width = 6 :=
  ⟨.tuple [optCellSLayout, optCellMLayout, optCellLLayout], layout_freeListsTy ctors,
    by simp [optCellSLayout, optCellMLayout, optCellLLayout, MutLayout.width, MutLayout.tagWidth]⟩

theorem repEnums_objBodyS_width (ctors : List IxCC.Lam.CtorInfo) :
    ∃ l, (repEnums ctors).layout objBodySTy = .ok l ∧ l.width = 8 :=
  ⟨objBodySLayout, layout_objBodySTy ctors,
    by simp [objBodySLayout, valLayout, MutLayout.width, MutLayout.tagWidth]⟩

theorem repEnums_cellS_width (ctors : List IxCC.Lam.CtorInfo) :
    ∃ l, (repEnums ctors).layout cellSTy = .ok l ∧ l.width = 10 :=
  ⟨cellSLayout, layout_cellSTy ctors,
    by simp [cellSLayout, objBodySLayout, optCellSLayout, valLayout,
      MutLayout.width, MutLayout.tagWidth]⟩

theorem repEnums_objBodyM_width (ctors : List IxCC.Lam.CtorInfo) :
    ∃ l, (repEnums ctors).layout objBodyMTy = .ok l ∧ l.width = 17 :=
  ⟨objBodyMLayout, layout_objBodyMTy ctors,
    by simp [objBodyMLayout, valLayout, MutLayout.width, MutLayout.tagWidth]⟩

theorem repEnums_cellM_width (ctors : List IxCC.Lam.CtorInfo) :
    ∃ l, (repEnums ctors).layout cellMTy = .ok l ∧ l.width = 19 :=
  ⟨cellMLayout, layout_cellMTy ctors,
    by simp [cellMLayout, objBodyMLayout, optCellMLayout, valLayout,
      MutLayout.width, MutLayout.tagWidth]⟩

theorem repEnums_cellL_width_of_no_large {ctors : List IxCC.Lam.CtorInfo}
    (h : largeArities ctors = []) :
    ∃ l, (repEnums ctors).layout cellLTy = .ok l ∧ l.width = 3 := by
  refine ⟨cellLLayout ctors, layout_cellLTy ctors, ?_⟩
  simp [cellLLayout, objBodyLLayout, optCellLLayout, h, MutLayout.width, MutLayout.tagWidth]

/-! ## Structural Predicates for Generated Mutable Aiur Code -/

/-- True iff `expr` contains no immutable heap operations (`.store` or `.load`). -/
def noImmutablePtrs {α : Type} : MutExpr α → Bool
  | .store _ | .load _ => false
  | .literal _ | .var _ => true
  | .tuple items | .construct _ _ items | .call _ items =>
      (items.map noImmutablePtrs).all id
  | .project value _ | .alloc value | .read value | .sliceLen value
  | .neg value | .hint _ value _ =>
      noImmutablePtrs value
  | .letValue _ value body | .write value body | .allocSlice value body
  | .sliceRead value body | .binary _ value body
  | .assertEq _ value body | .ptrEq value body | .mutPtrEq value body =>
      noImmutablePtrs value && noImmutablePtrs body
  | .sliceWrite a b c | .sliceSub a b c =>
      noImmutablePtrs a && noImmutablePtrs b && noImmutablePtrs c
  | .matchValue scrutinee arms =>
      noImmutablePtrs scrutinee && (arms.map fun arm => noImmutablePtrs arm.2).all id
termination_by expr => sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | cases arm; simp_all only [Prod.mk.sizeOf_spec]; omega

@[simp] theorem noImmutablePtrs_literal {α : Type} (v : α) :
    noImmutablePtrs (.literal v) = true := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_var {α : Type} (x : String) :
    noImmutablePtrs (.var x : MutExpr α) = true := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_tuple {α : Type} (xs : List (MutExpr α)) :
    noImmutablePtrs (.tuple xs) = true ↔ ∀ x ∈ xs, noImmutablePtrs x = true := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_construct {α : Type} (e c : String) (xs : List (MutExpr α)) :
    noImmutablePtrs (.construct e c xs) = true ↔ ∀ x ∈ xs, noImmutablePtrs x = true := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_call {α : Type} (f : String) (xs : List (MutExpr α)) :
    noImmutablePtrs (.call f xs) = true ↔ ∀ x ∈ xs, noImmutablePtrs x = true := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_project {α : Type} (v : MutExpr α) (i : Nat) :
    noImmutablePtrs (.project v i) = noImmutablePtrs v := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_alloc {α : Type} (v : MutExpr α) :
    noImmutablePtrs (.alloc v) = noImmutablePtrs v := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_read {α : Type} (v : MutExpr α) :
    noImmutablePtrs (.read v) = noImmutablePtrs v := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_write {α : Type} (p v : MutExpr α) :
    noImmutablePtrs (.write p v) = (noImmutablePtrs p && noImmutablePtrs v) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_allocSlice {α : Type} (init len : MutExpr α) :
    noImmutablePtrs (.allocSlice init len) = (noImmutablePtrs init && noImmutablePtrs len) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceLen {α : Type} (s : MutExpr α) :
    noImmutablePtrs (.sliceLen s) = noImmutablePtrs s := by simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceRead {α : Type} (s idx : MutExpr α) :
    noImmutablePtrs (.sliceRead s idx) = (noImmutablePtrs s && noImmutablePtrs idx) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceWrite {α : Type} (s idx v : MutExpr α) :
    noImmutablePtrs (.sliceWrite s idx v) =
      (noImmutablePtrs s && noImmutablePtrs idx && noImmutablePtrs v) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_sliceSub {α : Type} (s a l : MutExpr α) :
    noImmutablePtrs (.sliceSub s a l) =
      (noImmutablePtrs s && noImmutablePtrs a && noImmutablePtrs l) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_letValue {α : Type} (p : MutPattern α) (v b : MutExpr α) :
    noImmutablePtrs (.letValue p v b) = (noImmutablePtrs v && noImmutablePtrs b) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_binary {α : Type} (op : Aiur.BinOp) (l r : MutExpr α) :
    noImmutablePtrs (.binary op l r) = (noImmutablePtrs l && noImmutablePtrs r) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_assertEq {α : Type} (a : Aiur.Assertion) (l r : MutExpr α) :
    noImmutablePtrs (.assertEq a l r) = (noImmutablePtrs l && noImmutablePtrs r) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_neg {α : Type} (v : MutExpr α) :
    noImmutablePtrs (.neg v) = noImmutablePtrs v := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_ptrEq {α : Type} (l r : MutExpr α) :
    noImmutablePtrs (.ptrEq l r) = (noImmutablePtrs l && noImmutablePtrs r) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_mutPtrEq {α : Type} (l r : MutExpr α) :
    noImmutablePtrs (.mutPtrEq l r) = (noImmutablePtrs l && noImmutablePtrs r) := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_hint {α : Type} (ty : MutTy) (k : MutExpr α) (ch : String) :
    noImmutablePtrs (.hint ty k ch) = noImmutablePtrs k := by
  simp [noImmutablePtrs]

@[simp] theorem noImmutablePtrs_matchValue {α : Type} (s : MutExpr α)
    (arms : List (MutPattern α × MutExpr α)) :
    noImmutablePtrs (.matchValue s arms) = true ↔
      noImmutablePtrs s = true ∧ ∀ arm ∈ arms, noImmutablePtrs arm.2 = true := by
  simp [noImmutablePtrs]

end IxCCAiur.Mutable
