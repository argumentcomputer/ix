module

public import IxCK.Kernel.Inductives.BlockParts
import all Init.Util

@[expose] public section

/-!
# Gate G3 & Gate G4: Lean's syntactic `elim_nested_inductive_fn` worklist (`NestedAux`)

Implements Lean `v4.34.1`'s exact syntactic auxiliary-type discovery BFS worklist
(`inductive.cpp:1023-1178`) over the stored environment (`find?`) using
`IndCaps.{all, nparams, ctors}` and Géran `Level.isEquiv`:

* **Gate G3**: derives the exact ordered list `A_L` of auxiliary container classes
  from the block's constructors in stored order:
  - pre-order `replace` (no descent into a replaced occurrence);
  - rejects (`.invalid`) when a container's parameter arguments mention a local
    binder inside the constructor telescope (`IC:1052-1053`);
  - copies every member of the container's `IndCaps.all` in order (`IC:1100-1127`);
  - deduplicates `(I, us, ds)` modulo `Expr.resetMeta` and Géran `Level.isEquiv`;
  - compares the input recursor family's outside motive classes against `A_L` as
    an **ordered list** (declining `.notImplemented` on Gate G3 hazard 2 where
    two input classes collapse under Géran equivalence).
* **Gate G4**: maps any nested container occurrence `(I, us, ds)` to its exact
  class ordinal `k + j` in `A_L`, feeding Lean's exact recursive target classes
  directly into `GenRec` instead of defeq minor-premise matching.
-/

namespace Ix.Kernel

/-- One auxiliary class entry `(I, us, ds)` derived by Lean's syntactic worklist,
where `ds` are scoped at the block's `nP` parameter binders (as loose `bvar`s
`nP - 1, ..., 0` matching `stripPis nP` bodies). -/
structure AuxClassEntry (md : Mode) where
  ind : Key md
  lvls : List Level
  ds : List (Expr md)
  deriving Inhabited

/-- Level-list Géran equivalence (`Level.isEquiv` pairwise). -/
def levelListEquiv : List Level → List Level → Bool
  | [], [] => true
  | l₁ :: ls₁, l₂ :: ls₂ =>
    (Level.isEquiv l₁ l₂ == some true) && levelListEquiv ls₁ ls₂
  | _, _ => false

/-- Syntactic expression equality modulo binder/let metadata (`Expr.resetMeta`)
and Géran level equivalence (`Level.isEquiv`) on `.sort` and `.const`. -/
def exprEqGeran : Expr md → Expr md → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i _, .fvar j _ => i == j
  | .sort u, .sort v => Level.isEquiv u v == some true
  | .const n₁ us₁, .const n₂ us₂ => n₁ == n₂ && levelListEquiv us₁ us₂
  | .app f₁ a₁, .app f₂ a₂ => exprEqGeran f₁ f₂ && exprEqGeran a₁ a₂
  | .lam t₁ b₁ _, .lam t₂ b₂ _ => exprEqGeran t₁ t₂ && exprEqGeran b₁ b₂
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _ => exprEqGeran t₁ t₂ && exprEqGeran b₁ b₂
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _ =>
    exprEqGeran t₁ t₂ && exprEqGeran v₁ v₂ && exprEqGeran b₁ b₂
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ == s₂ && i₁ == i₂ && exprEqGeran e₁ e₂
  | _, _ => false

/-- Syntactic expression equality modulo binder display / let metadata and `fvar` types,
checking `PropWhen` (`m₁.pw == m₂.pw`) and Géran level equivalence (`Level.isEquiv`). -/
def exprEqPW : Expr md → Expr md → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i _, .fvar j _ => i == j
  | .sort u, .sort v => Level.isEquiv u v == some true
  | .const n₁ us₁, .const n₂ us₂ => n₁ == n₂ && levelListEquiv us₁ us₂
  | .app f₁ a₁, .app f₂ a₂ => exprEqPW f₁ f₂ && exprEqPW a₁ a₂
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂ => m₁.pw == m₂.pw && exprEqPW t₁ t₂ && exprEqPW b₁ b₂
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂ => m₁.pw == m₂.pw && exprEqPW t₁ t₂ && exprEqPW b₁ b₂
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _ =>
    exprEqPW t₁ t₂ && exprEqPW v₁ v₂ && exprEqPW b₁ b₂
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ == s₂ && i₁ == i₂ && exprEqPW e₁ e₂
  | _, _ => false

def exprListEqGeran : List (Expr md) → List (Expr md) → Bool
  | [], [] => true
  | x :: xs, y :: ys => exprEqGeran x y && exprListEqGeran xs ys
  | _, _ => false

private theorem levelIsEquiv_refl_true (u : Level) :
    (Level.isEquiv u u == some true) = true := by
  simp [Level.isEquiv]

private theorem levelListEquiv_refl : ∀ us : List Level, levelListEquiv us us = true
  | [] => rfl
  | l :: ls => by
    simp only [levelListEquiv, levelIsEquiv_refl_true, levelListEquiv_refl ls, Bool.and_self]

private theorem exprEqGeran_refl : ∀ e : Expr md, exprEqGeran e e = true
  | .bvar _ => by simp [exprEqGeran]
  | .fvar _ _ => by simp [exprEqGeran]
  | .sort u => by simp [exprEqGeran, levelIsEquiv_refl_true]
  | .const _ us => by simp [exprEqGeran, levelListEquiv_refl]
  | .app f a => by simp [exprEqGeran, exprEqGeran_refl f, exprEqGeran_refl a]
  | .lam t b _ => by simp [exprEqGeran, exprEqGeran_refl t, exprEqGeran_refl b]
  | .forallE t b _ => by simp [exprEqGeran, exprEqGeran_refl t, exprEqGeran_refl b]
  | .letE t v b _ => by
    simp [exprEqGeran, exprEqGeran_refl t, exprEqGeran_refl v, exprEqGeran_refl b]
  | .lit _ => by simp [exprEqGeran]
  | .proj _ _ e => by simp [exprEqGeran, exprEqGeran_refl e]

private theorem exprEqPW_refl : ∀ e : Expr md, exprEqPW e e = true
  | .bvar _ => by simp [exprEqPW]
  | .fvar _ _ => by simp [exprEqPW]
  | .sort u => by simp [exprEqPW, levelIsEquiv_refl_true]
  | .const _ us => by simp [exprEqPW, levelListEquiv_refl]
  | .app f a => by simp [exprEqPW, exprEqPW_refl f, exprEqPW_refl a]
  | .lam t b _ => by simp [exprEqPW, exprEqPW_refl t, exprEqPW_refl b]
  | .forallE t b _ => by simp [exprEqPW, exprEqPW_refl t, exprEqPW_refl b]
  | .letE t v b _ => by
    simp [exprEqPW, exprEqPW_refl t, exprEqPW_refl v, exprEqPW_refl b]
  | .lit _ => by simp [exprEqPW]
  | .proj _ _ e => by simp [exprEqPW, exprEqPW_refl e]

private theorem exprListEqGeran_refl : ∀ xs : List (Expr md), exprListEqGeran xs xs = true
  | [] => rfl
  | x :: xs => by
    simp only [exprListEqGeran, exprEqGeran_refl, exprListEqGeran_refl xs, Bool.and_self]

/-- Pointer-short-circuiting `levelListEquiv`: checks pointer identity on both
the list spine and individual `Level` elements before calling `Level.isEquiv`. -/
def levelListEquivSub :
    (us vs : @& List Level) → { b : Bool // b = levelListEquiv us vs }
  | [], [] => ⟨true, rfl⟩
  | us@(l₁ :: ls₁), vs@(l₂ :: ls₂) =>
    ⟨withPtrEq us vs
      (fun _ =>
        withPtrEq l₁ l₂ (fun _ => Level.isEquiv l₁ l₂ == some true)
          (fun h => by subst h; exact levelIsEquiv_refl_true l₁) &&
        (levelListEquivSub ls₁ ls₂).1)
      (fun h => by
        have hcons : l₁ :: ls₁ = l₂ :: ls₂ := by
          rename_i h1 h2
          exact h1.symm.trans (h.trans h2)
        cases hcons
        simp only [withPtrEq, levelIsEquiv_refl_true, (levelListEquivSub ls₁ ls₁).2,
          levelListEquiv_refl, Bool.and_self]),
     by
       simp only [withPtrEq, (levelListEquivSub ls₁ ls₂).2, levelListEquiv]⟩
  | [], _ :: _ => ⟨false, rfl⟩
  | _ :: _, [] => ⟨false, rfl⟩

/-- Fast pointer-first `levelListEquiv`, proved equal via `levelListEquiv_eq_fast`. -/
@[inline] def levelListEquivFast (us vs : @& List Level) : Bool :=
  (levelListEquivSub us vs).1

@[csimp] theorem levelListEquiv_eq_fast : @levelListEquiv = @levelListEquivFast := by
  funext us vs
  exact (levelListEquivSub us vs).2.symm

/-- Unboxed 3-state result for bounded zero-allocation equality quick passes. -/
inductive QuickEqRes where
  | eq
  | ne
  | overflow

abbrev EqMemo (md : Mode) := Std.HashMap (Expr md × Expr md) Bool

private def EqMemoInv (rel : Expr md → Expr md → Bool) (m : EqMemo md) : Prop :=
  ∀ (k : Expr md × Expr md) (v : Bool), m[k]? = some v → v = rel k.1 k.2

private theorem EqMemoInv.empty (rel : Expr md → Expr md → Bool) :
    EqMemoInv rel (∅ : EqMemo md) := by
  intro k v h
  simp at h

private theorem EqMemoInv.insert {rel : Expr md → Expr md → Bool} {m : EqMemo md}
    (hm : EqMemoInv rel m) {a b : Expr md} {v : Bool} (hv : v = rel a b) :
    EqMemoInv rel (m.insert (a, b) v) := by
  intro k r hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i heq
    have hkeq : (a, b) = k := eq_of_beq heq
    cases hkeq
    cases hk
    exact hv
  · exact hm k r hk

/-- Zero-allocation borrowed quick pass for `exprEqGeran` up to `fuel` nesting
levels, using `Expr.beqMemo` (`withPtrEq` + O(1) `data`/`hashW` guard) at every
node and falling back to memoized DAG traversal only on `.overflow`. -/
@[specialize md] def exprEqGeranQuick {md : Mode} :
    Nat → (@& Expr md) → (@& Expr md) → QuickEqRes
  | fuel, a, b =>
    if Expr.beqMemo a b then .eq
    else match fuel with
    | 0 => .overflow
    | fuel' + 1 =>
      match a with
      | .bvar i =>
        match b with
        | .bvar j => if i == j then .eq else .ne
        | _ => .ne
      | .fvar i _ =>
        match b with
        | .fvar j _ => if i == j then .eq else .ne
        | _ => .ne
      | .sort u =>
        match b with
        | .sort v =>
          if withPtrEq u v (fun _ => Level.isEquiv u v == some true)
            (fun h => by subst h; exact levelIsEquiv_refl_true u) then .eq else .ne
        | _ => .ne
      | .const n₁ us₁ =>
        match b with
        | .const n₂ us₂ => if n₁ == n₂ && levelListEquivFast us₁ us₂ then .eq else .ne
        | _ => .ne
      | .app f₁ a₁ =>
        match b with
        | .app f₂ a₂ =>
          match exprEqGeranQuick fuel' f₁ f₂ with
          | .eq => exprEqGeranQuick fuel' a₁ a₂
          | r => r
        | _ => .ne
      | .lam t₁ b₁ _ =>
        match b with
        | .lam t₂ b₂ _ =>
          match exprEqGeranQuick fuel' t₁ t₂ with
          | .eq => exprEqGeranQuick fuel' b₁ b₂
          | r => r
        | _ => .ne
      | .forallE t₁ b₁ _ =>
        match b with
        | .forallE t₂ b₂ _ =>
          match exprEqGeranQuick fuel' t₁ t₂ with
          | .eq => exprEqGeranQuick fuel' b₁ b₂
          | r => r
        | _ => .ne
      | .letE t₁ v₁ b₁ _ =>
        match b with
        | .letE t₂ v₂ b₂ _ =>
          match exprEqGeranQuick fuel' t₁ t₂ with
          | .eq =>
            match exprEqGeranQuick fuel' v₁ v₂ with
            | .eq => exprEqGeranQuick fuel' b₁ b₂
            | r => r
          | r => r
        | _ => .ne
      | .lit l₁ =>
        match b with
        | .lit l₂ => if l₁ == l₂ then .eq else .ne
        | _ => .ne
      | .proj s₁ i₁ e₁ =>
        match b with
        | .proj s₂ i₂ e₂ =>
          if s₁ == s₂ && i₁ == i₂ then exprEqGeranQuick fuel' e₁ e₂ else .ne
        | _ => .ne

private theorem exprEqGeranQuick_spec {md : Mode} :
    ∀ (fuel : Nat) (a b : Expr md),
      (exprEqGeranQuick fuel a b = .eq → exprEqGeran a b = true) ∧
      (exprEqGeranQuick fuel a b = .ne → exprEqGeran a b = false)
  | 0, a, b => by
    unfold exprEqGeranQuick
    by_cases hbeq : Expr.beqMemo a b = true
    · rw [if_pos hbeq]
      have hab : a = b := of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
      subst hab
      exact ⟨fun _ => exprEqGeran_refl a, fun h => by cases h⟩
    · rw [if_neg hbeq]
      dsimp only
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | fuel' + 1, a, b => by
    unfold exprEqGeranQuick
    by_cases hbeq : Expr.beqMemo a b = true
    · rw [if_pos hbeq]
      have hab : a = b := of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
      subst hab
      exact ⟨fun _ => exprEqGeran_refl a, fun h => by cases h⟩
    · rw [if_neg hbeq]
      dsimp only
      cases a with
      | bvar i =>
        cases b with
        | bvar j => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqGeran]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | fvar i _ =>
        cases b with
        | fvar j _ => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqGeran]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | sort u =>
        cases b with
        | sort v => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqGeran, withPtrEq]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | const n₁ us₁ =>
        cases b with
        | const n₂ us₂ =>
          dsimp only
          have hll : levelListEquivFast us₁ us₂ = levelListEquiv us₁ us₂ :=
            (levelListEquivSub us₁ us₂).2
          constructor <;> intro h <;> split at h <;> simp_all [exprEqGeran]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | app f₁ a₁ =>
        cases b with
        | app f₂ a₂ =>
          dsimp only
          have ihf := exprEqGeranQuick_spec fuel' f₁ f₂
          have iha := exprEqGeranQuick_spec fuel' a₁ a₂
          cases h1 : exprEqGeranQuick fuel' f₁ f₂ with
          | eq =>
            have hf := ihf.1 h1
            exact ⟨(fun h => by simp [exprEqGeran, hf, iha.1 h]),
                   (fun h => by simp [exprEqGeran, hf, iha.2 h])⟩
          | ne =>
            have hf := ihf.2 h1
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqGeran, hf])⟩
          | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | lam t₁ b₁ _ =>
        cases b with
        | lam t₂ b₂ _ =>
          dsimp only
          have iht := exprEqGeranQuick_spec fuel' t₁ t₂
          have ihb := exprEqGeranQuick_spec fuel' b₁ b₂
          cases h1 : exprEqGeranQuick fuel' t₁ t₂ with
          | eq =>
            have ht := iht.1 h1
            exact ⟨(fun h => by simp [exprEqGeran, ht, ihb.1 h]),
                   (fun h => by simp [exprEqGeran, ht, ihb.2 h])⟩
          | ne =>
            have ht := iht.2 h1
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqGeran, ht])⟩
          | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | forallE t₁ b₁ _ =>
        cases b with
        | forallE t₂ b₂ _ =>
          dsimp only
          have iht := exprEqGeranQuick_spec fuel' t₁ t₂
          have ihb := exprEqGeranQuick_spec fuel' b₁ b₂
          cases h1 : exprEqGeranQuick fuel' t₁ t₂ with
          | eq =>
            have ht := iht.1 h1
            exact ⟨(fun h => by simp [exprEqGeran, ht, ihb.1 h]),
                   (fun h => by simp [exprEqGeran, ht, ihb.2 h])⟩
          | ne =>
            have ht := iht.2 h1
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqGeran, ht])⟩
          | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | letE t₁ v₁ b₁ _ =>
        cases b with
        | letE t₂ v₂ b₂ _ =>
          dsimp only
          have iht := exprEqGeranQuick_spec fuel' t₁ t₂
          have ihv := exprEqGeranQuick_spec fuel' v₁ v₂
          have ihb := exprEqGeranQuick_spec fuel' b₁ b₂
          cases h1 : exprEqGeranQuick fuel' t₁ t₂ with
          | eq =>
            have ht := iht.1 h1
            cases h2 : exprEqGeranQuick fuel' v₁ v₂ with
            | eq =>
              have hv := ihv.1 h2
              exact ⟨(fun h => by simp [exprEqGeran, ht, hv, ihb.1 h]),
                     (fun h => by simp [exprEqGeran, ht, hv, ihb.2 h])⟩
            | ne =>
              have hv := ihv.2 h2
              exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqGeran, ht, hv])⟩
            | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          | ne =>
            have ht := iht.2 h1
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqGeran, ht])⟩
          | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | lit l₁ =>
        cases b with
        | lit l₂ => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqGeran]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | proj s₁ i₁ e₁ =>
        cases b with
        | proj s₂ i₂ e₂ =>
          dsimp only
          have ihe := exprEqGeranQuick_spec fuel' e₁ e₂
          by_cases hsi : (s₁ == s₂ && i₁ == i₂) = true
          · rw [if_pos hsi]
            exact ⟨(fun h => by simp [exprEqGeran, hsi, ihe.1 h]),
                   (fun h => by simp [exprEqGeran, hsi, ihe.2 h])⟩
          · rw [if_neg hsi]
            have hsi' : (s₁ == s₂ && i₁ == i₂) = false := Bool.eq_false_iff.mpr hsi
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqGeran, hsi'])⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩

/-- Memoized DAG-safe pass for `exprEqGeran` on deep terms, short-circuiting
pointer-equal / structurally identical subterms via `Expr.beqMemo` and caching
compound pairs in `Std.HashMap`. -/
@[specialize md] def exprEqGeranMemo {md : Mode} (memo : EqMemo md)
    (a b : Expr md) : Bool × EqMemo md :=
  match a with
  | .bvar i =>
    match b with
    | .bvar j => (i == j, memo)
    | _ => (false, memo)
  | .fvar i _ =>
    match b with
    | .fvar j _ => (i == j, memo)
    | _ => (false, memo)
  | .sort u =>
    match b with
    | .sort v =>
      (withPtrEq u v (fun _ => Level.isEquiv u v == some true)
        (fun h => by subst h; exact levelIsEquiv_refl_true u), memo)
    | _ => (false, memo)
  | .const n₁ us₁ =>
    match b with
    | .const n₂ us₂ => (n₁ == n₂ && levelListEquivFast us₁ us₂, memo)
    | _ => (false, memo)
  | .lit l₁ =>
    match b with
    | .lit l₂ => (l₁ == l₂, memo)
    | _ => (false, memo)
  | .app f₁ a₁ =>
    match b with
    | .app f₂ a₂ =>
      if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqGeranMemo memo f₁ f₂
          if r₁ then
            let (r₂, memo₂) := exprEqGeranMemo memo₁ a₁ a₂
            (r₂, memo₂.insert k r₂)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .lam t₁ b₁ _ =>
    match b with
    | .lam t₂ b₂ _ =>
      if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqGeranMemo memo t₁ t₂
          if r₁ then
            let (r₂, memo₂) := exprEqGeranMemo memo₁ b₁ b₂
            (r₂, memo₂.insert k r₂)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .forallE t₁ b₁ _ =>
    match b with
    | .forallE t₂ b₂ _ =>
      if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqGeranMemo memo t₁ t₂
          if r₁ then
            let (r₂, memo₂) := exprEqGeranMemo memo₁ b₁ b₂
            (r₂, memo₂.insert k r₂)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .letE t₁ v₁ b₁ _ =>
    match b with
    | .letE t₂ v₂ b₂ _ =>
      if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqGeranMemo memo t₁ t₂
          if r₁ then
            let (r₂, memo₂) := exprEqGeranMemo memo₁ v₁ v₂
            if r₂ then
              let (r₃, memo₃) := exprEqGeranMemo memo₂ b₁ b₂
              (r₃, memo₃.insert k r₃)
            else
              (false, memo₂.insert k false)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .proj s₁ i₁ e₁ =>
    match b with
    | .proj s₂ i₂ e₂ =>
      if !(s₁ == s₂ && i₁ == i₂) then (false, memo)
      else if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqGeranMemo memo e₁ e₂
          (r₁, memo₁.insert k r₁)
    | _ => (false, memo)

private theorem exprEqGeranMemo_spec {md : Mode} :
    ∀ (a b : Expr md) (memo : EqMemo md), EqMemoInv exprEqGeran memo →
      (exprEqGeranMemo memo a b).1 = exprEqGeran a b ∧
      EqMemoInv exprEqGeran (exprEqGeranMemo memo a b).2 := by
  intro a
  induction a with
  | bvar i =>
    intro b memo hm
    cases b <;> exact ⟨rfl, hm⟩
  | fvar i _ =>
    intro b memo hm
    cases b <;> exact ⟨rfl, hm⟩
  | sort u =>
    intro b memo hm
    cases b <;> simp [exprEqGeranMemo, exprEqGeran, withPtrEq, hm]
  | const n₁ us₁ =>
    intro b memo hm
    cases b with
    | const n₂ us₂ =>
      have hll : levelListEquivFast us₁ us₂ = levelListEquiv us₁ us₂ := (levelListEquivSub us₁ us₂).2
      exact ⟨by simp [exprEqGeranMemo, exprEqGeran, hll], hm⟩
    | _ => exact ⟨rfl, hm⟩
  | lit l₁ =>
    intro b memo hm
    cases b <;> exact ⟨rfl, hm⟩
  | app f₁ a₁ ihf iha =>
    intro b memo hm
    cases b with
    | app f₂ a₂ =>
      unfold exprEqGeranMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.app f₁ a₁) (.app f₂ a₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.app f₁ a₁ = Expr.app f₂ a₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqGeran_refl], hm⟩
      · rw [if_neg hbeq]
        cases hget : memo[(Expr.app f₁ a₁, Expr.app f₂ a₂)]? with
        | some r => exact ⟨hm _ _ hget, hm⟩
        | none =>
          obtain ⟨hr₁, hm₁⟩ := ihf f₂ memo hm
          cases hr₁' : (exprEqGeranMemo memo f₁ f₂).1 with
          | false =>
            have hf : exprEqGeran f₁ f₂ = false := hr₁.symm.trans hr₁'
            have hres : false = exprEqGeran (.app f₁ a₁) (.app f₂ a₂) := by simp [exprEqGeran, hf]
            exact ⟨hres, hm₁.insert hres⟩
          | true =>
            have hf : exprEqGeran f₁ f₂ = true := hr₁.symm.trans hr₁'
            obtain ⟨hr₂, hm₂⟩ := iha a₂ (exprEqGeranMemo memo f₁ f₂).2 hm₁
            have hres : (exprEqGeranMemo (exprEqGeranMemo memo f₁ f₂).2 a₁ a₂).1 =
                exprEqGeran (.app f₁ a₁) (.app f₂ a₂) := by
              simp [exprEqGeran, hf, hr₂]
            exact ⟨hres, hm₂.insert hres⟩
    | _ => exact ⟨rfl, hm⟩
  | lam t₁ b₁ m₁ iht ihb =>
    intro b memo hm
    cases b with
    | lam t₂ b₂ m₂ =>
      unfold exprEqGeranMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.lam t₁ b₁ m₁) (.lam t₂ b₂ m₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.lam t₁ b₁ m₁ = Expr.lam t₂ b₂ m₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqGeran_refl], hm⟩
      · rw [if_neg hbeq]
        cases hget : memo[(Expr.lam t₁ b₁ m₁, Expr.lam t₂ b₂ m₂)]? with
        | some r => exact ⟨hm _ _ hget, hm⟩
        | none =>
          obtain ⟨hr₁, hm₁⟩ := iht t₂ memo hm
          cases hr₁' : (exprEqGeranMemo memo t₁ t₂).1 with
          | false =>
            have ht : exprEqGeran t₁ t₂ = false := hr₁.symm.trans hr₁'
            have hres : false = exprEqGeran (.lam t₁ b₁ m₁) (.lam t₂ b₂ m₂) := by
              simp [exprEqGeran, ht]
            exact ⟨hres, hm₁.insert hres⟩
          | true =>
            have ht : exprEqGeran t₁ t₂ = true := hr₁.symm.trans hr₁'
            obtain ⟨hr₂, hm₂⟩ := ihb b₂ (exprEqGeranMemo memo t₁ t₂).2 hm₁
            have hres : (exprEqGeranMemo (exprEqGeranMemo memo t₁ t₂).2 b₁ b₂).1 =
                exprEqGeran (.lam t₁ b₁ m₁) (.lam t₂ b₂ m₂) := by
              simp [exprEqGeran, ht, hr₂]
            exact ⟨hres, hm₂.insert hres⟩
    | _ => exact ⟨rfl, hm⟩
  | forallE t₁ b₁ m₁ iht ihb =>
    intro b memo hm
    cases b with
    | forallE t₂ b₂ m₂ =>
      unfold exprEqGeranMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.forallE t₁ b₁ m₁ = Expr.forallE t₂ b₂ m₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqGeran_refl], hm⟩
      · rw [if_neg hbeq]
        cases hget : memo[(Expr.forallE t₁ b₁ m₁, Expr.forallE t₂ b₂ m₂)]? with
        | some r => exact ⟨hm _ _ hget, hm⟩
        | none =>
          obtain ⟨hr₁, hm₁⟩ := iht t₂ memo hm
          cases hr₁' : (exprEqGeranMemo memo t₁ t₂).1 with
          | false =>
            have ht : exprEqGeran t₁ t₂ = false := hr₁.symm.trans hr₁'
            have hres : false = exprEqGeran (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂) := by
              simp [exprEqGeran, ht]
            exact ⟨hres, hm₁.insert hres⟩
          | true =>
            have ht : exprEqGeran t₁ t₂ = true := hr₁.symm.trans hr₁'
            obtain ⟨hr₂, hm₂⟩ := ihb b₂ (exprEqGeranMemo memo t₁ t₂).2 hm₁
            have hres : (exprEqGeranMemo (exprEqGeranMemo memo t₁ t₂).2 b₁ b₂).1 =
                exprEqGeran (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂) := by
              simp [exprEqGeran, ht, hr₂]
            exact ⟨hres, hm₂.insert hres⟩
    | _ => exact ⟨rfl, hm⟩
  | letE t₁ v₁ b₁ m₁ iht ihv ihb =>
    intro b memo hm
    cases b with
    | letE t₂ v₂ b₂ m₂ =>
      unfold exprEqGeranMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.letE t₁ v₁ b₁ m₁ = Expr.letE t₂ v₂ b₂ m₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqGeran_refl], hm⟩
      · rw [if_neg hbeq]
        cases hget : memo[(Expr.letE t₁ v₁ b₁ m₁, Expr.letE t₂ v₂ b₂ m₂)]? with
        | some r => exact ⟨hm _ _ hget, hm⟩
        | none =>
          obtain ⟨hr₁, hm₁⟩ := iht t₂ memo hm
          cases hr₁' : (exprEqGeranMemo memo t₁ t₂).1 with
          | false =>
            have ht : exprEqGeran t₁ t₂ = false := hr₁.symm.trans hr₁'
            have hres : false = exprEqGeran (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) := by
              simp [exprEqGeran, ht]
            exact ⟨hres, hm₁.insert hres⟩
          | true =>
            have ht : exprEqGeran t₁ t₂ = true := hr₁.symm.trans hr₁'
            obtain ⟨hr₂, hm₂⟩ := ihv v₂ (exprEqGeranMemo memo t₁ t₂).2 hm₁
            cases hr₂' : (exprEqGeranMemo (exprEqGeranMemo memo t₁ t₂).2 v₁ v₂).1 with
            | false =>
              have hv : exprEqGeran v₁ v₂ = false := hr₂.symm.trans hr₂'
              have hres : false = exprEqGeran (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) := by
                simp [exprEqGeran, ht, hv]
              exact ⟨hres, hm₂.insert hres⟩
            | true =>
              have hv : exprEqGeran v₁ v₂ = true := hr₂.symm.trans hr₂'
              obtain ⟨hr₃, hm₃⟩ := ihb b₂
                (exprEqGeranMemo (exprEqGeranMemo memo t₁ t₂).2 v₁ v₂).2 hm₂
              have hres :
                  (exprEqGeranMemo (exprEqGeranMemo (exprEqGeranMemo memo t₁ t₂).2 v₁ v₂).2 b₁ b₂).1 =
                  exprEqGeran (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) := by
                simp [exprEqGeran, ht, hv, hr₃]
              exact ⟨hres, hm₃.insert hres⟩
    | _ => exact ⟨rfl, hm⟩
  | proj s₁ i₁ e₁ ihe =>
    intro b memo hm
    cases b with
    | proj s₂ i₂ e₂ =>
      unfold exprEqGeranMemo; dsimp only
      by_cases hsi : (s₁ == s₂ && i₁ == i₂) = true
      · simp only [hsi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hbeq : Expr.beqMemo (.proj s₁ i₁ e₁) (.proj s₂ i₂ e₂) = true
        · rw [if_pos hbeq]
          have hab : Expr.proj s₁ i₁ e₁ = Expr.proj s₂ i₂ e₂ :=
            of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
          exact ⟨by rw [hab, exprEqGeran_refl], hm⟩
        · rw [if_neg hbeq]
          cases hget : memo[(Expr.proj s₁ i₁ e₁, Expr.proj s₂ i₂ e₂)]? with
          | some r => exact ⟨hm _ _ hget, hm⟩
          | none =>
            obtain ⟨hr₁, hm₁⟩ := ihe e₂ memo hm
            have hres : (exprEqGeranMemo memo e₁ e₂).1 =
                exprEqGeran (.proj s₁ i₁ e₁) (.proj s₂ i₂ e₂) := by
              simp [exprEqGeran, hsi, hr₁]
            exact ⟨hres, hm₁.insert hres⟩
      · have hsi' : (s₁ == s₂ && i₁ == i₂) = false := Bool.eq_false_iff.mpr hsi
        simp only [hsi', Bool.not_false, ↓reduceIte]
        exact ⟨by simp [exprEqGeran, hsi'], hm⟩
    | _ => exact ⟨rfl, hm⟩

/-- Fast pointer-first + DAG-memoized `exprEqGeran`, proved equal via
`exprEqGeran_eq_fast`. -/
@[specialize md] def exprEqGeranFast {md : Mode} (a b : @& Expr md) : Bool :=
  match exprEqGeranQuick 6 a b with
  | .eq => true
  | .ne => false
  | .overflow => (exprEqGeranMemo ∅ a b).1

private theorem exprEqGeranFast_eq {md : Mode} (a b : Expr md) :
    exprEqGeranFast a b = exprEqGeran a b := by
  unfold exprEqGeranFast
  have hq := exprEqGeranQuick_spec 6 a b
  cases h : exprEqGeranQuick 6 a b with
  | eq => exact (hq.1 h).symm
  | ne => exact (hq.2 h).symm
  | overflow => exact (exprEqGeranMemo_spec a b ∅ (EqMemoInv.empty exprEqGeran)).1

@[csimp] theorem exprEqGeran_eq_fast : @exprEqGeran = @exprEqGeranFast := by
  funext md a b
  exact (exprEqGeranFast_eq a b).symm

/-- Zero-allocation borrowed quick pass for `exprEqPW` up to `fuel` nesting
levels, using `Expr.beqMemo` (`withPtrEq` + O(1) `data`/`hashW` guard) at every
node and falling back to memoized DAG traversal only on `.overflow`. -/
@[specialize md] def exprEqPWQuick {md : Mode} :
    Nat → (@& Expr md) → (@& Expr md) → QuickEqRes
  | fuel, a, b =>
    if Expr.beqMemo a b then .eq
    else match fuel with
    | 0 => .overflow
    | fuel' + 1 =>
      match a with
      | .bvar i =>
        match b with
        | .bvar j => if i == j then .eq else .ne
        | _ => .ne
      | .fvar i _ =>
        match b with
        | .fvar j _ => if i == j then .eq else .ne
        | _ => .ne
      | .sort u =>
        match b with
        | .sort v =>
          if withPtrEq u v (fun _ => Level.isEquiv u v == some true)
            (fun h => by subst h; exact levelIsEquiv_refl_true u) then .eq else .ne
        | _ => .ne
      | .const n₁ us₁ =>
        match b with
        | .const n₂ us₂ => if n₁ == n₂ && levelListEquivFast us₁ us₂ then .eq else .ne
        | _ => .ne
      | .app f₁ a₁ =>
        match b with
        | .app f₂ a₂ =>
          match exprEqPWQuick fuel' f₁ f₂ with
          | .eq => exprEqPWQuick fuel' a₁ a₂
          | r => r
        | _ => .ne
      | .lam t₁ b₁ m₁ =>
        match b with
        | .lam t₂ b₂ m₂ =>
          if m₁.pw == m₂.pw then
            match exprEqPWQuick fuel' t₁ t₂ with
            | .eq => exprEqPWQuick fuel' b₁ b₂
            | r => r
          else .ne
        | _ => .ne
      | .forallE t₁ b₁ m₁ =>
        match b with
        | .forallE t₂ b₂ m₂ =>
          if m₁.pw == m₂.pw then
            match exprEqPWQuick fuel' t₁ t₂ with
            | .eq => exprEqPWQuick fuel' b₁ b₂
            | r => r
          else .ne
        | _ => .ne
      | .letE t₁ v₁ b₁ _ =>
        match b with
        | .letE t₂ v₂ b₂ _ =>
          match exprEqPWQuick fuel' t₁ t₂ with
          | .eq =>
            match exprEqPWQuick fuel' v₁ v₂ with
            | .eq => exprEqPWQuick fuel' b₁ b₂
            | r => r
          | r => r
        | _ => .ne
      | .lit l₁ =>
        match b with
        | .lit l₂ => if l₁ == l₂ then .eq else .ne
        | _ => .ne
      | .proj s₁ i₁ e₁ =>
        match b with
        | .proj s₂ i₂ e₂ =>
          if s₁ == s₂ && i₁ == i₂ then exprEqPWQuick fuel' e₁ e₂ else .ne
        | _ => .ne

private theorem exprEqPWQuick_spec {md : Mode} :
    ∀ (fuel : Nat) (a b : Expr md),
      (exprEqPWQuick fuel a b = .eq → exprEqPW a b = true) ∧
      (exprEqPWQuick fuel a b = .ne → exprEqPW a b = false)
  | 0, a, b => by
    unfold exprEqPWQuick
    by_cases hbeq : Expr.beqMemo a b = true
    · rw [if_pos hbeq]
      have hab : a = b := of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
      subst hab
      exact ⟨fun _ => exprEqPW_refl a, fun h => by cases h⟩
    · rw [if_neg hbeq]
      dsimp only
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | fuel' + 1, a, b => by
    unfold exprEqPWQuick
    by_cases hbeq : Expr.beqMemo a b = true
    · rw [if_pos hbeq]
      have hab : a = b := of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
      subst hab
      exact ⟨fun _ => exprEqPW_refl a, fun h => by cases h⟩
    · rw [if_neg hbeq]
      dsimp only
      cases a with
      | bvar i =>
        cases b with
        | bvar j => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqPW]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | fvar i _ =>
        cases b with
        | fvar j _ => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqPW]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | sort u =>
        cases b with
        | sort v => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqPW, withPtrEq]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | const n₁ us₁ =>
        cases b with
        | const n₂ us₂ =>
          dsimp only
          have hll : levelListEquivFast us₁ us₂ = levelListEquiv us₁ us₂ :=
            (levelListEquivSub us₁ us₂).2
          constructor <;> intro h <;> split at h <;> simp_all [exprEqPW]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | app f₁ a₁ =>
        cases b with
        | app f₂ a₂ =>
          dsimp only
          have ihf := exprEqPWQuick_spec fuel' f₁ f₂
          have iha := exprEqPWQuick_spec fuel' a₁ a₂
          cases h1 : exprEqPWQuick fuel' f₁ f₂ with
          | eq =>
            have hf := ihf.1 h1
            exact ⟨(fun h => by simp [exprEqPW, hf, iha.1 h]),
                   (fun h => by simp [exprEqPW, hf, iha.2 h])⟩
          | ne =>
            have hf := ihf.2 h1
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, hf])⟩
          | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | lam t₁ b₁ m₁ =>
        cases b with
        | lam t₂ b₂ m₂ =>
          dsimp only
          by_cases hpw : (m₁.pw == m₂.pw) = true
          · rw [if_pos hpw]
            have iht := exprEqPWQuick_spec fuel' t₁ t₂
            have ihb := exprEqPWQuick_spec fuel' b₁ b₂
            cases h1 : exprEqPWQuick fuel' t₁ t₂ with
            | eq =>
              have ht := iht.1 h1
              exact ⟨(fun h => by simp [exprEqPW, hpw, ht, ihb.1 h]),
                     (fun h => by simp [exprEqPW, hpw, ht, ihb.2 h])⟩
            | ne =>
              have ht := iht.2 h1
              exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, hpw, ht])⟩
            | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          · rw [if_neg hpw]
            have hpw' : (m₁.pw == m₂.pw) = false := Bool.eq_false_iff.mpr hpw
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, hpw'])⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | forallE t₁ b₁ m₁ =>
        cases b with
        | forallE t₂ b₂ m₂ =>
          dsimp only
          by_cases hpw : (m₁.pw == m₂.pw) = true
          · rw [if_pos hpw]
            have iht := exprEqPWQuick_spec fuel' t₁ t₂
            have ihb := exprEqPWQuick_spec fuel' b₁ b₂
            cases h1 : exprEqPWQuick fuel' t₁ t₂ with
            | eq =>
              have ht := iht.1 h1
              exact ⟨(fun h => by simp [exprEqPW, hpw, ht, ihb.1 h]),
                     (fun h => by simp [exprEqPW, hpw, ht, ihb.2 h])⟩
            | ne =>
              have ht := iht.2 h1
              exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, hpw, ht])⟩
            | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          · rw [if_neg hpw]
            have hpw' : (m₁.pw == m₂.pw) = false := Bool.eq_false_iff.mpr hpw
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, hpw'])⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | letE t₁ v₁ b₁ _ =>
        cases b with
        | letE t₂ v₂ b₂ _ =>
          dsimp only
          have iht := exprEqPWQuick_spec fuel' t₁ t₂
          have ihv := exprEqPWQuick_spec fuel' v₁ v₂
          have ihb := exprEqPWQuick_spec fuel' b₁ b₂
          cases h1 : exprEqPWQuick fuel' t₁ t₂ with
          | eq =>
            have ht := iht.1 h1
            cases h2 : exprEqPWQuick fuel' v₁ v₂ with
            | eq =>
              have hv := ihv.1 h2
              exact ⟨(fun h => by simp [exprEqPW, ht, hv, ihb.1 h]),
                     (fun h => by simp [exprEqPW, ht, hv, ihb.2 h])⟩
            | ne =>
              have hv := ihv.2 h2
              exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, ht, hv])⟩
            | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          | ne =>
            have ht := iht.2 h1
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, ht])⟩
          | overflow => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | lit l₁ =>
        cases b with
        | lit l₂ => dsimp only; constructor <;> intro h <;> split at h <;> simp_all [exprEqPW]
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩
      | proj s₁ i₁ e₁ =>
        cases b with
        | proj s₂ i₂ e₂ =>
          dsimp only
          have ihe := exprEqPWQuick_spec fuel' e₁ e₂
          by_cases hsi : (s₁ == s₂ && i₁ == i₂) = true
          · rw [if_pos hsi]
            exact ⟨(fun h => by simp [exprEqPW, hsi, ihe.1 h]),
                   (fun h => by simp [exprEqPW, hsi, ihe.2 h])⟩
          · rw [if_neg hsi]
            have hsi' : (s₁ == s₂ && i₁ == i₂) = false := Bool.eq_false_iff.mpr hsi
            exact ⟨(fun h => by cases h), (fun _ => by simp [exprEqPW, hsi'])⟩
        | _ => exact ⟨(fun h => by cases h), fun _ => rfl⟩

/-- Memoized DAG-safe pass for `exprEqPW` on deep terms, short-circuiting
pointer-equal / structurally identical subterms via `Expr.beqMemo` and caching
compound pairs in `Std.HashMap`. -/
@[specialize md] def exprEqPWMemo {md : Mode} (memo : EqMemo md)
    (a b : Expr md) : Bool × EqMemo md :=
  match a with
  | .bvar i =>
    match b with
    | .bvar j => (i == j, memo)
    | _ => (false, memo)
  | .fvar i _ =>
    match b with
    | .fvar j _ => (i == j, memo)
    | _ => (false, memo)
  | .sort u =>
    match b with
    | .sort v =>
      (withPtrEq u v (fun _ => Level.isEquiv u v == some true)
        (fun h => by subst h; exact levelIsEquiv_refl_true u), memo)
    | _ => (false, memo)
  | .const n₁ us₁ =>
    match b with
    | .const n₂ us₂ => (n₁ == n₂ && levelListEquivFast us₁ us₂, memo)
    | _ => (false, memo)
  | .lit l₁ =>
    match b with
    | .lit l₂ => (l₁ == l₂, memo)
    | _ => (false, memo)
  | .app f₁ a₁ =>
    match b with
    | .app f₂ a₂ =>
      if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqPWMemo memo f₁ f₂
          if r₁ then
            let (r₂, memo₂) := exprEqPWMemo memo₁ a₁ a₂
            (r₂, memo₂.insert k r₂)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .lam t₁ b₁ m₁ =>
    match b with
    | .lam t₂ b₂ m₂ =>
      if Expr.beqMemo a b then (true, memo)
      else if !(m₁.pw == m₂.pw) then (false, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqPWMemo memo t₁ t₂
          if r₁ then
            let (r₂, memo₂) := exprEqPWMemo memo₁ b₁ b₂
            (r₂, memo₂.insert k r₂)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .forallE t₁ b₁ m₁ =>
    match b with
    | .forallE t₂ b₂ m₂ =>
      if Expr.beqMemo a b then (true, memo)
      else if !(m₁.pw == m₂.pw) then (false, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqPWMemo memo t₁ t₂
          if r₁ then
            let (r₂, memo₂) := exprEqPWMemo memo₁ b₁ b₂
            (r₂, memo₂.insert k r₂)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .letE t₁ v₁ b₁ _ =>
    match b with
    | .letE t₂ v₂ b₂ _ =>
      if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqPWMemo memo t₁ t₂
          if r₁ then
            let (r₂, memo₂) := exprEqPWMemo memo₁ v₁ v₂
            if r₂ then
              let (r₃, memo₃) := exprEqPWMemo memo₂ b₁ b₂
              (r₃, memo₃.insert k r₃)
            else
              (false, memo₂.insert k false)
          else
            (false, memo₁.insert k false)
    | _ => (false, memo)
  | .proj s₁ i₁ e₁ =>
    match b with
    | .proj s₂ i₂ e₂ =>
      if !(s₁ == s₂ && i₁ == i₂) then (false, memo)
      else if Expr.beqMemo a b then (true, memo)
      else
        let k := (a, b)
        match memo[k]? with
        | some r => (r, memo)
        | none =>
          let (r₁, memo₁) := exprEqPWMemo memo e₁ e₂
          (r₁, memo₁.insert k r₁)
    | _ => (false, memo)

private theorem exprEqPWMemo_spec {md : Mode} :
    ∀ (a b : Expr md) (memo : EqMemo md), EqMemoInv exprEqPW memo →
      (exprEqPWMemo memo a b).1 = exprEqPW a b ∧
      EqMemoInv exprEqPW (exprEqPWMemo memo a b).2 := by
  intro a
  induction a with
  | bvar i =>
    intro b memo hm
    cases b <;> exact ⟨rfl, hm⟩
  | fvar i _ =>
    intro b memo hm
    cases b <;> exact ⟨rfl, hm⟩
  | sort u =>
    intro b memo hm
    cases b <;> simp [exprEqPWMemo, exprEqPW, withPtrEq, hm]
  | const n₁ us₁ =>
    intro b memo hm
    cases b with
    | const n₂ us₂ =>
      have hll : levelListEquivFast us₁ us₂ = levelListEquiv us₁ us₂ := (levelListEquivSub us₁ us₂).2
      exact ⟨by simp [exprEqPWMemo, exprEqPW, hll], hm⟩
    | _ => exact ⟨rfl, hm⟩
  | lit l₁ =>
    intro b memo hm
    cases b <;> exact ⟨rfl, hm⟩
  | app f₁ a₁ ihf iha =>
    intro b memo hm
    cases b with
    | app f₂ a₂ =>
      unfold exprEqPWMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.app f₁ a₁) (.app f₂ a₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.app f₁ a₁ = Expr.app f₂ a₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqPW_refl], hm⟩
      · rw [if_neg hbeq]
        cases hget : memo[(Expr.app f₁ a₁, Expr.app f₂ a₂)]? with
        | some r => exact ⟨hm _ _ hget, hm⟩
        | none =>
          obtain ⟨hr₁, hm₁⟩ := ihf f₂ memo hm
          cases hr₁' : (exprEqPWMemo memo f₁ f₂).1 with
          | false =>
            have hf : exprEqPW f₁ f₂ = false := hr₁.symm.trans hr₁'
            have hres : false = exprEqPW (.app f₁ a₁) (.app f₂ a₂) := by simp [exprEqPW, hf]
            exact ⟨hres, hm₁.insert hres⟩
          | true =>
            have hf : exprEqPW f₁ f₂ = true := hr₁.symm.trans hr₁'
            obtain ⟨hr₂, hm₂⟩ := iha a₂ (exprEqPWMemo memo f₁ f₂).2 hm₁
            have hres : (exprEqPWMemo (exprEqPWMemo memo f₁ f₂).2 a₁ a₂).1 =
                exprEqPW (.app f₁ a₁) (.app f₂ a₂) := by
              simp [exprEqPW, hf, hr₂]
            exact ⟨hres, hm₂.insert hres⟩
    | _ => exact ⟨rfl, hm⟩
  | lam t₁ b₁ m₁ iht ihb =>
    intro b memo hm
    cases b with
    | lam t₂ b₂ m₂ =>
      unfold exprEqPWMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.lam t₁ b₁ m₁) (.lam t₂ b₂ m₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.lam t₁ b₁ m₁ = Expr.lam t₂ b₂ m₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqPW_refl], hm⟩
      · rw [if_neg hbeq]
        by_cases hpw : (m₁.pw == m₂.pw) = true
        · simp only [hpw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hget : memo[(Expr.lam t₁ b₁ m₁, Expr.lam t₂ b₂ m₂)]? with
          | some r => exact ⟨hm _ _ hget, hm⟩
          | none =>
            obtain ⟨hr₁, hm₁⟩ := iht t₂ memo hm
            cases hr₁' : (exprEqPWMemo memo t₁ t₂).1 with
            | false =>
              have ht : exprEqPW t₁ t₂ = false := hr₁.symm.trans hr₁'
              have hres : false = exprEqPW (.lam t₁ b₁ m₁) (.lam t₂ b₂ m₂) := by
                simp [exprEqPW, hpw, ht]
              exact ⟨hres, hm₁.insert hres⟩
            | true =>
              have ht : exprEqPW t₁ t₂ = true := hr₁.symm.trans hr₁'
              obtain ⟨hr₂, hm₂⟩ := ihb b₂ (exprEqPWMemo memo t₁ t₂).2 hm₁
              have hres : (exprEqPWMemo (exprEqPWMemo memo t₁ t₂).2 b₁ b₂).1 =
                  exprEqPW (.lam t₁ b₁ m₁) (.lam t₂ b₂ m₂) := by
                simp [exprEqPW, hpw, ht, hr₂]
              exact ⟨hres, hm₂.insert hres⟩
        · have hpw' : (m₁.pw == m₂.pw) = false := Bool.eq_false_iff.mpr hpw
          simp only [hpw', Bool.not_false, ↓reduceIte]
          exact ⟨by simp [exprEqPW, hpw'], hm⟩
    | _ => exact ⟨rfl, hm⟩
  | forallE t₁ b₁ m₁ iht ihb =>
    intro b memo hm
    cases b with
    | forallE t₂ b₂ m₂ =>
      unfold exprEqPWMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.forallE t₁ b₁ m₁ = Expr.forallE t₂ b₂ m₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqPW_refl], hm⟩
      · rw [if_neg hbeq]
        by_cases hpw : (m₁.pw == m₂.pw) = true
        · simp only [hpw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hget : memo[(Expr.forallE t₁ b₁ m₁, Expr.forallE t₂ b₂ m₂)]? with
          | some r => exact ⟨hm _ _ hget, hm⟩
          | none =>
            obtain ⟨hr₁, hm₁⟩ := iht t₂ memo hm
            cases hr₁' : (exprEqPWMemo memo t₁ t₂).1 with
            | false =>
              have ht : exprEqPW t₁ t₂ = false := hr₁.symm.trans hr₁'
              have hres : false = exprEqPW (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂) := by
                simp [exprEqPW, hpw, ht]
              exact ⟨hres, hm₁.insert hres⟩
            | true =>
              have ht : exprEqPW t₁ t₂ = true := hr₁.symm.trans hr₁'
              obtain ⟨hr₂, hm₂⟩ := ihb b₂ (exprEqPWMemo memo t₁ t₂).2 hm₁
              have hres : (exprEqPWMemo (exprEqPWMemo memo t₁ t₂).2 b₁ b₂).1 =
                  exprEqPW (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂) := by
                simp [exprEqPW, hpw, ht, hr₂]
              exact ⟨hres, hm₂.insert hres⟩
        · have hpw' : (m₁.pw == m₂.pw) = false := Bool.eq_false_iff.mpr hpw
          simp only [hpw', Bool.not_false, ↓reduceIte]
          exact ⟨by simp [exprEqPW, hpw'], hm⟩
    | _ => exact ⟨rfl, hm⟩
  | letE t₁ v₁ b₁ m₁ iht ihv ihb =>
    intro b memo hm
    cases b with
    | letE t₂ v₂ b₂ m₂ =>
      unfold exprEqPWMemo; dsimp only
      by_cases hbeq : Expr.beqMemo (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) = true
      · rw [if_pos hbeq]
        have hab : Expr.letE t₁ v₁ b₁ m₁ = Expr.letE t₂ v₂ b₂ m₂ :=
          of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
        exact ⟨by rw [hab, exprEqPW_refl], hm⟩
      · rw [if_neg hbeq]
        cases hget : memo[(Expr.letE t₁ v₁ b₁ m₁, Expr.letE t₂ v₂ b₂ m₂)]? with
        | some r => exact ⟨hm _ _ hget, hm⟩
        | none =>
          obtain ⟨hr₁, hm₁⟩ := iht t₂ memo hm
          cases hr₁' : (exprEqPWMemo memo t₁ t₂).1 with
          | false =>
            have ht : exprEqPW t₁ t₂ = false := hr₁.symm.trans hr₁'
            have hres : false = exprEqPW (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) := by
              simp [exprEqPW, ht]
            exact ⟨hres, hm₁.insert hres⟩
          | true =>
            have ht : exprEqPW t₁ t₂ = true := hr₁.symm.trans hr₁'
            obtain ⟨hr₂, hm₂⟩ := ihv v₂ (exprEqPWMemo memo t₁ t₂).2 hm₁
            cases hr₂' : (exprEqPWMemo (exprEqPWMemo memo t₁ t₂).2 v₁ v₂).1 with
            | false =>
              have hv : exprEqPW v₁ v₂ = false := hr₂.symm.trans hr₂'
              have hres : false = exprEqPW (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) := by
                simp [exprEqPW, ht, hv]
              exact ⟨hres, hm₂.insert hres⟩
            | true =>
              have hv : exprEqPW v₁ v₂ = true := hr₂.symm.trans hr₂'
              obtain ⟨hr₃, hm₃⟩ := ihb b₂
                (exprEqPWMemo (exprEqPWMemo memo t₁ t₂).2 v₁ v₂).2 hm₂
              have hres :
                  (exprEqPWMemo (exprEqPWMemo (exprEqPWMemo memo t₁ t₂).2 v₁ v₂).2 b₁ b₂).1 =
                  exprEqPW (.letE t₁ v₁ b₁ m₁) (.letE t₂ v₂ b₂ m₂) := by
                simp [exprEqPW, ht, hv, hr₃]
              exact ⟨hres, hm₃.insert hres⟩
    | _ => exact ⟨rfl, hm⟩
  | proj s₁ i₁ e₁ ihe =>
    intro b memo hm
    cases b with
    | proj s₂ i₂ e₂ =>
      unfold exprEqPWMemo; dsimp only
      by_cases hsi : (s₁ == s₂ && i₁ == i₂) = true
      · simp only [hsi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hbeq : Expr.beqMemo (.proj s₁ i₁ e₁) (.proj s₂ i₂ e₂) = true
        · rw [if_pos hbeq]
          have hab : Expr.proj s₁ i₁ e₁ = Expr.proj s₂ i₂ e₂ :=
            of_decide_eq_true (by rwa [Expr.beqMemo_eq] at hbeq)
          exact ⟨by rw [hab, exprEqPW_refl], hm⟩
        · rw [if_neg hbeq]
          cases hget : memo[(Expr.proj s₁ i₁ e₁, Expr.proj s₂ i₂ e₂)]? with
          | some r => exact ⟨hm _ _ hget, hm⟩
          | none =>
            obtain ⟨hr₁, hm₁⟩ := ihe e₂ memo hm
            have hres : (exprEqPWMemo memo e₁ e₂).1 =
                exprEqPW (.proj s₁ i₁ e₁) (.proj s₂ i₂ e₂) := by
              simp [exprEqPW, hsi, hr₁]
            exact ⟨hres, hm₁.insert hres⟩
      · have hsi' : (s₁ == s₂ && i₁ == i₂) = false := Bool.eq_false_iff.mpr hsi
        simp only [hsi', Bool.not_false, ↓reduceIte]
        exact ⟨by simp [exprEqPW, hsi'], hm⟩
    | _ => exact ⟨rfl, hm⟩

/-- Fast pointer-first + DAG-memoized `exprEqPW`, proved equal via
`exprEqPW_eq_fast`. -/
@[specialize md] def exprEqPWFast {md : Mode} (a b : @& Expr md) : Bool :=
  match exprEqPWQuick 6 a b with
  | .eq => true
  | .ne => false
  | .overflow => (exprEqPWMemo ∅ a b).1

private theorem exprEqPWFast_eq {md : Mode} (a b : Expr md) :
    exprEqPWFast a b = exprEqPW a b := by
  unfold exprEqPWFast
  have hq := exprEqPWQuick_spec 6 a b
  cases h : exprEqPWQuick 6 a b with
  | eq => exact (hq.1 h).symm
  | ne => exact (hq.2 h).symm
  | overflow => exact (exprEqPWMemo_spec a b ∅ (EqMemoInv.empty exprEqPW)).1

@[csimp] theorem exprEqPW_eq_fast : @exprEqPW = @exprEqPWFast := by
  funext md a b
  exact (exprEqPWFast_eq a b).symm

/-- Concrete-mode `withPtrEq` wrapper for `List (Expr md)`. -/
@[inline, specialize md] def withExprListPtrEq {md : Mode} (a b : @& List (Expr md))
    (k : Unit → Bool) (h : a = b → k () = true) : Bool :=
  match md, a, b, h with
  | .anon, a, b, h => withPtrEq a b k h
  | .meta, a, b, h => withPtrEq a b k h
  | .source, a, b, h => withPtrEq a b k h

private theorem withExprListPtrEq_eq {md : Mode} (a b : List (Expr md))
    (k : Unit → Bool) (h : a = b → k () = true) :
    withExprListPtrEq a b k h = k () := by
  cases md <;> rfl

/-- Pointer-short-circuiting `exprListEqGeran`. -/
@[specialize md] def exprListEqGeranSub {md : Mode} :
    (xs ys : @& List (Expr md)) → { b : Bool // b = exprListEqGeran xs ys }
  | [], [] => ⟨true, rfl⟩
  | xs@(x :: xt), ys@(y :: yt) =>
    ⟨withExprListPtrEq xs ys
      (fun _ => exprEqGeranFast x y && (exprListEqGeranSub xt yt).1)
      (fun h => by
        have hcons : x :: xt = y :: yt := by
          rename_i h1 h2
          exact h1.symm.trans (h.trans h2)
        cases hcons
        simp only [exprEqGeranFast_eq, exprEqGeran_refl, (exprListEqGeranSub xt xt).2,
          exprListEqGeran_refl, Bool.and_self]),
     by
       simp only [withExprListPtrEq_eq, exprEqGeranFast_eq, (exprListEqGeranSub xt yt).2,
         exprListEqGeran]⟩
  | [], _ :: _ => ⟨false, rfl⟩
  | _ :: _, [] => ⟨false, rfl⟩

/-- Fast pointer-first `exprListEqGeran`, proved equal via
`exprListEqGeran_eq_fast`. -/
@[inline, specialize md] def exprListEqGeranFast {md : Mode} (xs ys : @& List (Expr md)) : Bool :=
  (exprListEqGeranSub xs ys).1

@[csimp] theorem exprListEqGeran_eq_fast : @exprListEqGeran = @exprListEqGeranFast := by
  funext md xs ys
  exact (exprListEqGeranSub xs ys).2.symm


/-- Equivalence of two `AuxClassEntry` values (same container key, Géran-equivalent
levels, `exprEqGeran`-equal parameter expressions). -/
def AuxClassEntry.equiv (a b : AuxClassEntry md) : Bool :=
  a.ind == b.ind && levelListEquiv a.lvls b.lvls && exprListEqGeran a.ds b.ds

/-- Check if an expression `e` is an exact-arity syntactic nested inductive
application `I.{us} p_1 ... p_{nparams}` where `I` is a stored container
inductive (`I ≠ quotName`, `I ∉ blockNames`), `args.length == caps.nparams`,
and some parameter argument mentions a block member. Returns `(us, ps, caps.all)`.
(Over-applied/indexed calls `I.{us} p⃗ idx⃗` descend structurally on `.app g a`
so `g` hits this exact-arity match first, then each `idx_j` is scanned in order!) -/
def auxNestedOcc? (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md))
    (e : Expr md) : Option (List Level × List (Expr md) × List (Key md)) :=
  match e.getAppFn with
  | .const I us =>
    if blockNames.contains I || I == quotName then none
    else
      match find? I with
      | some (.indInfo _ caps) =>
        let args := e.getAppArgs
        if !caps.all.isEmpty && args.length == caps.nparams &&
            args.any (fun x => x.mentionsAnyConstMemo blockNames) then
          some (us, args, caps.all)
        else none
      | _ => none
  | _ => none

/-- Append every member of container group `all` at `(us, ps)` to `acc`,
deduplicating modulo `AuxClassEntry.equiv` (preserving Lean's exact order). -/
def auxAddMembers (ps : List (Expr md)) (us : List Level) :
    List (Key md) → List (AuxClassEntry md) → List (AuxClassEntry md)
  | [], acc => acc
  | I :: rest, acc =>
    let entry : AuxClassEntry md := ⟨I, us, ps⟩
    let acc' := if acc.any (AuxClassEntry.equiv entry) then acc else acc ++ [entry]
    auxAddMembers ps us rest acc'

/-- Pre-order syntactic scan of expression `e` (already opened at the block's
canonical parameter fvars `params`, so any loose `bvar` is a local binder below
the `nP` parameters), matching Lean's `elim_nested_inductive_fn::replace`
(`IC:1023-1178`).
Returns `none` if a nested occurrence's parameter arguments contain any loose
bound variable (`IC:1052-1053`: rejected as `.invalid`). -/
def auxNestedScan (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    Expr md → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | _, none => none
  | .app g a, some acc =>
    if (Expr.app g a).mentionsAnyConstMemo blockNames then
      match auxNestedOcc? find? blockNames (.app g a) with
      | some (us, ps, allMembers) =>
        -- IC:1052-1053: container parameters cannot depend on local binders
        if ps.all (·.looseBVarsBounded 0) then
          some (auxAddMembers ps us allMembers acc)
        else none
      | none => auxNestedScan find? blockNames a (auxNestedScan find? blockNames g (some acc))
    else some acc
  | .lam t b _, some acc =>
    if (Expr.lam t b default).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames b (auxNestedScan find? blockNames t (some acc))
    else some acc
  | .forallE t b _, some acc =>
    if (Expr.forallE t b default).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames b (auxNestedScan find? blockNames t (some acc))
    else some acc
  | .letE t v b _, some acc =>
    if (Expr.letE t v b default).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames b
        (auxNestedScan find? blockNames v (auxNestedScan find? blockNames t (some acc)))
    else some acc
  | .proj s i x, some acc =>
    if (Expr.proj s i x).mentionsAnyConstMemo blockNames then
      auxNestedScan find? blockNames x (some acc)
    else some acc
  | .bvar _, some acc | .fvar _ _, some acc | .sort _, some acc
  | .const _ _, some acc | .lit _, some acc => some acc

def auxNestedScanList (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    List (Expr md) → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | [], o => o
  | x :: xs, o => auxNestedScanList find? blockNames xs (auxNestedScan find? blockNames x o)

/-- Compute the instantiated constructor bodies of auxiliary entry `e` (whose
`e.ds` are already bvar-closed expressions over the block's `params` fvars). -/
def auxEntryCtorBodies (find? : Key md → Option (ConstantInfo md)) (e : AuxClassEntry md) :
    Option (List (Expr md)) :=
  match find? e.ind with
  | some (.indInfo cvI caps) =>
    caps.ctors.mapM fun cn =>
      match find? cn with
      | some (.ctorInfo cvC _ _) =>
        instPisWith e.ds (cvC.type.instantiateLevelParams cvI.levelParams e.lvls)
      | _ => none
  | _ => none

/-- BFS worklist over derived auxiliary entries up to `fuel` iterations. -/
def auxNestedWalk (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    Nat → Nat → List (AuxClassEntry md) → Option (List (AuxClassEntry md))
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    match acc[i]? with
    | none => some acc
    | some e =>
      match auxEntryCtorBodies find? e with
      | none => none
      | some bodies =>
        match auxNestedScanList find? blockNames bodies (some acc) with
        | none => none
        | some acc' => auxNestedWalk find? blockNames fuel (i + 1) acc'

/-- **Gate G3**: compute Lean `v4.34.1`'s exact ordered list `A_L` of auxiliary
container classes from the block's declared constructors, opened at the block's
canonical parameter variables `params` (`fvar 0 .. fvar (nP-1)`).
`maxEntries` bounds the BFS worklist (set to `p.recs.length + 1` plus slack). -/
def computeAuxClasses {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md))
    (nP : Nat) (params : List (Expr md)) (rawCtors : List (ConstantVal md × Nat))
    (maxEntries : Nat) : m (List (AuxClassEntry md)) := do
  unless params.length == nP do
    throw (.internal "nested auxiliary scan: parameter count mismatch")
  let bodies ← unwrapOr
    (rawCtors.mapM fun c => instPisWith params c.1.type)
    (.invalid "nested auxiliary scan: constructor does not bind block parameters")
  let seed ← unwrapOr (auxNestedScanList find? blockNames bodies (some []))
    (.invalid "nested positivity: nested inductive datatypes parameters cannot contain \
      local variables")
  unwrapOr (auxNestedWalk find? blockNames (maxEntries + 1) 0 seed)
    (.invalid "nested auxiliary scan: auxiliary worklist exceeded recursor family or failed")

/-- **Gate G4**: look up the exact class ordinal `0 ..< k + |A_L|` of a
recursive/nested field's target application `I.{us} args` against the block's
members (`0..k-1`) and Lean's derived auxiliary list `A_L` (`k..k+|A_L|-1`). -/
def auxTargetClassIdx? (memberNames : List (Key md)) (blockLvls : List Level)
    (nP : Nat) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (I : Key md) (us : List Level) (args : List (Expr md)) : Option Nat :=
  match memberNames.findIdx? (· == I) with
  | some t =>
    if levelListEquiv us blockLvls && exprListEqGeran (args.take nP) params then some t
    else none
  | none =>
    (auxList.findIdx? fun e =>
      e.ind == I && levelListEquiv us e.lvls && exprListEqGeran (args.take e.ds.length) e.ds).map
      (memberNames.length + ·)

/-- **Gate G3 list check (with hazard-2 decline)**: verify that the input
recursor family's outside motive classes equal `A_L` as an ordered list
(modulo Géran equivalence and `Expr.resetMeta`).
If the input has MORE outside classes than `A_L` yet every input class matches
some entry of `A_L` (Gate G3 hazard 2: two Lean-distinct level spellings that
collapse under Géran equivalence), **decline** (`.notImplemented`) instead of
rejecting! -/
def checkAuxClassesMatch {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (derived : List (AuxClassEntry md)) (got : List (AuxClassEntry md)) : m Unit := do
  if got.length == derived.length &&
      (derived.zip got).all (fun p => AuxClassEntry.equiv p.1 p.2) then
    pure ()
  else if derived.length < got.length &&
      got.all (fun g => derived.any (AuxClassEntry.equiv g)) then
    throw (.notImplemented "nested auxiliary classes: two distinct level spellings \
      collapsed under level equivalence (Gate G3 hazard 2)")
  else
    throw (.invalid "nested auxiliary classes: recursor motive classes do not match \
      Lean's derived auxiliary inductive list (Gate G3)")

end Ix.Kernel
