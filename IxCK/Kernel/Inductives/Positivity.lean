module

public import IxCK.Kernel.Inductives.NativeParts
public import IxCK.Kernel.Inductives.SumInstall

@[expose] public section

/-!
# Positivity through containers — ONE function, GATED (`Positivity`)

Ported from `con-leche` `7efab4142:ConLeche/Kernel/Inductives/Positivity.lean`
with:
* `4b413316a` Gate G2 (`nestUniform` / `check_uniform_ind_occs` on raw pre-zeta
  constructors, blocking `restrict_a27`, `uh_let_erase_*`, `uh_root_*`,
  `uh_param_domain`),
* `D13 §1.3` executed syntactic scans (`Expr.memberFree`, `Expr.noFvarIn`),
* zero new `@[csimp]` attributes (memoized DAG helpers paired with direct
  equality theorems to their pure structural specs).
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel

/-! ## Executed syntactic scans (D13 §1.3) and memoized DAG walks -/

/-- Cheap executable check: `e` mentions no constant or projection structure key
in `names`. Mirrors `Uniform.exprMemberFree` for `D13 §1.3` carried normal forms. -/
def Expr.memberFree (names : List (Key md)) : Expr md → Bool
  | .bvar _ | .sort _ | .fvar _ _ | .lit _ => true
  | .const n _ => !names.contains n
  | .app f a => f.memberFree names && a.memberFree names
  | .lam ty b _ | .forallE ty b _ => ty.memberFree names && b.memberFree names
  | .letE ty v b _ => ty.memberFree names && v.memberFree names && b.memberFree names
  | .proj sn _ e => !names.contains sn && e.memberFree names

/-- Cheap executable check: `e` contains no `.fvar idx _` with `lo ≤ idx < hi`. -/
def Expr.noFvarIn (lo hi : Nat) : Expr md → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit _ => true
  | .fvar idx _ => !(lo ≤ idx && idx < hi)
  | .app f a => f.noFvarIn lo hi && a.noFvarIn lo hi
  | .lam ty b _ | .forallE ty b _ => ty.noFvarIn lo hi && b.noFvarIn lo hi
  | .letE ty v b _ => ty.noFvarIn lo hi && v.noFvarIn lo hi && b.noFvarIn lo hi
  | .proj _ _ e => e.noFvarIn lo hi

/-- Does any of the constants `names` occur in `e`? Syntactic walk (`fvar`
annotations included; `.proj` names its structure). -/
def Expr.mentionsAnyConst (names : List (Key md)) : Expr md → Bool
  | .bvar _ | .sort _ | .lit _ => false
  | .const n _ => names.contains n
  | .fvar _ ty => ty.mentionsAnyConst names
  | .app f a => f.mentionsAnyConst names || a.mentionsAnyConst names
  | .lam ty b _ | .forallE ty b _ => ty.mentionsAnyConst names || b.mentionsAnyConst names
  | .letE ty v b _ =>
    ty.mentionsAnyConst names || v.mentionsAnyConst names || b.mentionsAnyConst names
  | .proj s _ e => names.contains s || e.mentionsAnyConst names

/-- Memoized `mentionsAnyConst` for DAG-shared terms. -/
def Expr.mentionsAnyGo (names : List (Key md)) (memo : Std.HashMap (Expr md) Bool) :
    Expr md → Bool × Std.HashMap (Expr md) Bool
  | .bvar _ | .sort _ | .lit _ => (false, memo)
  | .const n _ => (names.contains n, memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Bool × Std.HashMap (Expr md) Bool :=
        match e with
        | .fvar _ ty => mentionsAnyGo names memo ty
        | .app f a =>
          let (b₁, memo) := mentionsAnyGo names memo f
          if b₁ then (true, memo) else mentionsAnyGo names memo a
        | .lam ty body _ | .forallE ty body _ =>
          let (b₁, memo) := mentionsAnyGo names memo ty
          if b₁ then (true, memo) else mentionsAnyGo names memo body
        | .letE ty val body _ =>
          let (b₁, memo) := mentionsAnyGo names memo ty
          if b₁ then (true, memo) else
          let (b₂, memo) := mentionsAnyGo names memo val
          if b₂ then (true, memo) else mentionsAnyGo names memo body
        | .proj s _ sub =>
          if names.contains s then (true, memo) else mentionsAnyGo names memo sub
        | e => (e.mentionsAnyConst names, memo)
      (r, memo.insert e r)

def MentionsAnyMemoInv (names : List (Key md)) (memo : Std.HashMap (Expr md) Bool) : Prop :=
  ∀ (k : Expr md) (r : Bool), memo[k]? = some r → r = k.mentionsAnyConst names

theorem MentionsAnyMemoInv.insert {names : List (Key md)} {memo : Std.HashMap (Expr md) Bool}
    (hm : MentionsAnyMemoInv names memo) {e : Expr md} {r : Bool}
    (heq : r = e.mentionsAnyConst names) :
    MentionsAnyMemoInv names (memo.insert e r) := by
  intro e' r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq; cases hk; rw [← eq_of_beq hbeq]; exact heq
  · exact hm e' r' hk

theorem Expr.mentionsAnyGo_spec {names : List (Key md)} :
    ∀ (e : Expr md) (memo : Std.HashMap (Expr md) Bool), MentionsAnyMemoInv names memo →
      (mentionsAnyGo names memo e).1 = e.mentionsAnyConst names ∧
        MentionsAnyMemoInv names (mentionsAnyGo names memo e).2 := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro memo hm; exact ⟨rfl, hm⟩
  | fvar _ _ ih =>
    intro memo hm; rw [mentionsAnyGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ih memo hm
      exact ⟨by simp [mentionsAnyConst, h1], h2.insert (by simp [mentionsAnyConst, h1])⟩
  | app f a ihf iha =>
    intro memo hm; rw [mentionsAnyGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ihf memo hm
      dsimp only
      by_cases hb : (mentionsAnyGo names memo f).1 = true
      · rw [if_pos hb]
        have h : true = (Expr.app f a).mentionsAnyConst names := by
          simp [mentionsAnyConst, ← h1, hb]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb]
        have hf : f.mentionsAnyConst names = false := by rw [← h1]; simpa using hb
        obtain ⟨h3, h4⟩ := iha _ h2
        have h : (mentionsAnyGo names (mentionsAnyGo names memo f).2 a).1 =
            (Expr.app f a).mentionsAnyConst names := by simp [mentionsAnyConst, hf, h3]
        exact ⟨h, h4.insert h⟩
  | lam t b bm iht ihb =>
    intro memo hm; rw [mentionsAnyGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      dsimp only
      by_cases hb : (mentionsAnyGo names memo t).1 = true
      · rw [if_pos hb]
        have h : true = (Expr.lam t b bm).mentionsAnyConst names := by
          simp [mentionsAnyConst, ← h1, hb]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb]
        have ht : t.mentionsAnyConst names = false := by rw [← h1]; simpa using hb
        obtain ⟨h3, h4⟩ := ihb _ h2
        have h : (mentionsAnyGo names (mentionsAnyGo names memo t).2 b).1 =
            (Expr.lam t b bm).mentionsAnyConst names := by simp [mentionsAnyConst, ht, h3]
        exact ⟨h, h4.insert h⟩
  | forallE t b bm iht ihb =>
    intro memo hm; rw [mentionsAnyGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      dsimp only
      by_cases hb : (mentionsAnyGo names memo t).1 = true
      · rw [if_pos hb]
        have h : true = (Expr.forallE t b bm).mentionsAnyConst names := by
          simp [mentionsAnyConst, ← h1, hb]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb]
        have ht : t.mentionsAnyConst names = false := by rw [← h1]; simpa using hb
        obtain ⟨h3, h4⟩ := ihb _ h2
        have h : (mentionsAnyGo names (mentionsAnyGo names memo t).2 b).1 =
            (Expr.forallE t b bm).mentionsAnyConst names := by simp [mentionsAnyConst, ht, h3]
        exact ⟨h, h4.insert h⟩
  | letE t v b lm iht ihv ihb =>
    intro memo hm; rw [mentionsAnyGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      dsimp only
      by_cases hb1 : (mentionsAnyGo names memo t).1 = true
      · rw [if_pos hb1]
        have h : true = (Expr.letE t v b lm).mentionsAnyConst names := by
          simp [mentionsAnyConst, ← h1, hb1]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb1]
        have ht : t.mentionsAnyConst names = false := by rw [← h1]; simpa using hb1
        obtain ⟨h3, h4⟩ := ihv _ h2
        by_cases hb2 : (mentionsAnyGo names (mentionsAnyGo names memo t).2 v).1 = true
        · rw [if_pos hb2]
          have h : true = (Expr.letE t v b lm).mentionsAnyConst names := by
            simp [mentionsAnyConst, ht, ← h3, hb2]
          exact ⟨h, h4.insert h⟩
        · rw [if_neg hb2]
          have hv : v.mentionsAnyConst names = false := by rw [← h3]; simpa using hb2
          obtain ⟨h5, h6⟩ := ihb _ h4
          have h : (mentionsAnyGo names (mentionsAnyGo names (mentionsAnyGo names memo t).2 v).2 b).1 =
              (Expr.letE t v b lm).mentionsAnyConst names := by
            simp [mentionsAnyConst, ht, hv, h5]
          exact ⟨h, h6.insert h⟩
  | proj s i sub ih =>
    intro memo hm; rw [mentionsAnyGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · dsimp only
      by_cases hs : names.contains s = true
      · rw [if_pos hs]
        have h : true = (Expr.proj s i sub).mentionsAnyConst names := by
          simp only [mentionsAnyConst, hs, Bool.true_or]
        exact ⟨h, hm.insert h⟩
      · rw [if_neg hs]
        have hsf : names.contains s = false := by simpa using hs
        obtain ⟨h1, h2⟩ := ih memo hm
        have h : (mentionsAnyGo names memo sub).1 = (Expr.proj s i sub).mentionsAnyConst names := by
          simp only [mentionsAnyConst, hsf, Bool.false_or, h1]
        exact ⟨h, h2.insert h⟩

def Expr.mentionsAnyConstMemo (names : List (Key md)) (e : Expr md) : Bool :=
  (e.mentionsAnyGo names {}).1

theorem Expr.mentionsAnyConstMemo_eq (names : List (Key md)) (e : Expr md) :
    e.mentionsAnyConstMemo names = e.mentionsAnyConst names :=
  (Expr.mentionsAnyGo_spec e {} (fun _ _ h => by simp at h)).1

/-- Which member of the block a head expression names, at the block's own level
parameters (`none` at any other head, including a member at other levels). -/
def memberIdxAt? (names : List (Key md)) (lvls : List Level) : Expr md → Option Nat
  | .const n us => if us == lvls then names.findIdx? (· == n) else none
  | _ => none

/-! ## `nestOcc`: does `e` mention a member constant or a hole in `[lo, hi)`? -/

/-- Does `e` mention a block member constant in `names` (including `.proj`
struct names) OR a hole free variable `fvar i _` with `lo ≤ i < hi`?
Note: does NOT descend into `fvar` type annotations (only checks the `fvar` index). -/
def Expr.nestOcc (names : List (Key md)) (lo hi : Nat) : Expr md → Bool
  | .bvar _ | .sort _ | .lit _ => false
  | .const n _ => names.contains n
  | .fvar i _ => decide (lo ≤ i && i < hi)
  | .app f a => f.nestOcc names lo hi || a.nestOcc names lo hi
  | .lam t b _ | .forallE t b _ => t.nestOcc names lo hi || b.nestOcc names lo hi
  | .letE t v b _ => t.nestOcc names lo hi || v.nestOcc names lo hi || b.nestOcc names lo hi
  | .proj s _ e => names.contains s || e.nestOcc names lo hi

def Expr.nestOccGo (names : List (Key md)) (lo hi : Nat) (memo : Std.HashMap (Expr md) Bool) :
    Expr md → Bool × Std.HashMap (Expr md) Bool
  | .bvar _ | .sort _ | .lit _ => (false, memo)
  | .const n _ => (names.contains n, memo)
  | .fvar i _ => (decide (lo ≤ i && i < hi), memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Bool × Std.HashMap (Expr md) Bool :=
        match e with
        | .app f a =>
          let (b₁, memo) := nestOccGo names lo hi memo f
          if b₁ then (true, memo) else nestOccGo names lo hi memo a
        | .lam t b _ | .forallE t b _ =>
          let (b₁, memo) := nestOccGo names lo hi memo t
          if b₁ then (true, memo) else nestOccGo names lo hi memo b
        | .letE t v b _ =>
          let (b₁, memo) := nestOccGo names lo hi memo t
          if b₁ then (true, memo) else
          let (b₂, memo) := nestOccGo names lo hi memo v
          if b₂ then (true, memo) else nestOccGo names lo hi memo b
        | .proj s _ sub =>
          if names.contains s then (true, memo) else nestOccGo names lo hi memo sub
        | e => (e.nestOcc names lo hi, memo)
      (r, memo.insert e r)

def NestOccMemoInv (names : List (Key md)) (lo hi : Nat) (memo : Std.HashMap (Expr md) Bool) : Prop :=
  ∀ (k : Expr md) (v : Bool), memo[k]? = some v → v = k.nestOcc names lo hi

theorem NestOccMemoInv.insert {names : List (Key md)} {lo hi : Nat}
    {memo : Std.HashMap (Expr md) Bool} (hm : NestOccMemoInv names lo hi memo)
    {e : Expr md} {r : Bool} (heq : r = e.nestOcc names lo hi) :
    NestOccMemoInv names lo hi (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq; cases hk; rw [← eq_of_beq hbeq]; exact heq
  · exact hm k v hk

theorem Expr.nestOccGo_spec {names : List (Key md)} {lo hi : Nat} :
    ∀ (e : Expr md) {memo : Std.HashMap (Expr md) Bool}, NestOccMemoInv names lo hi memo →
      (e.nestOccGo names lo hi memo).1 = e.nestOcc names lo hi ∧
        NestOccMemoInv names lo hi (e.nestOccGo names lo hi memo).2 := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | const _ _ | fvar _ _ => intro memo hm; exact ⟨rfl, hm⟩
  | app f a ihf iha =>
    intro memo hm; rw [nestOccGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ihf hm
      dsimp only
      by_cases hb : (f.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb]
        have h : true = (Expr.app f a).nestOcc names lo hi := by simp [nestOcc, ← h1, hb]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb]
        have hf : f.nestOcc names lo hi = false := by rw [← h1]; simpa using hb
        obtain ⟨h3, h4⟩ := iha h2
        have h : (a.nestOccGo names lo hi (f.nestOccGo names lo hi memo).2).1 =
            (Expr.app f a).nestOcc names lo hi := by simp [nestOcc, hf, h3]
        exact ⟨h, h4.insert h⟩
  | lam t b bm iht ihb =>
    intro memo hm; rw [nestOccGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      dsimp only
      by_cases hb : (t.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb]
        have h : true = (Expr.lam t b bm).nestOcc names lo hi := by simp [nestOcc, ← h1, hb]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb]
        have ht : t.nestOcc names lo hi = false := by rw [← h1]; simpa using hb
        obtain ⟨h3, h4⟩ := ihb h2
        have h : (b.nestOccGo names lo hi (t.nestOccGo names lo hi memo).2).1 =
            (Expr.lam t b bm).nestOcc names lo hi := by simp [nestOcc, ht, h3]
        exact ⟨h, h4.insert h⟩
  | forallE t b bm iht ihb =>
    intro memo hm; rw [nestOccGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      dsimp only
      by_cases hb : (t.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb]
        have h : true = (Expr.forallE t b bm).nestOcc names lo hi := by simp [nestOcc, ← h1, hb]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb]
        have ht : t.nestOcc names lo hi = false := by rw [← h1]; simpa using hb
        obtain ⟨h3, h4⟩ := ihb h2
        have h : (b.nestOccGo names lo hi (t.nestOccGo names lo hi memo).2).1 =
            (Expr.forallE t b bm).nestOcc names lo hi := by simp [nestOcc, ht, h3]
        exact ⟨h, h4.insert h⟩
  | letE t v b lm iht ihv ihb =>
    intro memo hm; rw [nestOccGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      dsimp only
      by_cases hb1 : (t.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb1]
        have h : true = (Expr.letE t v b lm).nestOcc names lo hi := by simp [nestOcc, ← h1, hb1]
        exact ⟨h, h2.insert h⟩
      · rw [if_neg hb1]
        have ht : t.nestOcc names lo hi = false := by rw [← h1]; simpa using hb1
        obtain ⟨h3, h4⟩ := ihv h2
        by_cases hb2 : (v.nestOccGo names lo hi (t.nestOccGo names lo hi memo).2).1 = true
        · rw [if_pos hb2]
          have h : true = (Expr.letE t v b lm).nestOcc names lo hi := by
            simp [nestOcc, ht, ← h3, hb2]
          exact ⟨h, h4.insert h⟩
        · rw [if_neg hb2]
          have hv : v.nestOcc names lo hi = false := by rw [← h3]; simpa using hb2
          obtain ⟨h5, h6⟩ := ihb h4
          have h : (b.nestOccGo names lo hi (v.nestOccGo names lo hi (t.nestOccGo names lo hi memo).2).2).1 =
              (Expr.letE t v b lm).nestOcc names lo hi := by simp [nestOcc, ht, hv, h5]
          exact ⟨h, h6.insert h⟩
  | proj s i sub ih =>
    intro memo hm; rw [nestOccGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · dsimp only
      by_cases hs : names.contains s = true
      · rw [if_pos hs]
        have h : true = (Expr.proj s i sub).nestOcc names lo hi := by
          simp only [nestOcc, hs, Bool.true_or]
        exact ⟨h, hm.insert h⟩
      · rw [if_neg hs]
        have hsf : names.contains s = false := by simpa using hs
        obtain ⟨h1, h2⟩ := ih hm
        have h : (sub.nestOccGo names lo hi memo).1 = (Expr.proj s i sub).nestOcc names lo hi := by
          simp only [nestOcc, hsf, Bool.false_or, h1]
        exact ⟨h, h2.insert h⟩

def Expr.nestOccMemo (names : List (Key md)) (lo hi : Nat) (e : Expr md) : Bool :=
  (e.nestOccGo names lo hi {}).1

theorem Expr.nestOccMemo_eq (names : List (Key md)) (lo hi : Nat) (e : Expr md) :
    e.nestOccMemo names lo hi = e.nestOcc names lo hi :=
  (Expr.nestOccGo_spec e (fun _ _ h => by simp at h)).1

/-- Notice: `nestOcc names lo hi e = false` implies `memberFree names e = true` and `noFvarIn lo hi e = true`. -/
theorem Expr.memberFree_of_nestOcc_false {names : List (Key md)} {lo hi : Nat} :
    ∀ {e : Expr md}, e.nestOcc names lo hi = false →
      e.memberFree names = true ∧ e.noFvarIn lo hi = true
  | .bvar _, _ | .sort _, _ | .lit _, _ => ⟨rfl, rfl⟩
  | .const n _, h => by
    simp only [nestOcc, memberFree, noFvarIn] at h ⊢
    exact ⟨by rw [h]; rfl, trivial⟩
  | .fvar i _, h => by
    simp only [nestOcc, memberFree, noFvarIn] at h ⊢
    refine ⟨trivial, ?_⟩
    cases hb : (decide (lo ≤ i) && decide (i < hi))
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      simp [hb.1, hb.2] at h
  | .app f a, h => by
    simp only [nestOcc, Bool.or_eq_false_iff] at h
    have hf := memberFree_of_nestOcc_false h.1
    have ha := memberFree_of_nestOcc_false h.2
    exact ⟨by simp [memberFree, hf.1, ha.1], by simp [noFvarIn, hf.2, ha.2]⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [nestOcc, Bool.or_eq_false_iff] at h
    have ht := memberFree_of_nestOcc_false h.1
    have hb := memberFree_of_nestOcc_false h.2
    exact ⟨by simp [memberFree, ht.1, hb.1], by simp [noFvarIn, ht.2, hb.2]⟩
  | .letE t v b _, h => by
    simp only [nestOcc, Bool.or_eq_false_iff] at h
    have ht := memberFree_of_nestOcc_false h.1.1
    have hv := memberFree_of_nestOcc_false h.1.2
    have hb := memberFree_of_nestOcc_false h.2
    exact ⟨by simp [memberFree, ht.1, hv.1, hb.1], by simp [noFvarIn, ht.2, hv.2, hb.2]⟩
  | .proj s _ sub, h => by
    simp only [nestOcc, Bool.or_eq_false_iff] at h
    have hs := memberFree_of_nestOcc_false h.2
    exact ⟨by simp only [memberFree, h.1, hs.1]; rfl, by simp [noFvarIn, hs.2]⟩

/-! ## Core data structures for nested positivity -/

/-- Instantiate the leading `Π` binders of `e` at `args`, in order. -/
def instPisWith : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, .forallE _ body _ => instPisWith as (body.instantiate1 a)
  | _ :: _, _ => none

/-- A container instantiation `C.{lvls} Ds`, its parameters scoped at the
block's canonical parameter variables `0 ..< nP`. -/
structure NestKey (md : Mode) where
  cname : Key md
  lvls : List Level
  ds : List (Expr md)
  deriving DecidableEq, Repr, Inhabited

/-- A hole of the positivity walk: the instantiation it stands for and its frame base. -/
structure NestHole (md : Mode) where
  key : NestKey md
  base : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Fuel slack above term depth for whnf-interleaved positivity walks. -/
def fuelSlack : Nat := 1024

/-- Memoized term depth (`fvar` annotations not descended). -/
def Expr.depthGo (memo : Std.HashMap (Expr md) Nat) : Expr md → Nat × Std.HashMap (Expr md) Nat
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _ => (1, memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Nat × Std.HashMap (Expr md) Nat :=
        match e with
        | .app f a =>
          let (d₁, memo) := depthGo memo f
          let (d₂, memo) := depthGo memo a
          (max d₁ d₂ + 1, memo)
        | .lam ty body _ | .forallE ty body _ =>
          let (d₁, memo) := depthGo memo ty
          let (d₂, memo) := depthGo memo body
          (max d₁ d₂ + 1, memo)
        | .letE ty v body _ =>
          let (d₁, memo) := depthGo memo ty
          let (d₂, memo) := depthGo memo v
          let (d₃, memo) := depthGo memo body
          (max (max d₁ d₂) d₃ + 1, memo)
        | .proj _ _ x =>
          let (d, memo) := depthGo memo x
          (d + 1, memo)
        | _ => (1, memo)
      (r, memo.insert e r)

def Expr.depth (e : Expr md) : Nat := (e.depthGo {}).1

def whnfWalkFuel (e : Expr md) : Nat := e.depth + fuelSlack

/-- The field's kind as the positivity walk classifies it. -/
inductive NestFieldKind where
  | ordinary
  | recursive (tgt : Nat)
  | reflexive (tgt : Nat)
  | inProgress
  | nested (refl : Bool)
  deriving DecidableEq, Repr, Inhabited

def NestFieldKind.flat : NestFieldKind → Bool
  | .ordinary | .recursive _ | .reflexive _ => true
  | _ => false

def nestKindsFlat (ks : List (List (List NestFieldKind))) : Bool :=
  ks.all (·.all (·.all NestFieldKind.flat))

/-- A constructor's walked normal form, recorded (K.53′). -/
structure NestCtorNf (md : Mode) where
  ctor : Key md
  lvls : List Level
  ds : List (Expr md)
  ty : Expr md
  deriving Inhabited

/-- Block context for the positivity walk. -/
structure NestCtx (md : Mode) where
  names : List (Key md)
  lps : List LevelParam
  nP : Nat
  nIdxs : List Nat
  params : List (Expr md)
  sort : Level
  find? : Key md → Option (ConstantInfo md)

/-- State carried across the positivity walk. -/
structure NestState (md : Mode) where
  keys : Array (NestKey md) := #[]
  active : List (NestKey md) := []
  ctorNfs : Array (NestCtorNf md) := #[]
  deriving Inhabited

/-- Output of `nestedBlockPositivity`. -/
structure NestedPositivity (md : Mode) where
  keys : Array (NestKey md)
  kinds : List (List (List NestFieldKind))
  normals : List (List (Expr md)) := []
  ctorNfs : Array (NestCtorNf md) := #[]
  deriving Inhabited

/-- A stored constant's entry as a constructor of `C`. -/
def nestCtorEntry (C : Key md) : ConstantInfo md → Option (ConstantVal md × Nat × Nat)
  | .ctorInfo cv nPc nF =>
    match cv.type.stripPis (nPc + nF) with
    | some (_, body) =>
      match body.getAppFn with
      | .const n _ => if n == C then some (cv, nPc, nF) else none
      | _ => none
    | none => none
  | _ => none

/-- The constructors of stored inductive `C` and its parameter count, looked up
directly via `IndCaps.{nparams, ctors}` (zero env scan). -/
def nestContainer (ctx : NestCtx md) (C : Key md) :
    Option (Nat × List (ConstantVal md × Nat)) :=
  match ctx.find? C with
  | some (.indInfo _ caps) =>
    match caps.ctors.mapM fun n => (ctx.find? n).bind (nestCtorEntry C) with
    | none => none
    | some cs =>
      match cs with
      | [] => some (caps.nparams, [])
      | (_, nPc, _) :: _ => some (nPc, cs.map fun c => (c.1, c.2.2))
  | _ => none

/-- Official's "non valid occurrence" error. -/
def nestNonValid : CheckError md :=
  .invalid "nested positivity: non valid occurrence of the datatypes being declared"

def NestCtx.hiAt (ctx : NestCtx md) (nf : Nat) : Nat := ctx.nP + ctx.names.length + nf

def NestCtx.rootHoles (ctx : NestCtx md) : List (NestHole md) :=
  ctx.names.map fun n => ⟨⟨n, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩

def nestHoleAt (ctx : NestCtx md) (prog : List (NestHole md)) (i : Nat) :
    Option (NestHole md) :=
  if ctx.nP ≤ i then (ctx.rootHoles ++ prog.reverse)[i - ctx.nP]? else none

/-! ## `replaceFVars` and `replaceApps` (with memoized DAG helpers) -/

/-- Replace the free variables `f` maps (whole replacement; annotations not descended). -/
def Expr.replaceFVars (f : Nat → Option (Expr md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => (f i).getD (.fvar i ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (replaceFVars f a) (replaceFVars f b)
  | .lam ty body m => .lam (replaceFVars f ty) (replaceFVars f body) m
  | .forallE ty body m => .forallE (replaceFVars f ty) (replaceFVars f body) m
  | .letE ty v body lm => .letE (replaceFVars f ty) (replaceFVars f v) (replaceFVars f body) lm
  | .lit l => .lit l
  | .proj s i e => .proj s i (replaceFVars f e)

def Expr.replaceFVarsGo (f : Nat → Option (Expr md)) (memo : Std.HashMap (Expr md) (Expr md)) :
    Expr md → Expr md × Std.HashMap (Expr md) (Expr md)
  | e@(.bvar _) | e@(.sort _) | e@(.lit _) | e@(.const ..) => (e, memo)
  | .fvar i ty => ((f i).getD (.fvar i ty), memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Expr md × Std.HashMap (Expr md) (Expr md) :=
        match e with
        | .app a b =>
          let (a', memo) := replaceFVarsGo f memo a
          let (b', memo) := replaceFVarsGo f memo b
          (.app a' b', memo)
        | .lam ty body m =>
          let (t, memo) := replaceFVarsGo f memo ty
          let (b, memo) := replaceFVarsGo f memo body
          (.lam t b m, memo)
        | .forallE ty body m =>
          let (t, memo) := replaceFVarsGo f memo ty
          let (b, memo) := replaceFVarsGo f memo body
          (.forallE t b m, memo)
        | .letE ty v body lm =>
          let (t, memo) := replaceFVarsGo f memo ty
          let (v', memo) := replaceFVarsGo f memo v
          let (b, memo) := replaceFVarsGo f memo body
          (.letE t v' b lm, memo)
        | .proj s i sub =>
          let (u, memo) := replaceFVarsGo f memo sub
          (.proj s i u, memo)
        | e => (e, memo)
      (r, memo.insert e r)

def ReplaceFVarsMemoInv (f : Nat → Option (Expr md)) (memo : Std.HashMap (Expr md) (Expr md)) : Prop :=
  ∀ k v, memo[k]? = some v → v = Expr.replaceFVars f k

theorem ReplaceFVarsMemoInv.insert {f : Nat → Option (Expr md)}
    {memo : Std.HashMap (Expr md) (Expr md)} (hm : ReplaceFVarsMemoInv f memo)
    {e r : Expr md} (heq : r = Expr.replaceFVars f e) :
    ReplaceFVarsMemoInv f (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq; cases hk; rw [← eq_of_beq hbeq]; exact heq
  · exact hm k v hk

theorem Expr.replaceFVarsGo_spec {f : Nat → Option (Expr md)} :
    ∀ (e : Expr md) {memo : Std.HashMap (Expr md) (Expr md)}, ReplaceFVarsMemoInv f memo →
      (Expr.replaceFVarsGo f memo e).1 = Expr.replaceFVars f e ∧
        ReplaceFVarsMemoInv f (Expr.replaceFVarsGo f memo e).2 := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | const _ _ | fvar _ _ => intro memo hm; exact ⟨rfl, hm⟩
  | app a b iha ihb =>
    intro memo hm; rw [replaceFVarsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iha hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [replaceFVars, h1, h3], h4.insert (by simp [replaceFVars, h1, h3])⟩
  | lam t b _ iht ihb =>
    intro memo hm; rw [replaceFVarsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [replaceFVars, h1, h3], h4.insert (by simp [replaceFVars, h1, h3])⟩
  | forallE t b _ iht ihb =>
    intro memo hm; rw [replaceFVarsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [replaceFVars, h1, h3], h4.insert (by simp [replaceFVars, h1, h3])⟩
  | letE t v b _ iht ihv ihb =>
    intro memo hm; rw [replaceFVarsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihv h2; obtain ⟨h5, h6⟩ := ihb h4
      exact ⟨by simp [replaceFVars, h1, h3, h5], h6.insert (by simp [replaceFVars, h1, h3, h5])⟩
  | proj s i sub ih =>
    intro memo hm; rw [replaceFVarsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      exact ⟨by simp [replaceFVars, h1], h2.insert (by simp [replaceFVars, h1])⟩

def Expr.replaceFVarsMemo (f : Nat → Option (Expr md)) (e : Expr md) : Expr md :=
  (Expr.replaceFVarsGo f {} e).1

theorem Expr.replaceFVarsMemo_eq (f : Nat → Option (Expr md)) (e : Expr md) :
    e.replaceFVarsMemo f = e.replaceFVars f :=
  (Expr.replaceFVarsGo_spec e (fun _ _ h => by simp at h)).1

/-- The holes read back under the frames `prog` (innermost first). -/
def nestHoleImg (ctx : NestCtx md) : List (NestHole md) → Nat → Option (Expr md)
  | [], i =>
    if ctx.nP ≤ i ∧ i < ctx.hiAt 0 then
      some (Expr.mkAppN (.const (ctx.names.getD (i - ctx.nP) default) (ctx.lps.map .param))
        ctx.params)
    else none
  | h :: prog, i =>
    if i = ctx.hiAt prog.length then
      some (Expr.mkAppN (.const h.key.cname h.key.lvls)
        (h.key.ds.map (·.replaceFVarsMemo (nestHoleImg ctx prog))))
    else nestHoleImg ctx prog i

/-- `e` is a constant applied to EXACTLY placeholder variables `fvar b, ..., fvar (b + n - 1)`. -/
def Expr.phApp? (b : Nat) : Expr md → Nat → Option (Key md × List Level)
  | .const c us, 0 => some (c, us)
  | .app f (.fvar j _), n + 1 => if j = b + n then phApp? b f n else none
  | _, _ => none

def Expr.appHole? (f : Key md → List Level → Option (Expr md)) (b n : Nat) (e : Expr md) :
    Option (Expr md) :=
  (e.phApp? b n).bind fun p => f p.1 p.2

/-- Whole-application pre-order replacement. -/
def Expr.replaceApps (f : Key md → List Level → Option (Expr md)) (b n : Nat) : Expr md → Expr md
  | .app a x => ((Expr.app a x).appHole? f b n).getD
      (.app (replaceApps f b n a) (replaceApps f b n x))
  | .const c us => ((Expr.const c us).appHole? f b n).getD (.const c us)
  | .lam t body m => .lam (replaceApps f b n t) (replaceApps f b n body) m
  | .forallE t body m => .forallE (replaceApps f b n t) (replaceApps f b n body) m
  | .letE t v body lm =>
    .letE (replaceApps f b n t) (replaceApps f b n v) (replaceApps f b n body) lm
  | .proj s i x => .proj s i (replaceApps f b n x)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

def Expr.replaceAppsGo (f : Key md → List Level → Option (Expr md)) (b n : Nat)
    (memo : Std.HashMap (Expr md) (Expr md)) : Expr md → Expr md × Std.HashMap (Expr md) (Expr md)
  | e@(.bvar _) | e@(.sort _) | e@(.lit _) | e@(.fvar ..) => (e, memo)
  | .const c us => (((Expr.const c us).appHole? f b n).getD (.const c us), memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Expr md × Std.HashMap (Expr md) (Expr md) :=
        match e with
        | .app a x =>
          match (Expr.app a x).appHole? f b n with
          | some h => (h, memo)
          | none =>
            let (a', memo) := replaceAppsGo f b n memo a
            let (x', memo) := replaceAppsGo f b n memo x
            (.app a' x', memo)
        | .lam t body m =>
          let (t', memo) := replaceAppsGo f b n memo t
          let (body', memo) := replaceAppsGo f b n memo body
          (.lam t' body' m, memo)
        | .forallE t body m =>
          let (t', memo) := replaceAppsGo f b n memo t
          let (body', memo) := replaceAppsGo f b n memo body
          (.forallE t' body' m, memo)
        | .letE t v body lm =>
          let (t', memo) := replaceAppsGo f b n memo t
          let (v', memo) := replaceAppsGo f b n memo v
          let (body', memo) := replaceAppsGo f b n memo body
          (.letE t' v' body' lm, memo)
        | .proj s i x =>
          let (x', memo) := replaceAppsGo f b n memo x
          (.proj s i x', memo)
        | e => (e, memo)
      (r, memo.insert e r)

def ReplaceAppsMemoInv (f : Key md → List Level → Option (Expr md)) (b n : Nat)
    (memo : Std.HashMap (Expr md) (Expr md)) : Prop :=
  ∀ k v, memo[k]? = some v → v = Expr.replaceApps f b n k

theorem ReplaceAppsMemoInv.insert {f : Key md → List Level → Option (Expr md)} {b n : Nat}
    {memo : Std.HashMap (Expr md) (Expr md)} (hm : ReplaceAppsMemoInv f b n memo)
    {e r : Expr md} (heq : r = Expr.replaceApps f b n e) :
    ReplaceAppsMemoInv f b n (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq; cases hk; rw [← eq_of_beq hbeq]; exact heq
  · exact hm k v hk

theorem Expr.replaceAppsGo_spec {f : Key md → List Level → Option (Expr md)} {b n : Nat} :
    ∀ (e : Expr md) {memo : Std.HashMap (Expr md) (Expr md)}, ReplaceAppsMemoInv f b n memo →
      (Expr.replaceAppsGo f b n memo e).1 = Expr.replaceApps f b n e ∧
        ReplaceAppsMemoInv f b n (Expr.replaceAppsGo f b n memo e).2 := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ | fvar _ _ | const _ _ => intro memo hm; exact ⟨rfl, hm⟩
  | app a x iha ihx =>
    intro memo hm; rw [replaceAppsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · dsimp only
      cases hh : (Expr.app a x).appHole? f b n with
      | some h =>
        exact ⟨by simp [replaceApps, hh], hm.insert (by simp [replaceApps, hh])⟩
      | none =>
        obtain ⟨h1, h2⟩ := iha hm; obtain ⟨h3, h4⟩ := ihx h2
        exact ⟨by simp [replaceApps, hh, h1, h3], h4.insert (by simp [replaceApps, hh, h1, h3])⟩
  | lam t body _ iht ihb =>
    intro memo hm; rw [replaceAppsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [replaceApps, h1, h3], h4.insert (by simp [replaceApps, h1, h3])⟩
  | forallE t body _ iht ihb =>
    intro memo hm; rw [replaceAppsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      exact ⟨by simp [replaceApps, h1, h3], h4.insert (by simp [replaceApps, h1, h3])⟩
  | letE t v body _ iht ihv ihb =>
    intro memo hm; rw [replaceAppsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihv h2; obtain ⟨h5, h6⟩ := ihb h4
      exact ⟨by simp [replaceApps, h1, h3, h5], h6.insert (by simp [replaceApps, h1, h3, h5])⟩
  | proj s i x ih =>
    intro memo hm; rw [replaceAppsGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      exact ⟨by simp [replaceApps, h1], h2.insert (by simp [replaceApps, h1])⟩

def Expr.replaceAppsMemo (f : Key md → List Level → Option (Expr md)) (b n : Nat)
    (e : Expr md) : Expr md :=
  (Expr.replaceAppsGo f b n {} e).1

theorem Expr.replaceAppsMemo_eq (f : Key md → List Level → Option (Expr md)) (b n : Nat)
    (e : Expr md) : e.replaceAppsMemo f b n = e.replaceApps f b n :=
  (Expr.replaceAppsGo_spec e (fun _ _ h => by simp at h)).1

/-- Canonical parameter placeholders `fvar 0, ..., fvar (n - 1)`. -/
def nestPhs (n : Nat) : List (Expr md) := (List.range n).map fun i => .fvar i (.sort .zero)

/-- Canonical whole-application substitution of group `names` at levels `us` over `n` params. -/
def nestCanonSub (names : List (Key md)) (us : List Level) (n : Nat) :
    Key md → List Level → Option (Expr md) :=
  fun c v => if v == us then (names.findIdx? (· == c)).map fun m => .fvar (n + m) (.sort .zero)
    else none

/-- Stored constructor type, canonically abstracted at placeholder parameters. -/
def nestCanonCrest (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    Option (Expr md) :=
  (instPisWith (nestPhs n) cty).map (·.replaceAppsMemo (nestCanonSub names us n) 0 n)

/-- Key variable replacement: canonical params `0..|ds|-1` → `ds`, canonical holes → `holes`. -/
def nestKeyMap (ds holes : List (Expr md)) : Nat → Option (Expr md) :=
  fun i => if i < ds.length then ds[i]? else holes[i - ds.length]?

/-- Stored constructor type instantiated at key `(us, ds)` with frame holes `holes`. -/
def nestCrest (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : Option (Expr md) :=
  (nestCanonCrest names us ds.length cty).map (·.replaceFVarsMemo (nestKeyMap ds holes))

/-! ## Gate G2: `check_uniform_ind_occs` (`4b413316a:Positivity.lean:1021-1055`) -/

/-- Does a member or hole occur in one of the first `n` binder domains of `e`? -/
def Expr.piDomsOcc (names : List (Key md)) (lo hi : Nat) : Nat → Expr md → Bool
  | 0, _ => false
  | n + 1, .forallE d b _ => d.nestOccMemo names lo hi || piDomsOcc names lo hi n b
  | _ + 1, _ => false

/-- Root frame canonical crest of constructor `cv` at the block's levels. -/
def nestRootCanon (ctx : NestCtx md) (cv : ConstantVal md) : Option (Expr md) :=
  nestCanonCrest ctx.names (ctx.lps.map .param) ctx.nP
    (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param))

/-- Official `check_uniform_ind_occs` at one constructor `cv` (run on BOTH raw
pre-zeta constructors for Gate G2 and annotated constructors). -/
def nestUniformOk (ctx : NestCtx md) (cv : ConstantVal md) : Bool :=
  !cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP &&
    match nestRootCanon ctx cv with
    | some crest => !crest.nestOccMemo ctx.names 0 0
    | none => false

/-- Gate G2: uniform-occurrence check across all constructors of all members. -/
def nestUniform {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]
    (ctx : NestCtx md) (ctorss : List (List (ConstantVal md × Nat))) : m Unit :=
  match ctorss.findSome? (·.find? (!nestUniformOk ctx ·.1)) with
  | some c => throw (.invalid msg!"invalid occurrence of a datatype being declared in the \
      type of {c.1.name}: it must be applied to the parameters and universe levels of the \
      mutual declaration")
  | none => pure ()

/-! ## The positivity walk (`nestPos`, `nestCont`, `nestFrame`, `nestRoot`, `nestSeeds`) -/

section Walk

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- Check container instantiation former: level arity, syntactic params, N2 hole-free
index telescope, N3 sort equivalent to block sort. -/
def nestInstType (ctx : NestCtx md) (hi : Nat) (key : NestKey md) : m (Nat × Expr md) := do
  let cvC ← unwrapOr (match ctx.find? key.cname with
      | some (.indInfo cv _) => some cv
      | _ => none)
    (.internal "nested positivity: container vanished")
  unless key.lvls.length = cvC.levelParams.length do
    throw (.invalid "nested positivity: incorrect number of universe levels for a nested \
      inductive datatype (official: incorrect number of universe levels)")
  unless (cvC.type.stripPis key.ds.length).isSome do
    throw (.invalid "nested positivity: invalid nested inductive datatype, its type does \
      not bind its parameters (official: ill-formed inductive type)")
  let ty ← unwrapOr (instPisWith key.ds
      (cvC.type.instantiateLevelParams cvC.levelParams key.lvls))
    (.invalid "nested positivity: invalid nested inductive datatype, its type does not bind \
      its parameters (official: ill-formed inductive type)")
  let s ← unwrapOr (match ty.piBinders.2 with
      | .sort s => some s
      | _ => none)
    (.invalid "nested positivity: invalid nested inductive datatype, its type is not a \
      telescope ending in a sort (official: type expected)")
  if ty.piBinders.1.any (fun b => b.1.nestOccMemo ctx.names ctx.nP hi) then
    throw (.invalid "nested positivity: a container's index telescope mentions the block \
      (official: unknown constant)")
  unless ← liftFueled "level comparison" (Level.isEquiv s ctx.sort) do
    throw (.invalid "nested positivity: mutually inductive types must live in the \
      same universe")
  pure (ty.piBinders.1.length, ty)

def nestResHead (e : Expr md) : Bool :=
  match e.getAppFn with
  | .fvar .. => true
  | _ => false

/-- Walk a constructor's `nF` field domains through `rec`. -/
def nestFields
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (base : Nat) (err : CheckError md) :
    Nat → Nat → Expr md → NestState md →
      m (List NestFieldKind × List (Expr md × BinderMeta) × Expr md × NestState md)
  | 0, _, cur, st => pure ([], [], cur, st)
  | nF + 1, j, cur, st =>
    match cur with
    | .forallE a b bm => do
      let (k, nd, st) ← rec prog (base + j) 0 a st
      let (ks, nds, res, st) ← nestFields rec prog base err nF (j + 1)
        (b.instantiate1 (.fvar (base + j) a)) st
      pure (k :: ks, (nd, bm) :: nds, res, st)
    | _ => throw err

/-- Record a constructor's walked normal form, read back via `nestHoleImg`. -/
def nestCtorNf (ctx : NestCtx md) (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md) (nds : List (Expr md × BinderMeta))
    (cur : Expr md) : NestCtorNf md :=
  ⟨cv.name, us, ds.map (·.replaceFVarsMemo (nestHoleImg ctx prog)),
    (closeTelescope nds hi cur).replaceFVarsMemo (nestHoleImg ctx prog)⟩

/-- Walk all constructors of one frame (root or container frame), checking typing,
positivity, U4, result indices, and D13 §1.3 executed `memberFree` scans. -/
def nestCtors (ctx : NestCtx md) (ops : (CheckerOps md) m) (env : Env md)
    (rec : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    List (ConstantVal md × Nat) → NestState md →
      m (List (List NestFieldKind × Expr md) × NestState md)
  | [], st => pure ([], st)
  | (cv, nF) :: cs, st => do
    let crest ← unwrapOr
      (nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us))
      (.invalid "nested positivity: invalid nested inductive datatype, its constructor type \
        does not bind the parameters (official: ill-formed constructor)")
    let ty ← ops.inferType env hi crest
    let _ ← ops.ensureSort env hi ty
    let (ks, nds, cur, st) ← nestFields (rec crest) prog hi
      (.invalid "nested positivity: invalid nested inductive datatype, its constructor type \
        does not bind its fields (official: ill-formed constructor)") nF 0 crest st
    if (List.range nF).any (fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLater (closeTelescope nds hi cur) 0 i) then
      throw (.invalid "nested positivity: non valid occurrence of the datatypes being \
        declared (a later field or the result depends on a recursive or nested field)")
    unless nestResHead cur && cur.getAppArgs.all
        (fun x => !x.nestOccMemo ctx.names ctx.nP hi) do
      throw (.invalid "nested positivity: invalid return type — a constructor's result \
        index mentions the block")
    -- D13 §1.3 executed syntactic member-freeness scan on carried normal forms
    unless nds.all (fun b => b.1.memberFree ctx.names) &&
        cur.getAppArgs.all (fun x => x.memberFree ctx.names) do
      throw (.invalid "nested positivity: carried normal form mentions block member")
    let st := { st with ctorNfs := st.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) }
    let (os, st) ← nestCtors ctx ops env rec prog hi us ds names holes cs st
    pure ((ks, closeTelescope nds hi cur) :: os, st)

def nestGroupCtors (ctx : NestCtx md) (nPc : Nat) :
    List (Key md) → m (List (ConstantVal md × Nat))
  | [] => pure []
  | c :: cs => do
    let q ← unwrapOr (nestContainer ctx c) nestNonValid
    let (nPc', ctors) := q
    unless nPc' == nPc || ctors.isEmpty do
      throw (.invalid "nested positivity: number of parameters mismatch in inductive \
        datatype declaration (a container's group)")
    let rest ← nestGroupCtors ctx nPc cs
    pure (ctors ++ rest)

def nestBlockOf (ctx : NestCtx md) (C : Key md) : List (Key md) :=
  match ctx.find? C with
  | some (.indInfo _ caps) => caps.all
  | _ => []

def nestFrameMates (ctx : NestCtx md) (C : Key md) : List (Key md) :=
  (nestBlockOf ctx C).eraseDups.filter (· != C)

def nestArity (ctx : NestCtx md) (C : Key md) : Nat :=
  match ctx.find? C with
  | some (.indInfo cv _) => cv.type.piBinders.1.length
  | _ => 0

def nestGrowGroup (ctx : NestCtx md) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    List (Key md) → List (Key md × Expr md) → m (List (Key md × Expr md))
  | [], grp => pure grp
  | c :: cs, grp => do
    let (_, cty) ← nestInstType ctx hi ⟨c, us, ds⟩
    nestGrowGroup ctx hi us ds cs (grp ++ [(c, cty)])

def nestAcceptGroup (us : List Level) (ds : List (Expr md)) :
    List (Key md × Expr md) → Array (NestKey md) → Array (NestKey md)
  | [], keys => keys
  | (c, _) :: rest, keys =>
    nestAcceptGroup us ds rest
      (if keys.contains ⟨c, us, ds⟩ then keys else keys.push ⟨c, us, ds⟩)

def nestFrame (ctx : NestCtx md) (ops : (CheckerOps md) m) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List (Key md × Expr md)) (st : NestState md) : m (NestState md) := do
  let _ ← ops.inferType env hi (Expr.mkAppN (.const (grp.headD default).1 us) ds)
  let prog' := (grp.mapIdx fun _ (c, _) =>
    ({ key := ⟨c, us, ds⟩, base := hi } : NestHole md)).reverse ++ prog
  let ctors ← nestGroupCtors ctx nPc (grp.map (·.1))
  let (_, st) ← nestCtors ctx ops env (fun _ => rec) prog' (hi + grp.length) us ds (grp.map (·.1))
    (grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty) ctors st
  pure st

def nestWalkStack (ctx : NestCtx md) (prog : List (NestHole md)) (ds : List (Expr md)) :
    List (NestHole md) :=
  if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) then [] else prog

def nestContNew (ctx : NestCtx md) (ops : (CheckerOps md) m) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) : m (NestFieldKind × NestState md) := do
  let wp := nestWalkStack ctx prog ds
  let grp ← nestGrowGroup ctx (ctx.hiAt wp.length) us ds (nestFrameMates ctx n) [(n, cty)]
  let act := st.active
  let st := { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md)) ++ act }
  let st ← nestFrame ctx ops env rec wp (ctx.hiAt wp.length) us ds nPc grp st
  return (.nested (kb != 0),
    { st with active := act,
              keys := if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) then
                nestAcceptGroup us ds grp st.keys else st.keys })

def nestContKey (ctx : NestCtx md) (ops : (CheckerOps md) m) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) : m (NestFieldKind × NestState md) :=
  if st.active.contains ⟨n, us, ds⟩ then
    throw (.invalid "nested positivity: non valid occurrence of the datatypes being \
      declared (an instantiation in progress, reached through reduction)")
  else if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) && st.keys.contains ⟨n, us, ds⟩ then
    pure (.nested (kb != 0), st)
  else nestContNew ctx ops env rec prog kb n us ds nPc cty st

def nestCont (ctx : NestCtx md) (ops : (CheckerOps md) m) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (args : List (Expr md))
    (st : NestState md) : m (NestFieldKind × NestState md) := do
  let q ← unwrapOr (nestContainer ctx n) nestNonValid
  if args.length < q.1 ||
      !(args.drop q.1).all (fun x => !x.nestOccMemo ctx.names ctx.nP (ctx.hiAt prog.length)) then
    throw nestNonValid
  if n == quotName then throw nestNonValid
  unless (args.take q.1).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt prog.length) do
    throw (.invalid "nested positivity: nested inductive datatypes parameters \
      cannot contain local variables")
  let ni ← nestInstType ctx (ctx.hiAt prog.length) ⟨n, us, args.take q.1⟩
  unless args.length == q.1 + ni.1 do
    throw (.invalid "nested positivity: type expected (a container instance that is not \
      fully applied)")
  nestContKey ctx ops env rec prog kb n us (args.take q.1) q.1 ni.2 st

/-- The unified positivity check (const / pi / holeApp / contApp). -/
def nestPos (ops : (CheckerOps md) m) (env : Env md) (ctx : NestCtx md) :
    Nat → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      m (NestFieldKind × Expr md × NestState md)
  | 0, _, _, _, _, _ => throw (.notImplemented "nested positivity: fuel")
  | fuel + 1, prog, dep, kb, e, st => do
    let hi := ctx.hiAt prog.length
    let w ← ops.whnf env dep e
    if !w.nestOccMemo ctx.names ctx.nP hi then
      return (.ordinary, (if e.nestOccMemo ctx.names ctx.nP hi then w else e), st)
    match w with
    | .forallE a b bm =>
      if a.nestOccMemo ctx.names ctx.nP hi then
        throw (.invalid "nested positivity: non positive occurrence of the datatypes \
          being declared")
      let (k, nb, st) ←
        nestPos ops env ctx fuel prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) st
      pure (k, .forallE a (nb.abstract1 dep) bm, st)
    | _ =>
      let args := w.getAppArgs
      match w.getAppFn with
      | .fvar i _ =>
        match nestHoleAt ctx prog i with
        | some h =>
          if args.all (fun x => !x.nestOccMemo ctx.names ctx.nP hi) &&
              args.length + h.key.ds.length == nestArity ctx h.key.cname then
            return (if i < ctx.hiAt 0 then
                (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
              else .inProgress, w, st)
          else throw nestNonValid
        | none => throw nestNonValid
      | .const n us =>
        if ctx.names.contains n then throw nestNonValid
        let (k, st) ← nestCont ctx ops env (nestPos ops env ctx fuel) prog kb n us args st
        pure (k, w, st)
      | _ => throw nestNonValid

/-- Member holes `fvar (nP + m)` typed by their instantiated formers. -/
def nestHoles (ctx : NestCtx md) : Option (List (Expr md)) :=
  (List.range ctx.names.length).mapM fun mm =>
    match ctx.find? (ctx.names.getD mm default) with
    | some (.indInfo cv _) => (instPisWith ctx.params cv.type).map (.fvar (ctx.nP + mm) ·)
    | _ => none

/-- Walk the root frame (all members' constructors). -/
def nestRoot (ops : (CheckerOps md) m) (env : Env md) (ctx : NestCtx md) (holes : List (Expr md)) :
    List (List (ConstantVal md × Nat)) → NestState md →
      m (List (List (List NestFieldKind × Expr md)) × NestState md)
  | [], st => pure ([], st)
  | cs :: css, st => do
    let (o, st) ← nestCtors ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) []
      (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st
    let (os, st) ← nestRoot ops env ctx holes css st
    pure (o :: os, st)

/-- Convert an outside class `(I, us, ds, nPc)` into a root positivity seed. -/
def nestSeedOf (ctx : NestCtx md) (holes : List (Expr md)) (I : Key md) (us : List Level)
    (ds : List (Expr md)) (nPc : Nat) : NestKey md × Nat :=
  (⟨I, us, ds.map fun x =>
      (x.replaceAppsMemo (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).replaceFVarsMemo
        (nestKeyMap ctx.params holes)⟩,
    nPc)

/-- Walk outside class seeds from the empty frame stack. -/
def nestSeeds (ops : (CheckerOps md) m) (env : Env md) (ctx : NestCtx md) :
    List (NestKey md × Nat) → NestState md → m (NestState md)
  | [], st => pure st
  | (key, nPc) :: ks, st => do
    unless key.ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) &&
        key.ds.all (fun x => x.memberFree ctx.names) do
      throw nestNonValid
    let F := key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack
    let (_, cty) ← nestInstType ctx (ctx.hiAt 0) key
    let (_, st) ← nestContKey ctx ops env (nestPos ops env ctx F) [] 0 key.cname key.lvls
      key.ds nPc cty st
    nestSeeds ops env ctx ks st

/-- Standalone entry for block positivity (for unit tests). -/
def nestedBlockPositivity (ops : (CheckerOps md) m) (env : Env md) (ctx : NestCtx md)
    (ctorss : List (List (ConstantVal md × Nat))) : m (NestedPositivity md) := do
  let holes ← unwrapOr (nestHoles ctx)
    (.internal "nested positivity: a member is not a stored former")
  nestUniform ctx ctorss
  let (outs, st) ← nestRoot ops env ctx holes ctorss {}
  pure ⟨st.keys, outs.map (·.map (·.1)), outs.map (·.map (·.2)), st.ctorNfs⟩

end Walk

end Ix.Kernel
