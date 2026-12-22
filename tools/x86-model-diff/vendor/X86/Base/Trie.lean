-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! How compiled code stores a `Table`. Lean only; it has no effect on what a table holds. -/

@[expose] public section
namespace X86

/-- A search tree that branches on the bits of a path, lowest first. -/
inductive Trie (κ α : Type)
  | leaf
  | node (k : κ) (a : α) (even odd : Trie κ α)

variable {κ α β : Type}

def Trie.map (f : α → β) : Trie κ α → Trie κ β
  | .leaf => .leaf
  | .node k a even odd => .node k (f a) (map f even) (map f odd)

def Trie.redo (g : κ → α) : Trie κ α → Trie κ α
  | .leaf => .leaf
  | .node k _ even odd => .node k (g k) (redo g even) (redo g odd)

/-- A function, or the value of a constant one. -/
inductive Patched.Base (κ α : Type)
  | fn (f : κ → α)
  | const (a : α)

def Patched.Base.get : Base κ α → κ → α
  | .fn f => f
  | .const a => fun _ => a

def Patched.Base.map (g : α → β) : Base κ α → Base κ β
  | .fn f => .fn fun k => g (f k)
  | .const a => .const (g a)

variable [DecidableEq κ]

def Trie.get (other : Patched.Base κ α) (j : κ) : Trie κ α → (path : Nat) → α
  | .leaf, _ => other.get j
  | .node k a even odd, path =>
    if j == k then a
    else if path % 2 == 0 then get other j even (path / 2) else get other j odd (path / 2)

def Trie.set (j : κ) (b : α) : Trie κ α → (path : Nat) → Trie κ α
  | .leaf, _ => .node j b .leaf .leaf
  | .node k a even odd, path =>
    if j == k then .node k b even odd
    else if path % 2 == 0 then .node k a (set j b even (path / 2)) odd
    else .node k a even (set j b odd (path / 2))

theorem Trie.get_set (other : Patched.Base κ α) (t : Trie κ α) (k j : κ) (a : α) (p q : Nat)
    (same : j = k → q = p) :
    get other j (set k a t p) q = if j == k then a else get other j t q := by
  fun_induction set k a t p generalizing q <;> rcases Decidable.em (j = k) with rfl | h <;>
    simp_all only [get, beq_iff_eq, ite_true, ite_false, ite_self, false_implies, true_implies]

theorem Trie.get_map (other : Patched.Base κ α) (f : α → β) (t : Trie κ α) (j : κ) (p : Nat) :
    get (other.map f) j (map f t) p = f (get other j t p) := by
  induction t generalizing p with
  | leaf => cases other <;> rfl
  | node => simp only [get, map, apply_ite f, *]

theorem Trie.get_redo (a : α) (g : κ → α) (t : Trie κ α) (j : κ) (p : Nat)
    (keeps : get (.const a) j t p = a → g j = a) : get (.const a) j (redo g t) p = g j := by
  fun_induction get (.const a) j t p
  · exact (keeps rfl).symm
  all_goals simp_all only [get, redo, beq_iff_eq, ite_true, ite_false, implies_true]

/-- A function with a tree of changes to it. `path` only spreads keys over the tree. -/
inductive Patched (κ α : Type)
  | plain (f : Patched.Base κ α)
  | patched (f : Patched.Base κ α) (eq : DecidableEq κ) (path : κ → Nat) (changes : Trie κ α)

def Patched.get {κ α : Type} : Patched κ α → κ → α
  | .plain f => f.get
  | .patched f _ path changes => fun k => changes.get f k (path k)

/-- Paths keep 62 bits of the hash, so they stay machine words. -/
def Patched.set [Hashable κ] : Patched κ α → κ → α → Patched κ α
  | .plain f, k, a =>
    .patched f inferInstance (fun j => (hash j % 0x4000000000000000).toNat)
      (.node k a .leaf .leaf)
  | .patched f eq path changes, k, a => .patched f eq path (changes.set k a (path k))

theorem Patched.get_set [Hashable κ] (t : Patched κ α) (k j : κ) (a : α) :
    (t.set k a).get j = if j == k then a else t.get j := by
  cases t with
  | plain f => simp only [get, set, Trie.get, ite_self]
  | patched f eq path changes =>
    refine (@Trie.get_set _ _ eq f changes k j a _ _ (congrArg path)).trans ?_
    simp only [get, beq_iff_eq]

def Patched.map {κ α β : Type} (g : α → β) : Patched κ α → Patched κ β
  | .plain f => .plain (f.map g)
  | .patched f eq path changes => .patched (f.map g) eq path (changes.map g)

theorem Patched.get_map {κ α β : Type} (g : α → β) (t : Patched κ α) (j : κ) :
    (t.map g).get j = g (t.get j) := by
  cases t with
  | plain f => cases f <;> rfl
  | patched f eq path changes => exact @Trie.get_map _ _ _ eq f g changes j _

/-- The function `g`, if it is empty wherever the old one is. -/
def Patched.refill {κ α : Type} (g : κ → List α) : Patched κ (List α) → Patched κ (List α)
  | .plain (.const []) => .plain (.const [])
  | .patched (.const []) eq path changes => .patched (.const []) eq path (changes.redo g)
  | _ => .plain (.fn g)

theorem Patched.get_refill {κ α : Type} (g : κ → List α) (t : Patched κ (List α)) (j : κ)
    (keeps : t.get j = [] → g j = []) : (t.refill g).get j = g j := by
  fun_cases refill g t
  · exact (keeps rfl).symm
  next eq path changes => exact @Trie.get_redo _ _ eq [] g changes j _ keeps
  · rfl

end X86
