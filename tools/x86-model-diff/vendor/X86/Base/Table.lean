-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Prelude
public import X86.Base.Trie

@[expose] public section
namespace X86

/-- A total map: register files, memory, per-processor state. -/
structure Table (κ α : Type) where
  lookup : κ → α
  /-- The same map in a form that compiled code updates quickly. -/
  stored : Squash { p : Patched κ α // p.get = lookup } := .mk ⟨.plain (.fn lookup), rfl⟩

namespace Table
variable {κ α : Type}

def ofFn (f : κ → α) : Table κ α := { lookup := f }

def const (a : α) : Table κ α := { lookup := fun _ => a }

@[noinline] def get (t : Table κ α) (k : κ) : α := t.lookup k

def set [DecidableEq κ] [Hashable κ] (t : Table κ α) (k : κ) (a : α) : Table κ α :=
  { lookup := fun j => if j == k then a else get t j }

def map {β : Type} (t : Table κ α) (f : α → β) : Table κ β := { lookup := fun k => f (get t k) }

/-- New values for `count` keys from `first` on. -/
def cover (t : Table Nat α) (first count : Nat) (f : Nat → α) : Table Nat α :=
  { lookup := fun k => if first ≤ᵇ k && k <ᵇ first + count then f k else get t k }

@[simp] theorem get_ofFn (f : κ → α) (k : κ) : get (ofFn f) k = f k := rfl

@[simp] theorem get_const (a : α) (k : κ) : get (const a) k = a := rfl

theorem get_set [DecidableEq κ] [Hashable κ] (t : Table κ α) (k j : κ) (a : α) :
    get (set t k a) j = if j == k then a else get t j := rfl

@[simp] theorem get_map {β : Type} (t : Table κ α) (f : α → β) (k : κ) :
    get (map t f) k = f (get t k) := rfl

@[ext] theorem ext (t u : Table κ α) (h : ∀ k, get t k = get u k) : t = u := by
  obtain ⟨⟨f, x⟩, ⟨g, y⟩⟩ := t, u
  obtain rfl : f = g := funext h
  exact congrArg _ (Subsingleton.elim x y)

/-! Compiled code runs the definitions below in place of `const`, `set`, `map` and `cover`. -/

def ofPatched (p : Patched κ α) : Table κ α := ⟨p.get, .mk ⟨p, rfl⟩⟩

def fastConst (a : α) : Table κ α := ⟨fun _ => a, .mk ⟨.plain (.const a), rfl⟩⟩

@[csimp] theorem const_eq_fastConst : @const = @fastConst := by
  funext κ α a
  exact ext _ _ fun _ => rfl

def fastSet [DecidableEq κ] [Hashable κ] (t : Table κ α) (k : κ) (a : α) : Table κ α :=
  Quot.liftOn t.stored (fun p => ofPatched (p.1.set k a)) fun p q _ => ext _ _ fun j =>
    (p.1.get_set k j a).trans (p.2.trans q.2.symm ▸ (q.1.get_set k j a).symm)

@[csimp] theorem set_eq_fastSet : @set = @fastSet := by
  funext κ α _ _ ⟨_, x⟩ k a
  obtain ⟨p, rfl⟩ := x
  exact ext _ _ fun j => (p.get_set k j a).symm

def fastMap {β : Type} (t : Table κ α) (f : α → β) : Table κ β :=
  Quot.liftOn t.stored (fun p => ofPatched (p.1.map f)) fun p q _ => ext _ _ fun j =>
    (p.1.get_map f j).trans (p.2.trans q.2.symm ▸ (q.1.get_map f j).symm)

@[csimp] theorem map_eq_fastMap : @map = @fastMap := by
  funext κ α β ⟨_, x⟩ f
  obtain ⟨p, rfl⟩ := x
  exact ext _ _ fun j => (p.get_map f j).symm

/-- The bound affects only speed. The first key is stored, as the next range may be made from it. -/
def fastCover (t : Table Nat α) (first count : Nat) (f : Nat → α) : Table Nat α :=
  if count ≤ 512 then (List.range' first count).foldl (fun u k => u.set k (f k)) t
  else (t.cover first count f).set first (f first)

@[csimp] theorem cover_eq_fastCover : @cover = @fastCover := by
  funext α t first count f
  have get_cover (t : Table Nat α) first count k : get (t.cover first count f) k =
      if first ≤ k ∧ k < first + count then f k else get t k := by simp [cover, get]
  refine ext _ _ fun k => ?_
  rw [fastCover]
  split
  next short =>
    clear short
    induction count generalizing first t with
    | zero => grind
    | succ count ih => exact .trans (by grind [get_set]) (ih (t.set first (f first)) (first + 1))
  next => grind [get_set]

end Table
end X86
