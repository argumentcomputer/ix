import Aiur.Mutable.AST

/-! # Mutable Aiur Memory Model (`Aiur.Mutable.Memory`)

Defines the two disjoint memory spaces of Mutable Aiur:
- `MutHeap F`: append-only immutable heap (for `store` / `load` / `ptr`).
- `MutRam F`: mutable RAM (for `alloc` / `read` / `write` / `mutPtr`), where
  `alloc` appends a fresh cell and `write` overwrites an existing cell while
  preserving its `MutTy`.
- `MutStore F := MutHeap F × MutRam F`: combined runtime store.
-/

namespace Aiur.Mutable

/-- Append-only immutable heap; addresses are indices into the list. -/
abbrev MutHeap (F : Type) := List (MutSourceValue F)

/-- Mutable RAM; `alloc` appends at `ram.length`, `read` inspects `ram[addr]?`,
and `write` replaces via `ram.set addr val` preserving cell types. -/
abbrev MutRam (F : Type) := List (MutSourceValue F)

/-- Combined runtime memory state: immutable heap paired with mutable RAM. -/
abbrev MutStore (F : Type) := MutHeap F × MutRam F

/-- Circuit-level immutable ROM table for Mutable Aiur values. -/
structure MutROM (F : Type) where
  entries : List (F × MutValue F) := []
  deriving Repr, BEq

def MutROM.lookup [DecidableEq F] (rom : MutROM F) (type : MutTy) (address : F) :
    Option (MutValue F) :=
  (rom.entries.find? (fun entry => decide (entry.1 = address ∧ entry.2.type = type))).map Prod.snd

def MutROM.Valid (rom : MutROM F) : Prop :=
  ∀ a ∈ rom.entries, ∀ b ∈ rom.entries,
    a.1 = b.1 → a.2.type = b.2.type → a.2 = b.2

instance [DecidableEq F] (rom : MutROM F) : Decidable rom.Valid :=
  inferInstanceAs (Decidable (∀ a ∈ rom.entries, ∀ b ∈ rom.entries,
    a.1 = b.1 → a.2.type = b.2.type → a.2 = b.2))

/-- Every cell in the immutable heap is well-formed (and therefore well-typed at its own `MutTy`). -/
def MutHeap.WellFormed (decls : MutDeclarations) (heap : MutHeap F) : Prop :=
  ∀ value ∈ heap, value.wellFormed decls = true

/-- Every cell in mutable RAM is well-formed (and therefore well-typed at its own `MutTy`). -/
def MutRam.WellFormed (decls : MutDeclarations) (ram : MutRam F) : Prop :=
  ∀ value ∈ ram, value.wellFormed decls = true

/-- RAM type-preservation relation: RAM length grows monotonically and every previously
allocated cell retains its exact `MutTy`. -/
def MutRam.TypePreserving (ram ram' : MutRam F) : Prop :=
  ram.length ≤ ram'.length ∧
    ∀ i < ram.length, (ram'[i]?).map MutValue.type = (ram[i]?).map MutValue.type

namespace MutHeap

theorem wellFormed_nil (decls : MutDeclarations) :
    MutHeap.WellFormed decls ([] : MutHeap F) := by
  intro _ h; cases h

theorem wellFormed_append_singleton {decls : MutDeclarations} {heap : MutHeap F}
    {value : MutSourceValue F}
    (hheap : heap.WellFormed decls) (hval : value.wellFormed decls = true) :
    MutHeap.WellFormed decls (heap ++ [value]) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hheap v hv
  · simp only [List.mem_singleton] at hv; subst hv; exact hval

end MutHeap

namespace MutRam

theorem wellFormed_nil (decls : MutDeclarations) :
    MutRam.WellFormed decls ([] : MutRam F) := by
  intro _ h; cases h

theorem wellFormed_append_singleton {decls : MutDeclarations} {ram : MutRam F}
    {value : MutSourceValue F}
    (hram : ram.WellFormed decls) (hval : value.wellFormed decls = true) :
    MutRam.WellFormed decls (ram ++ [value]) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hram v hv
  · simp only [List.mem_singleton] at hv; subst hv; exact hval

theorem wellFormed_append_replicate {decls : MutDeclarations} {ram : MutRam F}
    {len : Nat} {value : MutSourceValue F}
    (hram : ram.WellFormed decls) (hval : value.wellFormed decls = true) :
    MutRam.WellFormed decls (ram ++ List.replicate len value) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hram v hv
  · rw [List.mem_replicate] at hv
    exact hv.2 ▸ hval

theorem wellFormed_set {decls : MutDeclarations} {ram : MutRam F}
    {addr : Nat} {value : MutSourceValue F}
    (hram : ram.WellFormed decls) (hval : value.wellFormed decls = true) :
    MutRam.WellFormed decls (ram.set addr value) := by
  intro v hv
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact hram v hv
  · exact hval

theorem TypePreserving.refl (ram : MutRam F) : MutRam.TypePreserving ram ram :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem TypePreserving.trans {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : MutRam.TypePreserving r₁ r₂) (h₂₃ : MutRam.TypePreserving r₂ r₃) :
    MutRam.TypePreserving r₁ r₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun i hi => (h₂₃.2 i (Nat.lt_of_lt_of_le hi h₁₂.1)).trans (h₁₂.2 i hi)⟩

theorem TypePreserving.append (ram ext : MutRam F) :
    MutRam.TypePreserving ram (ram ++ ext) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getElem?_append_left hi]

theorem TypePreserving.append_singleton (ram : MutRam F) (value : MutSourceValue F) :
    MutRam.TypePreserving ram (ram ++ [value]) :=
  TypePreserving.append ram [value]

theorem TypePreserving.append_replicate (ram : MutRam F) (len : Nat) (value : MutSourceValue F) :
    MutRam.TypePreserving ram (ram ++ List.replicate len value) :=
  TypePreserving.append ram (List.replicate len value)

theorem TypePreserving.set_same_type {ram : MutRam F} {addr : Nat}
    {existing value : MutSourceValue F}
    (hget : ram[addr]? = some existing) (htype : value.type = existing.type) :
    MutRam.TypePreserving ram (ram.set addr value) := by
  have hlt : addr < ram.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases heq : i = addr
  · subst heq
    rw [List.getElem?_set_self hlt, hget]
    simp [htype]
  · rw [List.getElem?_set_ne (Ne.symm heq)]

end MutRam

end Aiur.Mutable
