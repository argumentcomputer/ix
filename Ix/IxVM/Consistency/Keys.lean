import Ix.IxVM.Consistency.ReaderFootprint

/-! # Role-Table Keys, Projection Addresses, and `AllBound`

Role-table keying (`keyOf`, `keyOf_cases`, `keyOf_inj`), projection constant addresses
(`memberAddr`, `ctorAddr`), and role-table completeness (`AllBound`), factored out of
`Ix.IxVM.Consistency.{StatementRel, TableValid}` so that compiled-leaf and aggregation
certification modules do not transitively import the handwritten `IxVM` circuit.
-/

namespace IxVM.Consistency

/-! ## Keys -/

/-- **The key of the constant at an address** under the role table `t`: the role `t` binds
to it, otherwise the address itself. -/
def keyOf (t : Ix.Kernel.RoleTable) (a : Address) : Ix.Kernel.Key .anon :=
  match t.bound.find? (·.2 == a) with
  | some (r, _) => .role r
  | none => .id a

/-- A key is the address key of an address no role is bound to, or the key of a role bound
to the address. -/
theorem keyOf_cases (t : Ix.Kernel.RoleTable) (a : Address) :
    (keyOf t a = .id a ∧ ∀ r, (r, a) ∉ t.bound.toList) ∨
      ∃ r, (r, a) ∈ t.bound.toList ∧ keyOf t a = .role r := by
  unfold keyOf
  cases h : t.bound.find? (·.2 == a) with
  | none =>
    refine Or.inl ⟨rfl, fun r hr => ?_⟩
    have hall := Array.find?_eq_none.mp h
    exact hall (r, a) (Array.mem_toList_iff.mp hr) (beq_self_eq_true a)
  | some p =>
    obtain ⟨r, a'⟩ := p
    have hp : ((r, a').2 == a) = true :=
      Array.find?_some (p := fun x : Ix.Kernel.Role × Address => x.2 == a) h
    have ha : a' = a := beq_iff_eq.mp hp
    subst ha
    exact Or.inr ⟨r, Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some h), rfl⟩

private theorem snd_eq_of_nodup_fst {α β : Type} {l : List (α × β)}
    (hn : (l.map (·.1)).Nodup) {x : α} {y y' : β} (h : (x, y) ∈ l) (h' : (x, y') ∈ l) :
    y = y' := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with e | h1
    · rcases List.mem_cons.mp h' with e' | h2
      · exact (Prod.mk.inj (e.trans e'.symm)).2
      · exact (hn.1 (List.mem_map.mpr ⟨(x, y'), h2, by rw [← e]⟩)).elim
    · rcases List.mem_cons.mp h' with e' | h2
      · exact (hn.1 (List.mem_map.mpr ⟨(x, y), h1, by rw [← e']⟩)).elim
      · exact ih hn.2 h1 h2

/-- **Keys identify addresses**, under a table that binds no role twice (every admitted
table: `Ix.Kernel.RoleTable.check`). -/
theorem keyOf_inj {t : Ix.Kernel.RoleTable} (hroles : (t.bound.toList.map (·.1)).Nodup)
    {a a' : Address} (h : keyOf t a = keyOf t a') : a = a' := by
  rcases keyOf_cases t a with ⟨ha, -⟩ | ⟨r, hr, ha⟩ <;>
    rcases keyOf_cases t a' with ⟨ha', -⟩ | ⟨r', hr', ha'⟩ <;> rw [ha, ha'] at h
  · exact Ix.Kernel.Key.id.inj h
  · cases h
  · cases h
  · injection h with hrr
    rw [← hrr] at hr'
    exact snd_eq_of_nodup_fst hroles hr hr'

/-! ## Constant projection addresses -/

/-- **The constant address of member `i` of the block at `B`**: the BLAKE3 address of its
projection record (`memberProjection`). -/
def memberAddr (B : Address) (i : Nat) (m : Ixon.MutConst) : Address :=
  Address.blake3Pure (Ixon.serConstant (memberProjection B i m))

/-- **The constant address of constructor `j` of inductive member `i` of the block at `B`**:
the BLAKE3 address of its projection record (`constructorProjection`). -/
def ctorAddr (B : Address) (i j : Nat) : Address :=
  Address.blake3Pure (Ixon.serConstant (constructorProjection B i j))

/-! ## Role-table completeness -/

/-- The table binds every role. -/
def AllBound (t : Ix.Kernel.RoleTable) : Prop :=
  ∀ r : Ix.Kernel.Role, (t.addressOf? r).isSome = true

end IxVM.Consistency
