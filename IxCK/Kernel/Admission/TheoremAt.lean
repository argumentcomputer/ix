import IxCK.Kernel.Denotes
import IxCK.Kernel.Rules.Annot
import IxCK.Kernel.Audit.Axioms

/-! # The meaning of a theorem lookup after decoding

The key, universe parameters, type and effective proof come from the reader.
The host retains the proof before annotation. The trie retains the annotated
proof. Both store the annotated statement at the reader's key.
-/

namespace Ix.Kernel

variable {V : Type u} [SetTheory V] {env : Env .anon} {name : Key .anon}
  {lps : List LevelParam} {statement proof : Expr .anon}

/-- The reader's statement and proof correspond to a theorem at this key.
The model exists, and the stored statement has a witness in every model. -/
def TheoremAt (V : Type u) [SetTheory V] (env : Env .anon) (name : Key .anon)
    (lps : List LevelParam) (statement proof : Expr .anon) : Prop :=
  Nonempty (Model V env) ∧
  ∃ ty checked stored,
    env.find? name = some (.thmInfo ⟨name, lps, ty⟩ stored) ∧
    Rules.Annot 0 statement ty ∧ Rules.Annot 0 proof checked ∧
    (stored = proof ∨ stored = checked) ∧
    ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
      ∃ T, Denotes M.cval env φ ρ ty T ∧ SetTheory.Mem (M.cval name φ) T

theorem theoremAt_of_lookup {ty checked stored : Expr .anon}
    (model : Model V env)
    (found : env.find? name = some (.thmInfo ⟨name, lps, ty⟩ stored))
    (hty : Rules.Annot 0 statement ty) (hproof : Rules.Annot 0 proof checked)
    (kept : stored = proof ∨ stored = checked) :
    TheoremAt V env name lps statement proof :=
  ⟨⟨model⟩, ty, checked, stored, found, hty, hproof, kept,
    fun M => M.mem _ (List.mem_of_find?_eq_some found)⟩

/-- A direct reference with its universe arguments survives annotation unchanged. -/
theorem TheoremAt.reference {k : Key .anon} {us : List Level}
    (h : TheoremAt V env name lps (.const k us) proof) :
    ∃ M : Model V env, ∀ φ ρ, ∃ T,
      Denotes M.cval env φ ρ (.const k us) T ∧ SetTheory.Mem (M.cval name φ) T := by
  obtain ⟨⟨M⟩, _, _, _, _, ann, _, _, mem⟩ := h
  cases ann
  exact ⟨M, mem M⟩

theorem TheoremAt.not_false (h : TheoremAt V env name lps (.const falseName []) proof) :
    False := by
  obtain ⟨M, refers⟩ := h.reference
  let φ : LevelParam → Nat := fun _ => 0
  let ρ : BVarIdx → V := fun _ => SetTheory.empty
  obtain ⟨T, den, mem⟩ := refers φ ρ
  rw [M.false_empty φ ρ T den] at mem
  exact SetTheory.not_mem_empty _ mem

end Ix.Kernel

#guard_kernel_axioms Ix.Kernel.theoremAt_of_lookup [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.TheoremAt.reference [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Kernel.TheoremAt.not_false [propext, Classical.choice, Quot.sound]
