import Ix.IxVM_A.Consistency.TableValid

/-! # Record shapes and dependency edges observed in a typing walk -/

namespace IxVM.Refinement.Typing

open IxVM.Consistency

/-- A record that declares one constant at its own address. -/
def Standalone (c : Ixon.Constant) : Prop :=
  (∃ d, c.info = .defn d) ∨ (∃ rc, c.info = .recr rc) ∨ (∃ ax, c.info = .axio ax) ∨
    ∃ q, c.info = .quot q

/-- A projection record. -/
def IsProj (c : Ixon.Constant) : Prop :=
  (∃ p, c.info = .dPrj p) ∨ (∃ p, c.info = .iPrj p) ∨ (∃ p, c.info = .cPrj p) ∨
    ∃ p, c.info = .rPrj p

/-- A block record. -/
def IsBlock (c : Ixon.Constant) : Prop := ∃ ms, c.info = .muts ms

/-- The eleven non-container anchors validated by a binding run and skipped under an assumed
role table: `Bool`, `And`, `String`, `Char`, and their bound constructors/recursors/helpers. -/
def coveredAnchors : List Ix.Kernel.Role :=
  [.bool, .boolFalse, .boolTrue, .boolRec,
   .and, .andIntro, .andRec,
   .string, .stringOfList, .char, .charOfNat]

/-- **A reference bound to a role whose record a validation walks.** A run that assumes its
table skips such a reference; a run that validates it walks the record under another role
context. Either way the valid table's environment keeps the role's constant. -/
def Covered (t : Ix.Kernel.RoleTable) (b : _root_.Address) : Prop :=
  ∃ r, t.addressOf? r = some b ∧
    (walkedRole r = true ∨ r ∈ coveredAnchors)

/-- **The record at `a` uses the reference `x`.** -/
def UsedRef (E₀ : Ixon.Env) (a x : _root_.Address) : Prop :=
  ∃ c i, recordOf E₀ a = some c ∧ i ∈ usedRefIdxs c ∧ c.refs[i]? = some x

/-- **No reference the record uses is an inert axiom's** (the `hinert` clause of
`Decl.usedRefsStored_of_clauses`). -/
def InertClause (t : Ix.Kernel.RoleTable) (c : Ixon.Constant) : Prop :=
  ∀ i ∈ usedRefIdxs c, ∀ x, c.refs.toList[i]? = some x → inertKey (keyOf t x) = false

theorem usedRef_of_idx {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    (hc : recordOf E₀ A = some c) {i : Nat} (hi : i ∈ usedRefIdxs c) {x : _root_.Address}
    (hx : c.refs.toList[i]? = some x) : UsedRef E₀ A x :=
  ⟨c, i, hc, hi, by rw [← Array.getElem?_toList]; exact hx⟩

end IxVM.Refinement.Typing
