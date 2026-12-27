import IxCC.X86.State

/-!
# Zero-TCB Separation Logic Over `IxCC.X86.Memory` (`IxCC.X86.Proof.Sep`)

Provides a purely proof-only separation algebra (`MemFrag`, `SepPred`, `⋆`, `emp`)
directly over `IxCC.X86.Memory` (`bytes`, `readable`, `writable`) without modifying
`X86.Memory` or any TCB definition.

Designs and AC algebra laws adapted from Kraken's `Kraken/Separation.lean` (MIT,
Copyright (c) 2026 AeneasVerif) and Doppio's `X86WP/Core.lean` (Apache-2.0);
see `IxCC/IxCC/X86/Proof/NOTICE`.
-/

set_option autoImplicit false

namespace IxCC.X86.Proof

open IxCC.X86

/-! ## 1. Partial Byte-Permission Fragments (`MemFrag`) -/

/-- A single byte's architectural state and R/W permissions inside a memory fragment. -/
structure BytePerm where
  val : UInt8
  readable : Bool
  writable : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A partial view of `IxCC.X86.Memory`: maps owned 64-bit addresses to their byte value
and per-byte read/write permission bits. -/
abbrev MemFrag := Word → Option BytePerm

namespace MemFrag

/-- Empty memory fragment (owns zero addresses). -/
def empty : MemFrag := fun _ => none

/-- Singleton fragment owning a single address `addr`. -/
def singleton (addr : Word) (bp : BytePerm) : MemFrag :=
  fun a => if a == addr then some bp else none

/-- Two memory fragments are disjoint iff no address is owned by both. -/
def disjoint (f₁ f₂ : MemFrag) : Prop :=
  ∀ a : Word, f₁ a = none ∨ f₂ a = none

/-- Left-biased disjoint union of memory fragments. -/
def union (f₁ f₂ : MemFrag) : MemFrag :=
  fun a => (f₁ a).or (f₂ a)

/-- Total fragment view of an `IxCC.X86.Memory` (every address maps to its exact
byte value and R/W permission bits). Zero modification to `X86.Memory`. -/
def ofMemory (m : Memory) : MemFrag :=
  fun a => some ⟨m.bytes a, m.readable a, m.writable a⟩

/-- Complement of `part`'s domain inside `full`. -/
def diff (full part : MemFrag) : MemFrag :=
  fun a => match part a with
    | some _ => none
    | none => full a

/-- Update the byte value at `addr` inside a fragment, preserving its domain and R/W bits. -/
def updateByte (f : MemFrag) (addr : Word) (v : UInt8) : MemFrag :=
  fun a => if a == addr then (f a).map (fun bp => { bp with val := v }) else f a

/-- Sub-fragment relation: every address owned by `part` agrees with `full`. -/
def sub (part full : MemFrag) : Prop :=
  ∀ a bp, part a = some bp → full a = some bp

theorem disjoint_symm {f₁ f₂ : MemFrag} (h : f₁.disjoint f₂) : f₂.disjoint f₁ :=
  fun a => (h a).symm

theorem disjoint_symm_iff (f₁ f₂ : MemFrag) : f₁.disjoint f₂ ↔ f₂.disjoint f₁ :=
  ⟨disjoint_symm, disjoint_symm⟩

theorem disjoint_empty_l (f : MemFrag) : empty.disjoint f :=
  fun _ => Or.inl rfl

theorem disjoint_empty_r (f : MemFrag) : f.disjoint empty :=
  fun _ => Or.inr rfl

theorem empty_union (f : MemFrag) : empty.union f = f := by
  funext a; rfl

theorem union_empty (f : MemFrag) : f.union empty = f := by
  funext a; unfold union empty; cases f a <;> rfl

theorem union_comm_of_disjoint {f₁ f₂ : MemFrag} (h : f₁.disjoint f₂) :
    f₁.union f₂ = f₂.union f₁ := by
  funext a
  unfold union
  rcases h a with h1 | h2
  · rw [h1]; cases f₂ a <;> rfl
  · rw [h2]; cases f₁ a <;> rfl

theorem union_assoc (f₁ f₂ f₃ : MemFrag) :
    (f₁.union f₂).union f₃ = f₁.union (f₂.union f₃) := by
  funext a
  unfold union
  cases f₁ a <;> rfl

theorem disjoint_union_l (f₁ f₂ f₃ : MemFrag) :
    (f₁.union f₂).disjoint f₃ ↔ f₁.disjoint f₃ ∧ f₂.disjoint f₃ := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rcases h a with h12 | h3
      · unfold union at h12
        cases h1 : f₁ a with
        | none => exact Or.inl rfl
        | some v => rw [h1] at h12; cases h12
      · exact Or.inr h3
    · rcases h a with h12 | h3
      · unfold union at h12
        cases h1 : f₁ a with
        | none => rw [h1] at h12; exact Or.inl h12
        | some v => rw [h1] at h12; cases h12
      · exact Or.inr h3
  · rintro ⟨h1, h2⟩ a
    unfold union
    rcases h1 a with h1a | h3a
    · rw [h1a]; exact h2 a
    · exact Or.inr h3a

theorem disjoint_union_r (f₁ f₂ f₃ : MemFrag) :
    f₁.disjoint (f₂.union f₃) ↔ f₁.disjoint f₂ ∧ f₁.disjoint f₃ := by
  rw [disjoint_symm_iff, disjoint_union_l, disjoint_symm_iff f₂ f₁, disjoint_symm_iff f₃ f₁]

theorem sub_decompose {part full : MemFrag} (hsub : part.sub full) :
    part.disjoint (diff full part) ∧ part.union (diff full part) = full := by
  constructor
  · intro a
    unfold diff
    cases hp : part a with
    | none => exact Or.inl rfl
    | some bp => exact Or.inr rfl
  · funext a
    unfold union diff
    cases hp : part a with
    | none => rfl
    | some bp => exact (hsub a bp hp).symm

theorem union_left_lookup {f₁ f₂ : MemFrag} {a : Word} {bp : BytePerm}
    (h : f₁ a = some bp) : (f₁.union f₂) a = some bp := by
  unfold union; rw [h]; rfl

theorem ofMemory_writeByte (m : Memory) (addr : Word) (v : UInt8) :
    ofMemory (m.writeByte addr v) = (ofMemory m).updateByte addr v := by
  funext a
  unfold ofMemory updateByte Memory.writeByte
  by_cases h : a == addr <;> simp [h]

theorem updateByte_union_l {f₁ f₂ : MemFrag} {addr : Word} (v : UInt8)
    (hdisj : f₁.disjoint f₂) (hown : (f₁ addr).isSome = true) :
    (f₁.union f₂).updateByte addr v = (f₁.updateByte addr v).union f₂ := by
  funext a
  unfold union updateByte
  by_cases h : a == addr
  · have ha : a = addr := beq_iff_eq.mp h
    subst ha
    cases h1 : f₁ a with
    | none => rw [h1] at hown; cases hown
    | some bp =>
        have h2 : f₂ a = none := by
          rcases hdisj a with h1' | h2'
          · rw [h1] at h1'; cases h1'
          · exact h2'
        simp [h1, h2]
  · simp [h]

theorem updateByte_disjoint_l {f₁ f₂ : MemFrag} {addr : Word} (v : UInt8)
    (hdisj : f₁.disjoint f₂) : (f₁.updateByte addr v).disjoint f₂ := by
  intro a
  rcases hdisj a with h1 | h2
  · left
    unfold updateByte
    by_cases h : a == addr <;> simp [h, h1]
  · exact Or.inr h2

end MemFrag

/-! ## 2. Separation Predicates (`SepPred`) and AC Monoid Laws -/

/-- A separation-logic predicate over `MemFrag`. -/
abbrev SepPred := MemFrag → Prop

namespace SepPred

/-- Separating conjunction `P ⋆ Q`. -/
def sep (P Q : SepPred) : SepPred :=
  fun f => ∃ f₁ f₂, f₁.disjoint f₂ ∧ f₁.union f₂ = f ∧ P f₁ ∧ Q f₂

/-- Empty heap predicate (owns zero bytes). -/
def emp : SepPred := fun f => f = MemFrag.empty

/-- Affine top predicate (`True` on any fragment; useful for framing out arbitrary
unmentioned memory of `IxCC.X86.Memory`). -/
def any : SepPred := fun _ => True

/-- Pure proposition embedded in separation logic on the empty fragment. -/
def pure (P : Prop) : SepPred := fun f => f = MemFrag.empty ∧ P

/-- Separation-logic entailment `P ⊢ₛ Q`. -/
def entails (P Q : SepPred) : Prop := ∀ f, P f → Q f

/-- Direct satisfaction of a separation predicate by an `IxCC.X86.Memory`. -/
def satisfies (m : Memory) (P : SepPred) : Prop := P (MemFrag.ofMemory m)

infixl:60 " ⋆ " => SepPred.sep
infixr:55 " ⊢ₛ " => SepPred.entails
notation:50 f:51 " =⋆ " P:51 => P f
notation:50 m:51 " ⊨ " P:51 => SepPred.satisfies m P

theorem sep_comm (P Q : SepPred) : P ⋆ Q = Q ⋆ P := by
  have fwd (A B : SepPred) (f : MemFrag) (h : (A ⋆ B) f) : (B ⋆ A) f := by
    obtain ⟨f₁, f₂, hdisj, hunion, hA, hB⟩ := h
    exact ⟨f₂, f₁, MemFrag.disjoint_symm hdisj, (MemFrag.union_comm_of_disjoint hdisj).symm.trans hunion, hB, hA⟩
  funext f
  exact propext ⟨fwd P Q f, fwd Q P f⟩

theorem sep_assoc (P Q R : SepPred) : (P ⋆ Q) ⋆ R = P ⋆ (Q ⋆ R) := by
  funext f
  apply propext
  constructor
  · rintro ⟨f₁₂, f₃, hd₁₂₃, hu₁₂₃, ⟨f₁, f₂, hd₁₂, hu₁₂, hP, hQ⟩, hR⟩
    subst hu₁₂
    have ⟨hd₁₃, hd₂₃⟩ := (MemFrag.disjoint_union_l f₁ f₂ f₃).mp hd₁₂₃
    exact ⟨f₁, f₂.union f₃, (MemFrag.disjoint_union_r f₁ f₂ f₃).mpr ⟨hd₁₂, hd₁₃⟩,
      (MemFrag.union_assoc f₁ f₂ f₃).symm.trans hu₁₂₃, hP, ⟨f₂, f₃, hd₂₃, rfl, hQ, hR⟩⟩
  · rintro ⟨f₁, f₂₃, hd₁₂₃, hu₁₂₃, hP, ⟨f₂, f₃, hd₂₃, hu₂₃, hQ, hR⟩⟩
    subst hu₂₃
    have ⟨hd₁₂, hd₁₃⟩ := (MemFrag.disjoint_union_r f₁ f₂ f₃).mp hd₁₂₃
    exact ⟨f₁.union f₂, f₃, (MemFrag.disjoint_union_l f₁ f₂ f₃).mpr ⟨hd₁₃, hd₂₃⟩,
      (MemFrag.union_assoc f₁ f₂ f₃).trans hu₁₂₃, ⟨f₁, f₂, hd₁₂, rfl, hP, hQ⟩, hR⟩

theorem sep_comm_l (P Q R : SepPred) : P ⋆ (Q ⋆ R) = Q ⋆ (P ⋆ R) := by
  rw [← sep_assoc, sep_comm P Q, sep_assoc]

@[simp, grind =] theorem emp_sep (P : SepPred) : emp ⋆ P = P := by
  funext f
  apply propext
  constructor
  · rintro ⟨f₁, f₂, _, hu, h1, h2⟩
    rw [h1, MemFrag.empty_union] at hu
    exact hu ▸ h2
  · intro hP
    exact ⟨MemFrag.empty, f, MemFrag.disjoint_empty_l f, MemFrag.empty_union f, rfl, hP⟩

@[simp, grind =] theorem sep_emp (P : SepPred) : P ⋆ emp = P := by
  rw [sep_comm, emp_sep]

theorem sep_mono {P P' Q Q' : SepPred} (hP : P ⊢ₛ P') (hQ : Q ⊢ₛ Q') :
    (P ⋆ Q) ⊢ₛ (P' ⋆ Q') := by
  rintro f ⟨f₁, f₂, hd, hu, hp, hq⟩
  exact ⟨f₁, f₂, hd, hu, hP f₁ hp, hQ f₂ hq⟩

theorem satisfies_mono {m : Memory} {P Q : SepPred} (h : P ⊢ₛ Q) (hm : m ⊨ P) : m ⊨ Q :=
  h (MemFrag.ofMemory m) hm

theorem sep_exists_left {α : Sort _} (P : α → SepPred) (Q : SepPred) :
    ((fun f => ∃ x, P x f) ⋆ Q) = (fun f => ∃ x, (P x ⋆ Q) f) := by
  funext f
  apply propext
  constructor
  · rintro ⟨f₁, f₂, hd, hu, ⟨x, hP⟩, hQ⟩
    exact ⟨x, f₁, f₂, hd, hu, hP, hQ⟩
  · rintro ⟨x, f₁, f₂, hd, hu, hP, hQ⟩
    exact ⟨f₁, f₂, hd, hu, ⟨x, hP⟩, hQ⟩

theorem sep_exists_right {α : Sort _} (P : SepPred) (Q : α → SepPred) :
    (P ⋆ (fun f => ∃ x, Q x f)) = (fun f => ∃ x, (P ⋆ Q x) f) := by
  rw [sep_comm, sep_exists_left]
  funext f
  exact propext ⟨fun ⟨x, h⟩ => ⟨x, (sep_comm (Q x) P) ▸ h⟩,
    fun ⟨x, h⟩ => ⟨x, (sep_comm P (Q x)) ▸ h⟩⟩

theorem pure_sep (p : Prop) (Q : SepPred) (f : MemFrag) :
    (pure p ⋆ Q) f ↔ p ∧ Q f := by
  constructor
  · rintro ⟨f₁, f₂, _, hu, ⟨rfl, hp⟩, hQ⟩
    rw [MemFrag.empty_union] at hu
    exact ⟨hp, hu ▸ hQ⟩
  · rintro ⟨hp, hQ⟩
    exact ⟨MemFrag.empty, f, MemFrag.disjoint_empty_l f, MemFrag.empty_union f, ⟨rfl, hp⟩, hQ⟩

theorem any_sep_any : any ⋆ any = any := by
  funext f
  apply propext
  constructor
  · intro _; trivial
  · intro _; exact ⟨MemFrag.empty, f, MemFrag.disjoint_empty_l f, MemFrag.empty_union f, trivial, trivial⟩

/-! ### AC Typeclass Instances (Consumed by `Lean.Meta.AC.rewriteUnnormalizedRefl` in `ecancel`) -/

instance : Std.Commutative SepPred.sep := ⟨sep_comm⟩
instance : Std.Associative SepPred.sep := ⟨sep_assoc⟩
instance : Std.LawfulIdentity SepPred.sep SepPred.emp where
  left_id := emp_sep
  right_id := sep_emp

/-! ### Structural Pick & Entailment Combinators (for Doppio-Style `xsep`) -/

theorem ent_refl (P : SepPred) : P ⊢ₛ P := fun _ h => h

theorem ent_trans {P Q R : SepPred} (h₁ : P ⊢ₛ Q) (h₂ : Q ⊢ₛ R) : P ⊢ₛ R :=
  fun f hf => h₂ f (h₁ f hf)

theorem pick_lhere {X B : SepPred} : (X ⋆ B) ⊢ₛ (X ⋆ B) := fun _ h => h

theorem pick_rhere {A X : SepPred} : (A ⋆ X) ⊢ₛ (X ⋆ A) := fun f h => by
  rw [sep_comm]; exact h

theorem pick_one {X : SepPred} : X ⊢ₛ (X ⋆ emp) := fun f h => by
  rw [sep_emp]; exact h

theorem pick_left {A B X FA : SepPred} (h : A ⊢ₛ (X ⋆ FA)) :
    (A ⋆ B) ⊢ₛ (X ⋆ (FA ⋆ B)) := fun f hf => by
  rw [← sep_assoc]; exact sep_mono h (ent_refl B) f hf

theorem pick_right {A B X FB : SepPred} (h : B ⊢ₛ (X ⋆ FB)) :
    (A ⋆ B) ⊢ₛ (X ⋆ (A ⋆ FB)) := fun f hf => by
  rw [sep_comm_l]; exact sep_mono (ent_refl A) h f hf

theorem ent_assoc {Q A B C : SepPred} (h : Q ⊢ₛ (A ⋆ (B ⋆ C))) :
    Q ⊢ₛ ((A ⋆ B) ⋆ C) := fun f hf => by
  rw [sep_assoc]; exact h f hf

theorem ent_step {Q X F P : SepPred} (h₁ : Q ⊢ₛ (X ⋆ F)) (h₂ : F ⊢ₛ P) :
    Q ⊢ₛ (X ⋆ P) := fun f hf => sep_mono (ent_refl X) h₂ f (h₁ f hf)

theorem ent_emp_l {B P : SepPred} (h : B ⊢ₛ P) : (emp ⋆ B) ⊢ₛ P :=
  fun f hf => by rw [emp_sep] at hf; exact h f hf

theorem ent_emp_r {B P : SepPred} (h : B ⊢ₛ P) : (B ⋆ emp) ⊢ₛ P :=
  fun f hf => by rw [sep_emp] at hf; exact h f hf

theorem ent_leaf {Q X : SepPred} (h : Q ⊢ₛ (X ⋆ emp)) : Q ⊢ₛ X :=
  fun f hf => by have := h f hf; rw [sep_emp] at this; exact this

end SepPred

end IxCC.X86.Proof
