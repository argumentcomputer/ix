import IxVM_A_Refinement.Assembly.WalkTypes
import IxVM_A_Refinement.StatementRel.LoadedReads

/-! # Record ownership, edges and standing roles for a typing walk -/

namespace IxVM.Refinement.Typing

open IxVM.Consistency
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)

/-! ## Kinds of records -/

theorem kind_cases (c : Ixon.Constant) : Standalone c ∨ IsProj c ∨ IsBlock c := by
  cases h : c.info with
  | defn d => exact Or.inl (Or.inl ⟨d, h⟩)
  | recr rc => exact Or.inl (Or.inr (Or.inl ⟨rc, h⟩))
  | axio ax => exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ax, h⟩)))
  | quot q => exact Or.inl (Or.inr (Or.inr (Or.inr ⟨q, h⟩)))
  | dPrj p => exact Or.inr (Or.inl (Or.inl ⟨p, h⟩))
  | iPrj p => exact Or.inr (Or.inl (Or.inr (Or.inl ⟨p, h⟩)))
  | cPrj p => exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨p, h⟩))))
  | rPrj p => exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨p, h⟩))))
  | muts ms => exact Or.inr (Or.inr ⟨ms, h⟩)

theorem standalone_not_proj {c : Ixon.Constant} (hs : Standalone c) (hp : IsProj c) : False := by
  rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    rcases hp with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
    (rw [h] at h'; cases h')

theorem standalone_not_block {c : Ixon.Constant} (hs : Standalone c) (hb : IsBlock c) :
    False := by
  obtain ⟨ms, h'⟩ := hb
  rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at h'; cases h')

theorem proj_not_block {c : Ixon.Constant} (hp : IsProj c) (hb : IsBlock c) : False := by
  obtain ⟨ms, h'⟩ := hb
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [h] at h'; cases h')

theorem memberProjection_isProj (B : _root_.Address) (i : Nat) (m : Ixon.MutConst) :
    IsProj (memberProjection B i m) := by
  cases m with
  | defn d => exact Or.inl ⟨_, rfl⟩
  | indc ind => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | recr rc => exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

theorem constructorProjection_isProj (B : _root_.Address) (i j : Nat) :
    IsProj (constructorProjection B i j) :=
  Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))

theorem ownerOf_memberProjection (x B : _root_.Address) (i : Nat) (m : Ixon.MutConst) :
    Ix.Cert.ownerOf x (memberProjection B i m) = B := by
  cases m <;> rfl

theorem ownerOf_constructorProjection (x B : _root_.Address) (i j : Nat) :
    Ix.Cert.ownerOf x (constructorProjection B i j) = B :=
  rfl

/-! ## The walk -/

set_option maxRecDepth 100000 in
theorem coveredAnchors_mem_shape_or_prelude (r : Ix.Kernel.Role) (h : r ∈ coveredAnchors) :
    r ∈ shapeAnchors ∨ r ∈ preludeRoles := by
  cases r <;> first
    | exact absurd h (by decide)
    | exact Or.inl (by decide)
    | exact Or.inr (by decide)

/-- **`x` is a constant address of the record `c` at `A`**: `A` itself for a record that
declares one constant; a member's address or a constructor's address for a block. A
projection record has none: its address is a constant address of its block. -/
def ConstAddrOf (A : _root_.Address) (c : Ixon.Constant) (x : _root_.Address) : Prop :=
  (x = A ∧ Standalone c) ∨
  ∃ ms i m, c.info = .muts ms ∧ ms[i]? = some m ∧
    (x = memberAddr A i m ∨ ∃ ind j, m = .indc ind ∧ j < ind.ctors.size ∧ x = ctorAddr A i j)

/-- **A reference a step has to find stored**: the run's store holds a record at `x` that is
no block and is in Lean's logic, with its block. -/
def NeedOk (E₀ : Ixon.Env) (x : _root_.Address) : Prop :=
  ∃ c, recordOf E₀ x = some c ∧ ¬ IsBlock c ∧ InLogic c ∧
    ∀ cb, recordOf E₀ (Ix.Cert.ownerOf x c) = some cb → InLogic cb

/-- The roles at which an axiom record or a quotient record may stand: the standard axioms
and the quotient package. -/
def standingRoles : List Ix.Kernel.Role :=
  [.propext, .choice, .quot, .quotMk, .quotLift, .quotInd, .quotSound]

/-- **What the assembly reads of a run's walk**: the addresses `Top` walked under the run's
top-level role context, with their ranks (module docstring). -/
structure TopGraph (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (seeds : List _root_.Address)
    (Top : _root_.Address → Prop) (rank : _root_.Address → Nat) : Prop where
  /-- The seeds are top-walked. -/
  seedsTop : ∀ a ∈ seeds, Top a
  /-- A top-walked address holds a record. -/
  record : ∀ a, Top a → ∃ c, recordOf E₀ a = some c
  /-- A used reference is top-walked at a smaller rank, or covered. -/
  closed : ∀ a x, Top a → UsedRef E₀ a x → (Top x ∧ rank x < rank a) ∨ Covered t x
  /-- A projection record's block is top-walked at a smaller rank. -/
  owner : ∀ a c, Top a → recordOf E₀ a = some c → IsProj c →
    Top (Ix.Cert.ownerOf a c) ∧ rank (Ix.Cert.ownerOf a c) < rank a
  /-- A top-walked block's member and constructor projection records are in the store. -/
  members : ∀ B c ms, Top B → recordOf E₀ B = some c → c.info = .muts ms →
    ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr B i m) = some (memberProjection B i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr B i j) = some (constructorProjection B i j)
  /-- A top-walked projection record is at a member's or a constructor's address of its
  block. -/
  projMember : ∀ a c, Top a → recordOf E₀ a = some c → IsProj c →
    ∃ cb, recordOf E₀ (Ix.Cert.ownerOf a c) = some cb ∧ ConstAddrOf (Ix.Cert.ownerOf a c) cb a
  /-- A top-walked axiom or quotient record stands at a standard axiom's role or a role of
  the quotient package. -/
  standing : ∀ a c, Top a → recordOf E₀ a = some c →
    ((∃ ax, c.info = .axio ax) ∨ ∃ q, c.info = .quot q) →
    ∃ r ∈ standingRoles, t.addressOf? r = some a
  /-- A seed is in Lean's logic, with its block. -/
  seedLogic : ∀ a ∈ seeds, ∀ c, recordOf E₀ a = some c →
    InLogic c ∧ ∀ cb, recordOf E₀ (Ix.Cert.ownerOf a c) = some cb → InLogic cb

/-- **The records a unit's step is asked for**: a definition, a recursor or a block. An axiom
or quotient record is never a unit (`standing_stored`). -/
def UnitKind (c : Ixon.Constant) : Prop :=
  (∃ d, c.info = .defn d) ∨ (∃ rc, c.info = .recr rc) ∨ IsBlock c

/-- **The claim layer's export, as the skeleton takes it**: for a claim in scope and a table
that admits at the address the claim names, the run hashed a collision, or there are a store
of the run's records and a walk of them. `Walk` is the claim layer's: the assembly reads it
through `TopGraph`, and the steps read whatever evidence it carries. -/
def ClaimExport
    (Walk : Ix.Kernel.RoleTable → List _root_.Address → Ixon.Env → Option Nat →
      (_root_.Address → Prop) → (_root_.Address → Nat) → Prop)
    (calls : List (Call F)) (d : Digest) : Prop :=
  ∀ (bytes : ByteArray) (c : Ix.Claim), Ix.Claim.de bytes = .ok c →
    packDigest (Address.blake3Pure bytes) = d → InScopeTyping c →
      ∀ (V : View) (seeds : List _root_.Address), ClaimSeeds c V seeds →
        ∀ ctx, c.context? = some ctx → ∀ (tb : ByteArray) (t : Ix.Kernel.RoleTable),
          Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨ctx.binding, tb⟩ = .ok t →
          V.HashedCollision (bytes :: tb :: committedFootprint) calls ∨
            ∃ (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
              (rank : _root_.Address → Nat),
              LoadedReads.RunStore calls E₀ ∧ Walk t seeds E₀ lim Top rank

end IxVM.Refinement.Typing
