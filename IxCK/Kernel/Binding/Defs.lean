module

public import IxCK.Kernel.Binding.EqnsKit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Stored role shapes (`Ix.Kernel.Binding.Defs`)

Defines `Shapes G env`, the stored shapes accumulated across admitted role
groups `G`: `Bool` and its constructors, the seven types of string-literal
support (`strLitSupported`), `Iff` and `Nonempty`, and the validated
equation-role and walked-anchor shapes (`EqnsRoleShape`) for groups `46..76`. -/

namespace Ix.Kernel.Binding

open Ix.Kernel (Role Env)

/-- The stored shapes later groups read, at the admitted groups `G`: `Bool`
and its constructors, the seven types of string-literal support, `Iff` and
`Nonempty`, and the validated equation-role shapes for `46 ≤ groupOf r`. -/
structure Shapes (G : Nat → Prop) (env : Env .anon) : Prop where
  bool : G (groupOf .bool) →
    BoolPinned env ∧ BoolCtorsStored env ∧ BoolCtorsTyped env
  char : G (groupOf .char) → Ix.Kernel.charTyOk (env.find? Ix.Kernel.charName) = true
  string : G (groupOf .string) →
    Ix.Kernel.stringTyOk (env.find? Ix.Kernel.stringName) = true
  list : G (groupOf .list) →
    Ix.Kernel.listTyOk (env.find? Ix.Kernel.listName) = true ∧
    Ix.Kernel.listNilTyOk (env.find? Ix.Kernel.listNilName) = true ∧
    Ix.Kernel.listConsTyOk (env.find? Ix.Kernel.listConsName) = true
  charOfNat : G (groupOf .charOfNat) →
    Ix.Kernel.charOfNatTyOk (env.find? Ix.Kernel.charOfNatName) = true
  stringOfList : G (groupOf .stringOfList) →
    Ix.Kernel.stringOfListTyOk (env.find? Ix.Kernel.stringOfListName) = true
  iff : G (groupOf .iff) → IffPinned env
  nonempty : G (groupOf .nonempty) → NonemptyPinned env
  eqns : ∀ r : Role, 46 ≤ groupOf r → G (groupOf r) → EqnsRoleShape env r

/-- Restrict `Shapes` to any smaller admitted-group predicate `G'`. -/
theorem Shapes.mono {G G' : Nat → Prop} {env : Env .anon}
    (h : ∀ g, G' g → G g) (hs : Shapes G env) : Shapes G' env where
  bool hg := hs.bool (h _ hg)
  char hg := hs.char (h _ hg)
  string hg := hs.string (h _ hg)
  list hg := hs.list (h _ hg)
  charOfNat hg := hs.charOfNat (h _ hg)
  stringOfList hg := hs.stringOfList (h _ hg)
  iff hg := hs.iff (h _ hg)
  nonempty hg := hs.nonempty (h _ hg)
  eqns r h46 hg := hs.eqns r h46 (h _ hg)

end Ix.Kernel.Binding
