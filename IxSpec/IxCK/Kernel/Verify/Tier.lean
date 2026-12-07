module

public import IxCK.Kernel.Tier.Check
public import IxCK.Kernel.Rules.Rel
public import IxCK.Kernel.Verify.EnvWF

public section

/-!
# Typing-tier specification predicates (`Typed`, `SortTyped`, `ScopeOf`, `DeclTyped`, `TypedIn`)

Extracted from `IxCK/Kernel/Verify/Tier.lean` (definitions only, without the
tier proof tree).
-/

namespace Ix.Kernel.Tier

open Ix.Kernel Ix.Kernel.Cached

/-- **A typed member** in `E`: its type is a sort, and its value annotates
(`installValue`) to a term whose type is convertible to its type. -/
@[expose] def Typed (E : Env md) (c : ConstantVal md) (v : Expr md) : Prop :=
  (∃ s u, Rules.Infer E .full 0 c.type s ∧ Rules.Red E 0 s (.sort u)) ∧
  ∃ F jv vt, installValue (fueledOps .verified F) E c v = .ok jv ∧
    Rules.Infer E .full 0 jv vt ∧ Rules.DefEq E 0 vt c.type

/-- **A header whose type is a sort** in `E` (an axiom's typing). -/
@[expose] def SortTyped (E : Env md) (c : ConstantVal md) : Prop :=
  ∃ s u, Rules.Infer E .full 0 c.type s ∧ Rules.Red E 0 s (.sort u)

/-- **A tier constant's scope** (Lean's lattice by staging), given the tier
constants `pre` checked before its declaration and the declaration's own
constants `blk`: the tier constants its check sees beside the logical
environment. A block member's is its block and every tier constant before it
(a partial block's are all partial, `TypedIn`); an unsafe opaque's is none
(Lean checks it in safe mode); an unsafe axiom's, the tier constants before
it. -/
@[expose] def ScopeOf (pre blk : List (TierConst md)) : TierDecl md → List (TierConst md)
  | .defs .. => blk ++ pre
  | .unsafeOpaque .. => []
  | .unsafeAxiom _ => pre

/-- **What the tier establishes of a constant `c`** of the declaration `d`,
whose constants are `blk`, checked after the tier constants `pre`: its
safety is `d`'s; a block member is the install of a member's header at the
extension by `pre`, and typed in its scope; an unsafe opaque, the only
constant of its declaration, is the install of its header at the logical
environment and typed in its scope (the logical environment); an unsafe
axiom, likewise alone, is the install of its header at the extension by
`pre`, its type a sort in its scope. -/
@[expose] def DeclTyped (env : Env md) (pre blk : List (TierConst md)) (c : TierConst md) :
    TierDecl md → Prop
  | .defs s ms => c.safety = s ∧ ∃ m ∈ ms,
      (∃ F, installConstantVal (fueledOps .verified F) (env.extendOpaque pre) m.1 = .ok c.cv) ∧
      Typed (env.extendOpaque (ScopeOf pre blk (.defs s ms))) c.cv m.2
  | .unsafeOpaque cv v => c.safety = .unsaf ∧ blk = [c] ∧
      (∃ F, installConstantVal (fueledOps .verified F) env cv = .ok c.cv) ∧
      Typed (env.extendOpaque (ScopeOf pre blk (.unsafeOpaque cv v))) c.cv v
  | .unsafeAxiom cv => c.safety = .unsaf ∧ blk = [c] ∧
      (∃ F, installConstantVal (fueledOps .verified F) (env.extendOpaque pre) cv = .ok c.cv) ∧
      SortTyped (env.extendOpaque (ScopeOf pre blk (.unsafeAxiom cv))) c.cv

/-- **`c` is a typed tier constant of `ts`, from `ds`**: `ts` is the
constants after `c`'s declaration, the declaration's own (`blk`), and the
ones before it (`pre`); `c` is typed in its scope as a constant of a
declaration `d` of `ds` (`DeclTyped`); and a partial member's scope is
partial: partial code sees no unsafe constant. -/
@[expose] def TypedIn (env : Env md) (ds : List (TierDecl md)) (ts : List (TierConst md))
    (c : TierConst md) : Prop :=
  ∃ later blk pre, ts = later ++ blk ++ pre ∧ c ∈ blk ∧ ∃ d ∈ ds, DeclTyped env pre blk c d ∧
    (d.stage = 0 → ∀ x ∈ ScopeOf pre blk d, x.safety = .part)

end Ix.Kernel.Tier
