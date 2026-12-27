import Lean

/-!
# Scoped Attributes for `SymM`-Based Symbolic Execution (`IxCC.X86.Proof.SymAttr`)

Port of Kraken's `Kraken/Attribute.lean` (MIT License, Copyright (c) 2026 AeneasVerif;
see `IxCC/IxCC/X86/Proof/NOTICE`) for `IxCC.X86`:
- `@[kstep]`: definitions unfolded by `kdeltaBetaOnly` (with let-hoisting) during `kstep`.
- `@[kspec]`: specification / single-step / separation-logic rewrite lemmas indexed in a
  `Lean.Meta.Sym.Pattern` `DiscrTree` and automatically dispatched by `kstep`.
- `@[ksimp]`: `Lean.Meta.Sym.Simp.SymSimpExtension` rewrite lemmas applied by `Sym.simpGoal`.
-/

set_option autoImplicit false

namespace IxCC.X86.Proof

open Lean
open Lean.Meta

initialize kstepExtension : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    name := `ixccKstepExtension
    addEntry := fun s n => s.insert n
    initial := {}
  }

initialize registerBuiltinAttribute {
  name := `kstep
  descr := "declarations to be delta-unfolded with let-hoisting during `kstep`"
  add := fun declName _stx _kind => do
    modifyEnv fun env => kstepExtension.addEntry env declName
}

initialize kspecExtension : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    name := `ixccKspecExtension
    addEntry := fun s n => s.insert n
    initial := {}
  }

initialize registerBuiltinAttribute {
  name := `kspec
  descr := "specification lemmas indexed in `DiscrTree` and dispatched by `kstep`"
  add := fun declName _stx _kind => do
    modifyEnv fun env => kspecExtension.addEntry env declName
}

initialize ksimpExt : Sym.Simp.SymSimpExtension ←
  Sym.Simp.registerSymSimpAttr `ksimp "Sym.Simp theorems used by `kstep`"

end IxCC.X86.Proof
