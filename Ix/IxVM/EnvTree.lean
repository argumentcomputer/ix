module
public import Ix.AssumptionTree
public import Ix.IxVM.ClaimSeeds

set_option autoImplicit false

/-! # Canonical Merkle tree of claimable constants (`Ix.IxVM.EnvTree`)

Minimal leaf module defining `envCanonicalTree`, split out of
`Ix.IxVM.ClaimHarness` so runtime CLI modules (`Ix.Cli.TreeCmd`) do not pull
`Ix.CompileCertified` or the compiler/annotator dependency cone. -/

@[expose] public section

namespace Ix.IxVM.EnvTree

/-- Canonical merkle tree over every const address of `env` a claim may name
    (`claimableConsts`): the owned tree of a `checkEnv` claim on the whole of
    `env`, which leaves out the unsafe and partial constants and those that use
    an inert axiom, which IxVM refuses. -/
def envCanonicalTree (env : Ixon.Env) : Option Ix.AssumptionTree :=
  Ix.AssumptionTree.canonical (IxVM.ClaimHarness.claimableConsts env)

end Ix.IxVM.EnvTree

end
