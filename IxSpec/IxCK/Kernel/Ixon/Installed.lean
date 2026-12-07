import IxCK.Kernel.Verify.Cached.AgreeFloor

/-! # Per-declaration install skeleton (`declSkel`)

Extracted from `IxCK/Kernel/Ixon/Installed.lean` (definitions only). -/

namespace Ix.Kernel.Cached

open Ix.Kernel Ix.Kernel.Cached

/-- The install skeleton a value or axiom declaration contributes under its
own name; `none` for the declarations whose skeletons depend on the block
(`basisDecl`, `quotDecl`, `indDecl`) and for the inert declarations (`sorryAx`,
`Quot.sound`, and the five `§7.10` compiler-trust declarations) that install
nothing of their own. -/
def declSkel : Declaration md → Option (InstallSkel md)
  | .defnDecl cv _ _ => some (.defn cv.name)
  | .thmDecl cv _ => some (.thm cv.name)
  | .opaqueDecl cv _ => if cv.name.isCompilerTrustOpaque then none else some (.ax cv.name)
  | .axiomDecl cv =>
    if cv.name = sorryAxName ∨ cv.name = quotSoundName ∨ cv.name.isCompilerTrustAxiom = true then none
    else some (.ax cv.name)
  | _ => none

end Ix.Kernel.Cached
