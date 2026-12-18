module

import IxCK.Kernel.Model.FoldU
public import IxCK.Kernel.Denotes
public import IxCK.Kernel.CheckDecl
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Model.Iota
public section

/-!
# The main theorem for the uniform entry

What `checkDeclsU` (`IxCK/Kernel/CheckDecl.lean`) accepts has a model, with
the same conclusion as `model_exists` (`IxCK/Kernel/MainTheorem.lean`).
`checkDeclsU` folds `checkDeclU` over a list of declarations, each inductive
block with its stored records, starting from the empty environment; it runs
here at the fueled operations of the verified mode, at every fuel `F`.  Every
inductive block that is not a pinned basis block goes to the uniform installer
(`checkBlock`); a pinned basis block installs its pin, and every other
declaration is `checkDecl`'s.  The proof is the fold of
`IxCK/Kernel/Model/FoldU.lean`.
-/

namespace Ix.Kernel

open SetTheory

universe w

/-- **The main theorem for the uniform entry.**  Every environment `checkDeclsU`
accepts, at the verified mode's fueled operations at any fuel, has a model in
every set theory, at every mode `md` and every role-table evidence `ev`. -/
theorem model_existsU {md : Mode} (V : Type w) [SetTheory V]
    (ev : Evidences md) (F : Nat) (ds : List (Declaration md × Option (BlockRecords md)))
    (env : Env md) (accepted : checkDeclsU .verified (fueledOps .verified F) ev ds = .ok env) :
    Nonempty (Model V env) := by
  obtain ⟨m⟩ := Model.checkDeclsU_sound_of (V := V) rfl accepted
  exact ⟨Model.Model.ofEnvModelM m⟩

end Ix.Kernel
