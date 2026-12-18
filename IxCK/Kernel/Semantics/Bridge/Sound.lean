module

public import IxCK.Kernel.Semantics.Inductives.DeclNative
public import IxCK.Kernel.Verify.BlockRel.Sound
import IxCK.Kernel.Semantics.Bridge.DeclRun

@[expose] public section

/-!
# The assembly: the RUN bridge

`checkDecl` → `DeclRun` by dispatch, off no invariant at all.

The five non-inductive declaration kinds have run-only bridges in
`Semantics/Bridge/DeclRun.lean`; an unpinned inductive block passes through
the uniform installer (`checkBlock`, `IxCK/Kernel/Inductives/BlockTail.lean`)
and is inverted into `DeclUniformRunJ (runJ μ F) (whnfRun μ F)` via
`BlockRun.checkBlock_sound` (`Verify/BlockRel/Sound.lean`).
-/

namespace Ix.Kernel.Semantics
open Ix.Kernel.Term Ix.Kernel.Verify

variable {ev : Evidences md}
universe w

/-- **The RUN bridge, whole**: every accepted declaration produces a `DeclRun`
record whose unpinned inductive branch is a `DeclUniformRunJ (runJ μ F) (whnfRun μ F)`
witness. -/
theorem checkDeclRun_ofEnvFactsE
    {μ : CheckMode} {F : Nat} {env env₂ : Env md}
    {d : Declaration md}
    (h : checkDecl μ (fueledOps μ F) ev env d = .ok env₂) :
    DeclRun μ F (DeclUniformRunJ (runJ μ F) (whnfRun μ F) env) env d env₂ :=
  checkDeclRun_of
    (fun {block nP} hpin hh => by
      simp only [checkDecl] at hh
      obtain ⟨-, hh⟩ := checkIndShape_bind_ok hh
      simp only [hpin] at hh
      by_cases hok : indParamsOk nP block = true
      · rw [if_pos hok] at hh
        cases hparts : blockParts? nP block with
        | some p =>
          rw [hparts] at hh
          exact checkBlock_fueled_runJ hparts hh
        | none =>
          rw [hparts] at hh
          exact (checkShapeless_ne_ok hh).elim
      · rw [if_neg hok] at hh
        exact nomatch hh) h

end Ix.Kernel.Semantics
