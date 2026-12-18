module

public import IxCK.Kernel.Verify.Inductives.RecStage
import IxCK.Kernel.Verify.Level
import IxCK.Kernel.Model.Annot.Bit
import IxCK.Kernel.Verify.Shift
import IxCK.Kernel.Model.BasisEmpty
import IxCK.Kernel.Model.Annot.Laws
public import IxCK.Kernel.Model.Annot.EnvModelM
public import IxCK.Kernel.Model.Inductives.OpsRules
import IxCK.Kernel.Model.JudgeRules
import IxCK.Kernel.Model.Capstone

public section

/-!
# The recursor stage's readings

Facts about how the recursor stage's stored terms read, for
`blockRecStaged_of`'s premises (`Model/Inductives/BlockStageRec.lean`):
the `instPisAtLift` reading
battery, and the stored types' readings with their grading.

The family's level arithmetic rests on the elimination-level PIN
(`checkBlockRecElimPin`): every recursor's conclusion sort — the sort
the kernel's own sort check gave it — is `Level.isEquiv` to the
generated level `structElimLevel p.elim p.large` (the family record's
`RecFamFacts.pin`, `Verify/Inductives/RecStage.lean`).  The model
reads it at a ground assignment (`blockRecElimPin_run`,
`BlockRecPreRun.lean` §38.1): the family eliminates at ONE level, the
checked one.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel.Semantics SetTheory
open Ix.Kernel (Env Expr Key LevelParam Level ConstantVal ConstantInfo)


/-! ## The `instPisAtLift` reading battery

A rule's generated forms are
built with `Expr.instPisAtLift`, and the ih telescope is opened with
`Expr.instantiateList`; both are written for arguments that may mention
the ambient binders, while `denoteMeta_beta` wants a bvar-CLOSED
replacement.  At the frame `denoteMeta` actually reads — the rule body
OPENED at fvars — the arguments ARE bvar-closed, and there both
operations collapse onto ones the model owns
(`instPisAtLift_eq_instPisAt`, `instantiateList_eq_instSeq`,
`Verify/Inductives/BlockRecInv.lean`), so the readings are corollaries,
not new inductions. -/

variable {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)} {φ : LevelParam → Nat}

/-! ## The stored types READ, and their readings are GRADED

`blockRecStaged_of`'s `hrd` has three components: the recursor's
stored type reads, its reading is graded, and the leaf inhabits it.
The first two are **run facts** — the type's check ran `inferType`
on the STORED type at the constructors' environment, and the
operations' judgements are sound for the rules (`RulesOps`) — and this
is them.  The third is the recursion theorem and belongs to
the recursor model (`graphRecPre_core`).

The recipe: the stored type's own scoping, the rules package's
`JudgeSound.accepted` for the reading (`judgeSound_rulesJ_of`), and its
sort claim (`sortClaim_rulesJ_of`) for the grading. The run-tier forms
(`hμ`, fuel `F`) are the instances at `runOps F`. -/

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **A checked constant's type reads, the reading is graded, AND it
lands in the universe the check's own `ensureSort` named.**

The sort component is one step further into the pair the grading
already runs: the check infers the stored type and `ensureSort`s the
result, and the operations' judgements turn those into an inference
and a reduction to a sort, whose sort claim (`SortClaimJ rulesJ`) grades
the reading and places it in `univ (u.eval ψ)`.  What it reads of the check (`ConstChecked`) is the
stored type closed and inferred; annotation plays no part, so the
generated stage's `classConstOk` (the type stored as generated) supplies
it as the stream's `checkConstantVal` does.

**This is the `hlvl` route**: the level a recursor's type lives at is
the check's INFERRED one, and it already accounts for the binders'
levels, so nothing has to pin the reading's binder numerals. -/
theorem constChecked_reads_ops {env : (Env md)} (mp : EnvModelM V μ env) {O : RulesOps md}
    {cv cvA : (ConstantVal md)} (h : Ix.Kernel.ConstChecked O.ops env cv cvA) :
    ∃ u : Level, ∀ ψ : LevelParam → Nat, ∃ ta : AnnotTerm,
      denoteMeta mp.base2.acval env ψ 0 cvA.type = some ta ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
      ∀ ρ : Nat → V, interp V ρ ta ∈ˢ (univ (u.eval ψ) : V) := by
  obtain ⟨stype, u, hrun, hsort⟩ := h.sorted
  refine ⟨u, fun ψ => ?_⟩
  have htf' := h.noFvar
  have hbt' := h.bounded
  have hwt : Expr.WScoped 0 cvA.type := Expr.WScoped.of_not_hasFvar htf'
  have hnlt : cvA.type.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar htf'
  have hLt : Expr.LeavesBounded cvA.type := fun l hl => by
    rw [hnlt] at hl
    exact absurd hl (List.not_mem_nil)
  have hi := O.judged.infer _ _ _ _ hrun
  have hs := O.judged.sort _ _ _ _ hsort
  obtain ⟨ta, hta⟩ := (judgeSound_rulesJ_of mp).accepted ψ hi hwt hbt' hLt
  have hsem := sortClaim_rulesJ_of mp ψ hi hs hwt hbt' hLt (CtxOk.nil hnlt) hta
  exact ⟨ta, hta, fun ρ => (hsem ρ (Ix.Kernel.Semantics.Sat_nil V ρ)).1,
    fun ρ => (hsem ρ (Ix.Kernel.Semantics.Sat_nil V ρ)).2⟩

theorem constChecked_reads {env : (Env md)} (hμ : μ.verifiedChecks = true)
    (mp : EnvModelM V μ env) {F : Nat} {cv cvA : (ConstantVal md)}
    (h : Ix.Kernel.ConstChecked (Ix.Kernel.fueledOps μ F) env cv cvA) :
    ∃ u : Level, ∀ ψ : LevelParam → Nat, ∃ ta : AnnotTerm,
      denoteMeta mp.base2.acval env ψ 0 cvA.type = some ta ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
      ∀ ρ : Nat → V, interp V ρ ta ∈ˢ (univ (u.eval ψ) : V) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact constChecked_reads_ops mp (O := runOps F) h

/-- **`hrd`'s first two components, at the whole recursor stage.**
Every stored recursor's type reads at the constructors' environment
and its reading is graded — from the stage's own
type checks (`ConstChecked`), at the type record of each stored recursor
(`RecStage.tyGenAt`, `Verify/Inductives/RecStage.lean`). -/
theorem recStage_tyReads_ops {envC : (Env md)}
    (mpC : EnvModelM V μ envC) {O : RulesOps md} {p : Ix.Kernel.BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))}
    {memR : Nat → Prop} (h : Ix.Kernel.RecStageG O.ops envC p cvTas ctorsAs rs memR) :
    ∀ r ∈ rs, ∃ u : Level, ∀ ψ : LevelParam → Nat, ∃ ta : AnnotTerm,
      denoteMeta mpC.base2.acval envC ψ 0 r.1.type = some ta ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
      ∀ ρ : Nat → V, interp V ρ ta ∈ˢ (univ (u.eval ψ) : V) := by
  obtain ⟨R⟩ := id h
  intro r hr
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  obtain ⟨rc, u, -, -, ⟨E⟩⟩ := R.tyGenAt hi
  exact constChecked_reads_ops mpC E.hcv

theorem recStage_tyReads {envC : (Env md)} (hμ : μ.verifiedChecks = true)
    (mpC : EnvModelM V μ envC) {p : Ix.Kernel.BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {F : Nat}
    {memR : Nat → Prop} (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC p cvTas ctorsAs rs memR) :
    ∀ r ∈ rs, ∃ u : Level, ∀ ψ : LevelParam → Nat, ∃ ta : AnnotTerm,
      denoteMeta mpC.base2.acval envC ψ 0 r.1.type = some ta ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
      ∀ ρ : Nat → V, interp V ρ ta ∈ˢ (univ (u.eval ψ) : V) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact recStage_tyReads_ops mpC (O := runOps F) h

/-- **`blockRecStaged_of`'s `hrd`, reduced to the MEMBERSHIP.**  The
reading and its grading are the run's (`recStage_tyReads`); what
is left is that the leaf inhabits the reading — the recursion theorem,
which the recursor model delivers as `hmem` in this shape. -/
theorem hrd_of_mem_ops {envC : (Env md)}
    (mpC : EnvModelM V μ envC) {O : RulesOps md} {p : Ix.Kernel.BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))}
    {acv : Key md → (LevelParam → Nat) → AnnotTerm}
    {memR : Nat → Prop} (h : Ix.Kernel.RecStageG O.ops envC p cvTas ctorsAs rs memR)
    (hmem : ∀ r ∈ rs, ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
      denoteMeta mpC.base2.acval envC ψ 0 r.1.type = some ta →
      ∀ ρ : Nat → V, interp V ρ (acv r.1.name ψ) ∈ˢ interp V ρ ta) :
    ∀ r ∈ rs, ∀ ψ : LevelParam → Nat, ∃ ta : AnnotTerm,
      denoteMeta mpC.base2.acval envC ψ 0 r.1.type = some ta ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
      (∀ ρ : Nat → V, interp V ρ (acv r.1.name ψ) ∈ˢ interp V ρ ta) := by
  intro r hr ψ
  obtain ⟨_, hru⟩ := recStage_tyReads_ops (V := V) mpC h r hr
  obtain ⟨ta, hta, hok, -⟩ := hru ψ
  exact ⟨ta, hta, hok, hmem r hr ψ ta hta⟩

theorem hrd_of_mem {envC : (Env md)} (hμ : μ.verifiedChecks = true)
    (mpC : EnvModelM V μ envC) {p : Ix.Kernel.BlockParts md} {cvTas : List (ConstantVal md)}
    {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {F : Nat}
    {acv : Key md → (LevelParam → Nat) → AnnotTerm}
    {memR : Nat → Prop} (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC p cvTas ctorsAs rs memR)
    (hmem : ∀ r ∈ rs, ∀ (ψ : LevelParam → Nat) (ta : AnnotTerm),
      denoteMeta mpC.base2.acval envC ψ 0 r.1.type = some ta →
      ∀ ρ : Nat → V, interp V ρ (acv r.1.name ψ) ∈ˢ interp V ρ ta) :
    ∀ r ∈ rs, ∀ ψ : LevelParam → Nat, ∃ ta : AnnotTerm,
      denoteMeta mpC.base2.acval envC ψ 0 r.1.type = some ta ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ ta) ∧
      (∀ ρ : Nat → V, interp V ρ (acv r.1.name ψ) ∈ˢ interp V ρ ta) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact hrd_of_mem_ops mpC (O := runOps F) h hmem

end Ix.Kernel.Model
