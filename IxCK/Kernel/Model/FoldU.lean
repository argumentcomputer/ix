module

public import IxCK.Kernel.CheckDecl
public import IxCK.Kernel.Model.AxiomPin
public import IxCK.Kernel.Model.FoldJ
public import IxCK.Kernel.Model.Inductives.DeclBlockStep
public import IxCK.Kernel.Semantics.Bridge.DeclRun
public import IxCK.Kernel.Semantics.Inductives.DeclBlock
import IxCK.Kernel.Verify.Inductives.CheckDeclInv
import IxCK.Kernel.Semantics.Inductives.DeclBlockEta
import IxCK.Kernel.Semantics.DeclEta
import IxCK.Kernel.Semantics.Bridge.Decl
import IxCK.Kernel.Model.AxiomBits
import IxCK.Kernel.Model.JudgeSound
import IxCK.Kernel.Verify.ExceptBind

public section

/-!
# The declaration fold of the uniform entry

`checkDeclsU` (`IxCK/Kernel/CheckDecl.lean`) folds `checkDeclU` over a
list of declarations.  This file carries the model invariant through that
fold, at the fueled operations:

* `checkDeclU_run`: an accepted `checkDeclU` is a run record of the
  declaration fold (`DeclRun`), whose inductive arm is `DeclBlockDispatch`:
  a block the recogniser reads (`blockParts?`, read back from the run) and
  the uniform installer's run on it (`DeclBlockRun`).  A pinned basis block
  is the basis arm, as in `checkDecl`'s fold; every other kind is
  `checkDecl`'s own.
* `declStep_preservesU`: one step keeps `EnvModelU`, a model whose recorded
  blocks cover every stored inductive (`LfpCover`), and the η-family
  closure.  The value kinds keep the input's recorded blocks (`harvest*JC`,
  `axiomStdJC`), a pinned basis block records its own (`basisStepCover`),
  and a uniform block records its own (`declBlock`).
* `foldPU` and `checkDeclsU_sound_of`: the fold, from the empty environment.

No native or modeled route occurs: `checkDeclU` sends every inductive block
that is not a pinned basis block to `checkBlock`, and a block the recogniser
does not read never accepts (`checkShapeless_not_ok`).
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal BlockParts BlockRecords
  Declaration checkDecl checkDeclU checkDeclsU fueledOps blockParts? EtaFamiliesClosed)

universe w

variable {md : Mode}

/-- **The inductive arm of the uniform entry, as a run**: a block the recogniser
reads, installed by the uniform installer. -/
@[expose] def DeclBlockDispatch (μ : CheckMode) (F : Nat) (env : Env md)
    (block : List (ConstantInfo md)) (nP : Nat) (env₂ : Env md) : Prop :=
  ∃ p₀ : BlockParts md, blockParts? nP block = some p₀ ∧ DeclBlockRun μ F env block p₀ env₂

/-- **An accepted `checkDeclU` is a run of the declaration fold**, with the uniform
inductive arm: a pinned basis block is the basis arm, any other accepted block was
read by the recogniser and installed by `checkBlock`, and every other declaration
is `checkDecl`'s. -/
theorem checkDeclU_run {μ : CheckMode} {F : Nat} {ev : Ix.Kernel.Evidences md}
    {env env₂ : Env md} {d : Declaration md} {recs? : Option (BlockRecords md)}
    (h : checkDeclU μ (fueledOps μ F) ev env d recs? = .ok env₂) :
    DeclRun μ F (DeclBlockDispatch μ F env) env d env₂ := by
  have hanc := Ix.Kernel.checkDeclU_anchor h
  cases d with
  | indDecl block nP =>
    obtain ⟨-, -, hcase⟩ := Ix.Kernel.checkDeclU_indDecl_inv h
    show (match Ix.Kernel.basisPinHit block with
      | some kind => DeclBasisRun env kind env₂
      | none => DeclBlockDispatch μ F env block nP env₂)
    rcases hcase with ⟨kind, hk, hb⟩ | ⟨hk, -, p, hp, hblk⟩
    · rw [hk]; exact declBasisRunOf hb
    · rw [hk]; exact ⟨p, hp, declBlockRun_of_checkBlock hblk⟩
  | defnDecl cv value hint =>
    have hd : checkDecl μ (fueledOps μ F) ev env (.defnDecl cv value hint) = .ok env₂ := by
      unfold checkDeclU at h; simpa only [hanc] using h
    exact checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ _ => trivial) hd
  | thmDecl cv value =>
    have hd : checkDecl μ (fueledOps μ F) ev env (.thmDecl cv value) = .ok env₂ := by
      unfold checkDeclU at h; simpa only [hanc] using h
    exact checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ _ => trivial) hd
  | opaqueDecl cv value =>
    have hd : checkDecl μ (fueledOps μ F) ev env (.opaqueDecl cv value) = .ok env₂ := by
      unfold checkDeclU at h; simpa only [hanc] using h
    exact checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ _ => trivial) hd
  | axiomDecl cv =>
    have hd : checkDecl μ (fueledOps μ F) ev env (.axiomDecl cv) = .ok env₂ := by
      unfold checkDeclU at h; simpa only [hanc] using h
    exact checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ _ => trivial) hd
  | basisDecl kind =>
    have hd : checkDecl μ (fueledOps μ F) ev env (.basisDecl kind) = .ok env₂ := by
      unfold checkDeclU at h; simpa only [hanc] using h
    exact checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ _ => trivial) hd
  | quotDecl k cv =>
    have hd : checkDecl μ (fueledOps μ F) ev env (.quotDecl k cv) = .ok env₂ := by
      unfold checkDeclU at h; simpa only [hanc] using h
    exact checkDeclRun_of (Ind := fun _ _ _ => True) (fun _ _ => trivial) hd

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **The fold invariant of the uniform entry**: a model whose recorded blocks cover
every stored inductive (`LfpCover`), and the η-family closure. -/
@[expose] def EnvModelU (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md) : Prop :=
  (∃ mp : EnvModelM V μ env, LfpCover mp []) ∧ EtaFamiliesClosed env

theorem EnvModelU.empty : EnvModelU V μ (Env.empty : Env md) :=
  ⟨⟨EnvModelM.empty V μ, lfpCover_empty⟩, EtaFamiliesClosed.empty⟩

/-- **The per-declaration step of the uniform entry, by dispatch**: the η half and a
covered model at the result. -/
theorem declStep_preservesU (hμ : μ.verifiedChecks = true) {F : Nat} {env env₂ : Env md}
    {d : Declaration md} (mp : EnvModelM V μ env) (hcov : LfpCover mp [])
    (hE : EtaFamiliesClosed env) (hrun : DeclRun μ F (DeclBlockDispatch μ F env) env d env₂) :
    EnvModelU V μ env₂ := by
  refine ⟨?_, declEtaStepRun (fun h' => by
    obtain ⟨p₀, -, hb⟩ := h'
    exact declBlockRun_etaClosed hE hb) hE hrun⟩
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨mp₂, -, hc⟩ := harvestDefnJC mp (judgeSound_runJ hμ mp F) (declDefnRun_runJ hrun)
    exact ⟨mp₂, hc hcov⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvfr, rfl⟩ := hrun
    obtain ⟨A, mp₂, hac, -⟩ := harvestThmJ mp (judgeSound_runJ hμ mp F) hcv hvfr
    obtain ⟨mp₃, -, hc⟩ := coverA_cons (ex := []) (ex' := [])
      (Option.isNone_iff_eq_none.mp hcv.1) (fun _ h => h) (by intro _ _ h; exact nomatch h) ⟨mp₂, hac⟩
    exact ⟨mp₃, hc hcov⟩
  | opaqueDecl cv value =>
    rcases hrun with ⟨-, rfl⟩ | hR
    · exact ⟨mp, hcov⟩
    · obtain ⟨mp₂, -, hc⟩ := harvestOpaqueJC mp (judgeSound_runJ hμ mp F) hR
      exact ⟨mp₂, hc hcov⟩
  | axiomDecl cv =>
    -- the `Quot.sound` arm installs nothing
    rcases hrun with ⟨-, rfl⟩ | hR
    · exact ⟨mp, hcov⟩
    obtain ⟨type', hcv, hbranch⟩ := hR
    rcases hbranch with ⟨hok, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · obtain ⟨mp₂, -, hc⟩ :=
        axiomStdJC mp (judgeSound_runJ hμ mp F) (axiomBits_runJ hμ F) hcv hok
      exact ⟨mp₂, hc hcov⟩
    · exact ⟨mp, hcov⟩
  | basisDecl kind =>
    obtain ⟨mp₂, -, hc⟩ := basisStepCover mp hrun
    exact ⟨mp₂, hc hcov⟩
  | quotDecl k cv =>
    cases k
    case type =>
      obtain ⟨mp₂, -, hc⟩ := basisStepCover mp hrun
      exact ⟨mp₂, hc hcov⟩
    all_goals
      obtain rfl : env₂ = env := hrun
      exact ⟨mp, hcov⟩
  | indDecl block nP =>
    simp only [DeclRun] at hrun
    split at hrun
    · obtain ⟨mp₂, -, hc⟩ := basisStepCover mp hrun
      exact ⟨mp₂, hc hcov⟩
    · obtain ⟨p₀, hp, hb⟩ := hrun
      obtain ⟨mp₂, hc, -, -⟩ := declBlock hμ mp hE hp hb hcov
      exact ⟨mp₂, hc⟩

/-- **The fold of the uniform entry**: from any covered environment, an accepted
`checkDeclU` fold keeps `EnvModelU`. -/
theorem foldPU (hμ : μ.verifiedChecks = true) {F : Nat} {ev : Ix.Kernel.Evidences md} :
    ∀ (ds : List (Declaration md × Option (BlockRecords md))) (env : Env md) {env' : Env md},
      EnvModelU V μ env →
      ds.foldlM (fun env (d, recs?) => checkDeclU μ (fueledOps μ F) ev env d recs?) env
        = .ok env' →
      EnvModelU V μ env'
  | [], _, _, hm, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hm
  | (d, recs?) :: ds, env, _, hm, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨env₁, h₁, h⟩ := Ix.Kernel.exceptBind_ok h
    obtain ⟨⟨mp, hcov⟩, hE⟩ := hm
    exact foldPU hμ ds env₁ (declStep_preservesU hμ mp hcov hE (checkDeclU_run h₁)) h

/-- **The acceptance theorem of the uniform entry**: every list of declarations
`checkDeclsU` accepts in a validating mode admits a model. -/
theorem checkDeclsU_sound_of (hμ : μ.verifiedChecks = true) {F : Nat}
    {ev : Ix.Kernel.Evidences md} {ds : List (Declaration md × Option (BlockRecords md))}
    {env' : Env md} (h : checkDeclsU μ (fueledOps μ F) ev ds = .ok env') :
    Nonempty (EnvModelM V μ env') :=
  let ⟨⟨mp, _⟩, _⟩ := foldPU hμ ds Env.empty EnvModelU.empty h
  ⟨mp⟩

end Ix.Kernel.Model
