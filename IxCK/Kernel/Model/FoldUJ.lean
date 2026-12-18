module

public import IxCK.Kernel.Model.FoldU
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJ
import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
import IxCK.Kernel.Model.Inductives.OpsRules
import IxCK.Kernel.Model.Inductives.DeclBlockStep

public section

/-!
# The declaration fold over a package, uniform inductive route

`foldJ` (`Model/FoldJ.lean`) carries `EnvModelT` through a stream of records over a
judgement package `J`; `foldPU` (`Model/FoldU.lean`) carries `EnvModelU`, a model whose
recorded blocks cover every stored inductive, through the uniform entry's runs.  This
file joins the two: the stream is over `J`, its inductive kind is the uniform
installer's route alone (`BlockRouteJ J`), and the invariant is `EnvModelUT`, a model
with its stored theorem values read (`ThmValOk`) and its stored inductives covered
(`LfpCover`), with the η-family closure.  It implies both `EnvModelT` and `EnvModelU`.

* `BlockStepJ V μ J`: the model step of the uniform installer over `J`;
  `blockStepJ_rulesJ` reads a step over every package inside the rules at `rulesJ`, and
  `blockStepJ_rules` is the step at `rulesJ` (`declBlockJ`).
* `declStep_preservesUJ`: one step keeps `EnvModelUT`.  The value kinds keep the
  input's recorded blocks (`harvestDefnJC`, `harvestThmJ` with `coverA_cons`,
  `harvestOpaqueJC`, `axiomStdJC`), a pinned basis block records its own
  (`basisStepCover`), and a uniform block is `BlockStepJ`.
* `foldUJ`: the fold over `J`, given its block step; `foldRulesU`: the fold at `rulesJ`.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Semantics (JudgeInRules)

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo ConstantVal BlockParts
  Declaration blockParts? EtaFamiliesClosed)

universe w

variable {md : Mode} {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **The fold invariant over a package, uniform route**: a model whose stored theorem
values read to their leaves (`ThmValOk`) and whose recorded blocks cover every stored
inductive (`LfpCover`), and the η-family closure. -/
@[expose] def EnvModelUT (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md) : Prop :=
  (∃ mp : EnvModelM V μ env, ThmValOk mp ∧ LfpCover mp []) ∧ EtaFamiliesClosed env

theorem EnvModelUT.empty : EnvModelUT V μ (Env.empty : Env md) :=
  ⟨⟨EnvModelM.empty V μ, ThmValOk.empty _, lfpCover_empty⟩, EtaFamiliesClosed.empty⟩

theorem EnvModelUT.toT {env : Env md} (h : EnvModelUT V μ env) : EnvModelT V μ env :=
  let ⟨⟨mp, hT, _⟩, hE⟩ := h
  ⟨⟨mp, hT⟩, hE⟩

theorem EnvModelUT.toU {env : Env md} (h : EnvModelUT V μ env) : EnvModelU V μ env :=
  let ⟨⟨mp, _, hc⟩, hE⟩ := h
  ⟨⟨mp, hc⟩, hE⟩

/-- **The uniform installer's model step over a package**: from a covered model at an
η-closed environment, a recorded block's run over `J` gives a covered model at the
result, extending the input's when its theorem values are read, and the η closure
there. -/
@[expose] def BlockStepJ (V : Type w) [SetTheory V] (μ : CheckMode) (J : Judgements md) :
    Prop :=
  ∀ {env env₂ : Env md} {block : List (ConstantInfo md)} {nPd : Nat} {p₀ : BlockParts md}
    (mp : EnvModelM V μ env), EtaFamiliesClosed env → blockParts? nPd block = some p₀ →
    DeclBlockRunJ J env block p₀ env₂ → LfpCover mp [] →
    ∃ mp₂ : EnvModelM V μ env₂, LfpCover mp₂ [] ∧ (ThmValOk mp → ModelExt mp mp₂) ∧
      EtaFamiliesClosed env₂

/-- **`BlockStepJ` at `rulesJ`** from the uniform installer's model step over any package
inside the rules, read at `rulesJ` (`judgeInRules_rulesJ`). -/
theorem blockStepJ_rulesJ
    (hstep : ∀ {env env₂ : Env md} {block : List (ConstantInfo md)} {nPd : Nat}
      {p₀ : BlockParts md}, JudgeInRules (rulesJ (md := md)) →
      (mp : EnvModelM V μ env) → EtaFamiliesClosed env → blockParts? nPd block = some p₀ →
      DeclBlockRunJ rulesJ env block p₀ env₂ → LfpCover mp [] →
      ∃ mp₂ : EnvModelM V μ env₂, LfpCover mp₂ [] ∧ (ThmValOk mp → ModelExt mp mp₂) ∧
        EtaFamiliesClosed env₂) :
    BlockStepJ V μ (rulesJ (md := md)) :=
  fun mp hE hdp h hcov => hstep judgeInRules_rulesJ mp hE hdp h hcov

/-- **The uniform installer's model step at `rulesJ`.** -/
theorem blockStepJ_rules : BlockStepJ V μ (rulesJ (md := md)) :=
  blockStepJ_rulesJ (fun _ => declBlockJ)

/-- **The per-declaration step over a package, uniform route, by dispatch.** -/
theorem declStep_preservesUJ {J : Judgements md} {env env₂ : Env md} {d : Declaration md}
    (hTV : ∀ v v' : Expr md, J.thmValue v v' = v') (hblock : BlockStepJ V μ J)
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp [])
    (hJ : JudgeSound J mp.base2) (hbits : AxiomBitsJ J env) (hE : EtaFamiliesClosed env)
    (hrun : DeclRunJ J (BlockRouteJ J env) env d env₂) : EnvModelUT V μ env₂ := by
  refine ⟨?_, declEtaStepRunJ (fun h' => blockRouteJ_etaClosed hE h') hE hrun⟩
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨mp₂, hext, hc⟩ := harvestDefnJC mp hJ hrun
    exact ⟨mp₂, hT.of_ext hext, hc hcov⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvfr, rfl⟩ := hrun
    have hfresh := Option.isNone_iff_eq_none.mp hcv.1
    obtain ⟨A, mp₂, hac, hA⟩ := harvestThmJ mp hJ hcv hvfr
    obtain ⟨mp₃, hac₃, hc⟩ := coverA_cons (ex := []) (ex' := []) hfresh (fun _ h => h)
      (by intro _ _ h; exact nomatch h) ⟨mp₂, hac⟩
    have hext : ModelExt mp mp₃ := .step
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value')) (A := A)
      .refl hfresh (fun _ _ _ => ConsCrossAt.ofNtc (fun _ h => nomatch h))
      (by
        intro cv₂ v₂ heq
        injection heq with _ hv
        subst hv
        rw [hTV]
        exact ⟨hvfr.2.2.2.2.1, hA⟩)
      hac₃
    exact ⟨mp₃, hT.of_ext hext, hc hcov⟩
  | opaqueDecl cv value =>
    obtain ⟨mp₂, hext, hc⟩ := harvestOpaqueJC mp hJ hrun
    exact ⟨mp₂, hT.of_ext hext, hc hcov⟩
  | axiomDecl cv =>
    -- the `Quot.sound` arm installs nothing
    rcases hrun with ⟨-, rfl⟩ | hR
    · exact ⟨mp, hT, hcov⟩
    obtain ⟨type', hcv, hbranch⟩ := hR
    rcases hbranch with ⟨hok, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · obtain ⟨mp₂, hext, hc⟩ := axiomStdJC mp hJ hbits hcv hok
      exact ⟨mp₂, hT.of_ext hext, hc hcov⟩
    · exact ⟨mp, hT, hcov⟩
  | basisDecl kind =>
    obtain ⟨mp₂, hext, hc⟩ := basisStepCover mp hrun
    exact ⟨mp₂, hT.of_ext hext, hc hcov⟩
  | quotDecl k cv =>
    cases k
    case type =>
      obtain ⟨mp₂, hext, hc⟩ := basisStepCover mp hrun
      exact ⟨mp₂, hT.of_ext hext, hc hcov⟩
    all_goals
      obtain rfl : env₂ = env := hrun
      exact ⟨mp, hT, hcov⟩
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · obtain ⟨mp₂, hext, hc⟩ := basisStepCover mp hrun
      exact ⟨mp₂, hT.of_ext hext, hc hcov⟩
    · obtain ⟨p₀, hp, hb⟩ := hrun
      obtain ⟨mp₂, hc, hext, -⟩ := hblock mp hE hp hb hcov
      exact ⟨mp₂, hT.of_ext (hext hT), hc⟩

/-- **The fold over a package, uniform route**: a stream of records over `J` whose
inductive kind is the uniform installer's route keeps `EnvModelUT`, given the package's
soundness at every prefix model with theorem values read, its axiom bits, and the
uniform installer's model step over `J`. -/
theorem foldUJ {J : Judgements md}
    (hTV : ∀ v v' : Expr md, J.thmValue v v' = v')
    (hJ : ∀ {env : Env md} (mp : EnvModelM V μ env), ThmValOk mp → JudgeSound J mp.base2)
    (hbits : ∀ env : Env md, AxiomBitsJ J env) (hblock : BlockStepJ V μ J)
    {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ J (BlockRouteJ J) env ds env' → EnvModelUT V μ env → EnvModelUT V μ env' := by
  intro hds
  induction hds with
  | nil => exact id
  | cons hd _ ih =>
    intro h
    obtain ⟨⟨mp, hT, hcov⟩, hE⟩ := h
    exact ih (declStep_preservesUJ hTV hblock mp hT hcov (hJ mp hT) (hbits _) hE hd)

/-- **The fold at the derivation package, uniform route** (`foldUJ` at `rulesJ`). -/
theorem foldRulesU {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env' →
    EnvModelUT V μ env → EnvModelUT V μ env' :=
  foldUJ rulesJ_thmValue (fun mp _ => judgeSound_rulesJ_of mp) axiomBits_rulesJ blockStepJ_rules

/-- **The fold at the derivation package, uniform route, from the empty environment**:
`EnvModelT` at the result. -/
theorem foldRulesU_empty {env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) Env.empty ds env') :
    EnvModelT V μ env' :=
  (foldRulesU h EnvModelUT.empty).toT

end Ix.Kernel.Model
