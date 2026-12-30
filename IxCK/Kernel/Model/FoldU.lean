module

public import IxCK.Kernel.Model.FoldJ
public import IxCK.Kernel.Model.JudgeRulesCore
public import IxCK.Kernel.Model.Inductives.Uniform.LfpClause
public import IxCK.Kernel.Model.Inductives.Uniform.BasisLfp

public section

/-!
# The declaration fold over `EnvModelU`

`foldJ` (`Model/FoldJ.lean`) carries the kernel's `EnvModelM`; the uniform
inductive installer's model step works on the additive `EnvModelU`
(`Model/Inductives/Uniform/LfpClause.lean`: `EnvModelM` together with the
recorded lfp blocks and their coverage of every stored non-`Quot` inductive).
This file restates the fold at `EnvModelU`:

* `EnvModelTU`: an `EnvModelU` whose stored theorem values read to their
  leaves, and the η-family closure; `EnvModelTU.toT` forgets to `EnvModelT`;
* `EnvModelU.ofExt`: a model extension that adds no inductive, keeps every
  lookup and the literal guards, adds no projection table, and leaves the
  recorded members' constructor containers alone keeps `EnvModelU`;
  `EnvModelU.ofCons` is its single fresh cons instance (a definition, theorem,
  opaque or axiom);
* `declStep_preservesTU`: the per-declaration step, reusing the value kinds'
  harvests (`harvestDefnJ`, `harvestOpaqueJ`, `axiomStdJ`) and the pinned basis
  step at `EnvModelU` (`basisStepExtU`), the unpinned inductive kind's step a
  parameter;
* `foldJU` and `foldRulesU`: the fold over a package and at `rulesJ`.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Model.Uniform

open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal Declaration)

universe w

variable {md : Mode}
variable {V : Type w} [SetTheory V]
variable {μ : CheckMode}

/-! ## Transport of `EnvModelU` along an extension that adds no inductive -/

/-- **An extension adding no inductive keeps `EnvModelU`**: the recorded lfp
blocks transport verbatim when the extension keeps every lookup
(`FindPreserved`), the literal guards (`LitGuardsMono`), adds no projection
table, brings no new inductive, and leaves the recorded members' constructor
containers unchanged. -/
def Uniform.EnvModelU.ofExt {env env₂ : Env md} (u : EnvModelU V μ env)
    (mp₂ : EnvModelM V μ env₂) (hext : ModelExt u.mp mp₂)
    (hF : FindPreserved env env₂) (hG : LitGuardsMono env env₂)
    (hP : ∀ (sn : Key md) (i : Nat), env.findProj? sn i = none → env₂.findProj? sn i = none)
    (hind : ∀ n cv caps, env₂.find? n = some (.indInfo cv caps) →
      env.find? n = some (.indInfo cv caps))
    (hnc : ∀ D ∈ u.lfpBlocks, ∀ c, c < D.k →
      uNestContainer env₂ (D.member c) = uNestContainer env (D.member c)) :
    EnvModelU V μ env₂ :=
  have hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k :=
    fun k hk => (ModelExt.preserves_isSome_acval hext k hk).2
  u.transport mp₂
    (fun _ _ hf _ => hF hf)
    (fun n _ hf _ => hag n (by rw [hf]; rfl))
    (fun n cv caps hf ψ ta hta => by
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun n cv nP nF hf ψ ta hta => by
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun n cv nP nF hf names B hB ψ d ta hta => by
      have hcb := uNestCanonCrest_constsBound
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hB
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d B hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d B hcb hta)
    (fun n cv caps hf nP ty hty ψ d ta hta => by
      have hcb := uInstPisWith_constsBound (uNestPhs_constsBound nP)
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hty
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d ty hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d ty hcb hta)
    (fun n cv caps hf _ _ => ⟨hind n cv caps hf, List.not_mem_nil⟩)
    (fun _ hn => nomatch hn)
    hnc

/-- **A fresh cons that is neither an inductive, a constructor nor a projection
table keeps `EnvModelU`** (a definition, theorem, opaque or axiom):
`EnvModelU.ofExt` at one cons. -/
def Uniform.EnvModelU.ofCons {env : Env md} (u : EnvModelU V μ env) {c₀ : ConstantInfo md}
    (mp₂ : EnvModelM V μ ⟨c₀ :: env.consts⟩) (hext : ModelExt u.mp mp₂)
    (hfresh : (env.find? c₀.name).isNone = true)
    (hntc : ∀ tbl, c₀ ≠ .projInfo tbl := by intro _ h; exact nomatch h)
    (hnind : ∀ cv caps, c₀ ≠ .indInfo cv caps := by intro _ _ h; exact nomatch h)
    (hnctor : ∀ cv nP nF, c₀ ≠ .ctorInfo cv nP nF := by intro _ _ _ h; exact nomatch h) :
    EnvModelU V μ ⟨c₀ :: env.consts⟩ :=
  have hf0 : env.find? c₀.name = none := Option.isNone_iff_eq_none.mp hfresh
  have hext3 := basisInstallRun_ext (bs := [c₀]) ⟨hfresh, rfl⟩
    (fun c hc tbl => by
      rcases List.mem_singleton.mp hc with rfl
      exact hntc tbl)
  have hent : ∀ C : Key md, uCtorEntry C c₀ = none := by
    intro C
    cases c₀ with
    | ctorInfo cv nP nF => exact absurd rfl (hnctor cv nP nF)
    | _ => rfl
  u.ofExt mp₂ hext hext3.1 hext3.2.1 hext3.2.2
    (fun n cv caps hf => by
      rw [Ix.Kernel.Env.find?_cons] at hf
      split at hf
      · exact absurd (Option.some.inj hf) (hnind cv caps)
      · exact hf)
    (fun D hD c hc => by
      obtain ⟨cv, caps, hf⟩ := (u.lfp_ok D hD).2.1.2.1 c hc
      exact uNestContainer_cons hf0 (by rw [hf]; rfl) (hent _))

/-! ## The invariant -/

/-- **The fold invariant at `EnvModelU`**: a uniform model whose stored theorem
values read to their leaves, and the η-family closure. -/
@[expose] def EnvModelTU (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md) : Prop :=
  (∃ u : EnvModelU V μ env, ThmValOk u.mp) ∧ EtaFamiliesClosed env

theorem EnvModelTU.empty : EnvModelTU V μ (Env.empty : Env md) :=
  ⟨⟨EnvModelU.empty V μ, ThmValOk.empty _⟩, EtaFamiliesClosed.empty⟩

/-- `EnvModelTU` forgets to the kernel's invariant. -/
theorem EnvModelTU.toT {env : Env md} (h : EnvModelTU V μ env) : EnvModelT V μ env :=
  let ⟨⟨u, hT⟩, hE⟩ := h
  ⟨⟨u.mp, hT⟩, hE⟩

/-! ## The step -/

/-- **The per-declaration step at `EnvModelU`, model half**: every kind
extends the uniform model. -/
theorem declStep_extU {J : Judgements md}
    {Ind : List (ConstantInfo md) → Nat → Env md → Prop}
    {env env₂ : Env md} {d : Declaration md}
    (hTV : ∀ v v' : Expr md, J.thmValue v v' = v')
    (u : EnvModelU V μ env) (hJ : JudgeSound J u.mp.base2) (hbits : AxiomBitsJ J env)
    (hind : ∀ {block : List (ConstantInfo md)} {nP : Nat} {envI : Env md},
      Ind block nP envI → ∃ u₂ : EnvModelU V μ envI, ModelExt u.mp u₂.mp)
    (hrun : DeclRunJ J Ind env d env₂) :
    ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨mp₂, hext⟩ := harvestDefnJ u.mp hJ hrun
    obtain ⟨type', value', hcv, -, rfl, -⟩ := hrun
    exact ⟨u.ofCons mp₂ hext hcv.1, hext⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvfr, rfl⟩ := hrun
    obtain ⟨A, mp₂, hac, hA⟩ := harvestThmJ u.mp hJ hcv hvfr
    have hext : ModelExt u.mp mp₂ := .step
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value')) (A := A)
      .refl (Option.isNone_iff_eq_none.mp hcv.1)
      (fun _ _ _ => ConsCrossAt.ofNtc (fun _ h => nomatch h))
      (fun cv₂ v₂ heq => by
        injection heq with _ hv
        subst hv
        rw [hTV]
        exact ⟨hvfr.2.2.2.2.1, hA⟩) hac
    exact ⟨u.ofCons mp₂ hext hcv.1, hext⟩
  | opaqueDecl cv value =>
    obtain ⟨mp₂, hext⟩ := harvestOpaqueJ u.mp hJ hrun
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact ⟨u.ofCons mp₂ hext hcv.1, hext⟩
  | axiomDecl cv =>
    -- the `Quot.sound` arm installs nothing
    rcases hrun with ⟨-, rfl⟩ | hR
    · exact ⟨u, .refl⟩
    obtain ⟨type', hcv, hbranch⟩ := hR
    rcases hbranch with ⟨hok, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · obtain ⟨mp₂, hext⟩ := axiomStdJ u.mp hJ hbits hcv hok
      exact ⟨u.ofCons mp₂ hext hcv.1, hext⟩
    · exact ⟨u, .refl⟩
  | basisDecl kind => exact basisStepExtU u hrun
  | quotDecl k cv =>
    cases k with
    | type => exact basisStepExtU u hrun
    | _ =>
      obtain rfl : env₂ = env := hrun
      exact ⟨u, .refl⟩
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact basisStepExtU u hrun
    · exact hind hrun

/-- **The step keeps `EnvModelTU`.** -/
theorem declStep_preservesTU {J : Judgements md}
    {Ind : List (ConstantInfo md) → Nat → Env md → Prop}
    {env env₂ : Env md} {d : Declaration md}
    (hTV : ∀ v v' : Expr md, J.thmValue v v' = v')
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hJ : JudgeSound J u.mp.base2)
    (hbits : AxiomBitsJ J env) (hE : EtaFamiliesClosed env)
    (hind : ∀ {block : List (ConstantInfo md)} {nP : Nat} {envI : Env md},
      Ind block nP envI →
        EtaFamiliesClosed envI ∧ ∃ u₂ : EnvModelU V μ envI, ModelExt u.mp u₂.mp)
    (hrun : DeclRunJ J Ind env d env₂) : EnvModelTU V μ env₂ := by
  obtain ⟨u₂, hext⟩ := declStep_extU hTV u hJ hbits (fun h' => (hind h').2) hrun
  exact ⟨⟨u₂, hT.of_ext hext⟩, declEtaStepRunJ (fun h' => (hind h').1) hE hrun⟩

/-! ## The fold -/

/-- **The fold over a package at `EnvModelU`** (`foldJ`'s restatement): a stream
of records over `J` keeps `EnvModelTU`, given the package's soundness at every
prefix model with theorem values read, its axiom bits, and the unpinned
inductive kind's step at `EnvModelU`. -/
theorem foldJU {J : Judgements md}
    {Ind : Env md → List (ConstantInfo md) → Nat → Env md → Prop}
    (hTV : ∀ v v' : Expr md, J.thmValue v v' = v')
    (hJ : ∀ {env : Env md} (mp : EnvModelM V μ env), ThmValOk mp → JudgeSound J mp.base2)
    (hbits : ∀ env : Env md, AxiomBitsJ J env)
    (hind : ∀ {env : Env md} (u : EnvModelU V μ env), ThmValOk u.mp → EtaFamiliesClosed env →
      ∀ {block : List (ConstantInfo md)} {nP : Nat} {envI : Env md},
        Ind env block nP envI →
          EtaFamiliesClosed envI ∧ ∃ u₂ : EnvModelU V μ envI, ModelExt u.mp u₂.mp)
    {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ J Ind env ds env' → EnvModelTU V μ env → EnvModelTU V μ env' := by
  intro hds
  induction hds with
  | nil => exact id
  | cons hd _ ih =>
    intro h
    obtain ⟨⟨u, hT⟩, hE⟩ := h
    exact ih (declStep_preservesTU hTV u hT (hJ u.mp hT) (hbits _) hE (hind u hT hE) hd)

/-- **The fold at the derivation package over `EnvModelU`** (`foldJU` at
`rulesJ`): what remains is the unpinned inductive kind's step. -/
theorem foldRulesU {Ind : Env md → List (ConstantInfo md) → Nat → Env md → Prop}
    (hind : ∀ {env : Env md} (u : EnvModelU V μ env), ThmValOk u.mp → EtaFamiliesClosed env →
      ∀ {block : List (ConstantInfo md)} {nP : Nat} {envI : Env md},
        Ind env block nP envI →
          EtaFamiliesClosed envI ∧ ∃ u₂ : EnvModelU V μ envI, ModelExt u.mp u₂.mp)
    {env env' : Env md} {ds : List (Declaration md)} :
    DeclsRunJ rulesJ Ind env ds env' → EnvModelTU V μ env → EnvModelTU V μ env' :=
  foldJU rulesJ_thmValue (fun mp _ => judgeSound_rulesJ_of mp) axiomBits_rulesJ hind

/-- info: 'Ix.Kernel.Model.declStep_preservesTU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms declStep_preservesTU

/-- info: 'Ix.Kernel.Model.foldJU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foldJU

/-- info: 'Ix.Kernel.Model.foldRulesU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foldRulesU

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelU.ofExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uniform.EnvModelU.ofExt

/-- info: 'Ix.Kernel.Model.EnvModelTU.toT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelTU.toT

end Ix.Kernel.Model
