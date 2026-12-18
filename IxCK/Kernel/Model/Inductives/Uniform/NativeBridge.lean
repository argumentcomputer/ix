module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecord
public import IxCK.Kernel.Model.Inductives.Uniform.DeclBlockStep
public import IxCK.Kernel.Model.Inductives.NativeAt
public import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Verify.EnvGuards
import IxCK.Kernel.Verify.Inductives.StructWF
import IxCK.Kernel.Verify.Inductives.FixInv

@[expose] public section

/-!
# Additive Native-Route Bridge to `UniformBlockRecord` and `EnvModelU`

Purely additive bridge (`IxCK/Kernel/Model/Inductives/Uniform/NativeBridge.lean`)
connecting IxCK / IxVM-A's existing 1-type native inductive route
(`DeclNativeRunJ`, `DeclNativeNoRecRunJ`, `NativeAtRunJ`, `DeclRecTwinRunJ`) to
the uniform inductive model base (`EnvModelU`, `UniformBlockRecord`, `PosTeleD`):

1. **General `EnvModelU` transport (`EnvModelU.ofModelExt`)**: any `EnvExt env₁ env₂`
   together with `ModelExt u.mp mp₂` preserves every recorded `LfpDatum` in
   `u.lfpBlocks` (`LfpClause`, `LfpStored`, and `LfpReads`), giving zero-glue
   `EnvModelU` step theorems for `DeclNativeRunJ`, `DeclNativeNoRecRunJ`,
   `NativeAtRunJ`, and `DeclRecTwinRunJ` at both `rulesJ` and `rulesJND`.
2. **Syntactic & positivity bridge (`declNativeNoRecRunJ_uniformBlockRecord`)**:
   packages any 1-type native block without a recursor (`DeclNativeNoRecRunJ`,
   including `NativeAtRunJ`) directly as a `UniformBlockRecord J env spec env₂`
   with carried `PosTeleD J` derivations (using `whnf` reflexivity at `rulesJW`
   and `rulesJNDW`) and optional `ProjTable` `TowerHead` / `TowerO5` certificates.

This lets `IxVM_A_Refinement`'s existing native-route proof files keep their
exact targets unchanged while threading `EnvModelU` / `UniformBlockRecord` across
the entire fold.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  IndCaps RecRule ProjEntry ProjTable EnvExt NativeParts InductiveShape RecFieldKind
  EtaFamiliesClosed openPisAtFvars)

universe w

/-! ## Part 1: General `EnvModelU` transport across `EnvExt` + `ModelExt` -/

section EnvModelUTransport

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- Every key present in `env₁` stays present and keeps its exact leaf valuation
along any `ModelExt mp₁ mp₂`. -/
theorem modelExt_find?_isSome_and_acval {env₁ env₂ : Env md}
    {mp₁ : EnvModelM V μ env₁} {mp₂ : EnvModelM V μ env₂}
    (hm : ModelExt mp₁ mp₂) :
    ∀ n : Key md, (env₁.find? n).isSome = true →
      (env₂.find? n).isSome = true ∧ mp₂.base2.acval n = mp₁.base2.acval n := by
  induction hm with
  | refl => intro n hn; exact ⟨hn, rfl⟩
  | @step env₂' mp₂' c₀ A mp₃ _ hfresh _ _ hac ih =>
    intro n hn
    obtain ⟨hs, ha⟩ := ih n hn
    have hne : n ≠ c₀.name := by
      intro heq
      subst heq
      rw [hfresh] at hs
      exact nomatch hs
    refine ⟨?_, ?_⟩
    · rw [Ix.Kernel.Env.find?_cons, if_neg (fun h => hne h.symm)]
      exact hs
    · rw [hac, acvalWith_ne hne, ha]
  | @swap env₂' env₃' mp₂' mp₃' _ hsome _ _ hac ih =>
    intro n hn
    obtain ⟨hs, ha⟩ := ih n hn
    exact ⟨hsome n hs, by rw [hac, ha]⟩

/-- `constsResolve` is preserved under `instantiate1` of a resolving free variable. -/
theorem expr_constsResolve_instantiate1 {env : Env md} :
    ∀ (e v : Expr md) (k : Nat),
      e.constsResolve env = true → v.constsResolve env = true →
      (e.instantiate1 v k).constsResolve env = true
  | .bvar _, v, k, _, hv => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | .sort _, _, _, _, _ => rfl
  | .fvar _ _, _, _, he, _ => he
  | .const _ _, _, _, he, _ => he
  | .lit _, _, _, he, _ => he
  | .app f a, v, k, he, hv => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨expr_constsResolve_instantiate1 f v k he.1 hv,
      expr_constsResolve_instantiate1 a v k he.2 hv⟩
  | .lam t b _, v, k, he, hv => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨expr_constsResolve_instantiate1 t v k he.1 hv,
      expr_constsResolve_instantiate1 b v (k + 1) he.2 hv⟩
  | .forallE t b _, v, k, he, hv => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨expr_constsResolve_instantiate1 t v k he.1 hv,
      expr_constsResolve_instantiate1 b v (k + 1) he.2 hv⟩
  | .letE t vl b _, v, k, he, hv => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨⟨expr_constsResolve_instantiate1 t v k he.1.1 hv,
      expr_constsResolve_instantiate1 vl v k he.1.2 hv⟩,
      expr_constsResolve_instantiate1 b v (k + 1) he.2 hv⟩
  | .proj _ _ e0, v, k, he, hv => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at he ⊢
    exact ⟨he.1, expr_constsResolve_instantiate1 e0 v k he.2 hv⟩

private theorem natLitSupported_of_envExt {env₁ env₂ : Env md}
    (hext : EnvExt env₁ env₂) (hs : Ix.Kernel.natLitSupported env₁ = true) :
    Ix.Kernel.natLitSupported env₂ = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, hZ, hS, -⟩ := Ix.Kernel.natLitSupported_inv hs
  rw [← Ix.Kernel.natLitSupported_congr (env₁ := env₁) (env₂ := env₂)
    (by rw [hN, hext.find hN]) (by rw [hZ, hext.find hZ]) (by rw [hS, hext.find hS])]
  exact hs

private theorem strLitSupported_of_envExt {env₁ env₂ : Env md}
    (hext : EnvExt env₁ env₂) (hs : Ix.Kernel.strLitSupported env₁ = true) :
    Ix.Kernel.strLitSupported env₂ = true := by
  obtain ⟨hnat, _, _, _, _, _, _, _, _, _, _, hS, hO, hL, hN, hC, hH, hF, -⟩ :=
    Ix.Kernel.strLitSupported_inv hs
  have hnat₂ := natLitSupported_of_envExt hext hnat
  unfold Ix.Kernel.strLitSupported at hs ⊢
  simp only [Bool.and_eq_true] at hs ⊢
  refine ⟨⟨⟨⟨⟨⟨⟨hnat₂, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa only [Ix.Kernel.stringTyOk, hS, hext.find hS] using hs.1.1.1.1.1.1.2
  · simpa only [Ix.Kernel.stringOfListTyOk, hO, hext.find hO] using hs.1.1.1.1.1.2
  · simpa only [Ix.Kernel.listTyOk, hL, hext.find hL] using hs.1.1.1.1.2
  · simpa only [Ix.Kernel.listNilTyOk, hN, hext.find hN] using hs.1.1.1.2
  · simpa only [Ix.Kernel.listConsTyOk, hC, hext.find hC] using hs.1.1.2
  · simpa only [Ix.Kernel.charTyOk, hH, hext.find hH] using hs.1.2
  · simpa only [Ix.Kernel.charOfNatTyOk, hF, hext.find hF] using hs.2

/-- Under `EnvExt env₁ env₂` and `ProjOkT env₂`, any key already stored in `env₁`
keeps its exact `findProj?` answer in `env₂`. -/
private theorem findProj?_eq_of_envExt {env₁ env₂ : Env md}
    (hext : EnvExt env₁ env₂) (hpok₂ : Ix.Kernel.ProjOkT env₂)
    {sn : Key md} (hsn : (env₁.find? sn).isSome = true) (i : Nat) :
    env₂.findProj? sn i = env₁.findProj? sn i := by
  cases hfp₁ : env₁.findProj? sn i with
  | some entry =>
    obtain ⟨tbl, hf₁, hi, rfl⟩ := Ix.Kernel.Env.findProj?_some hfp₁
    exact Ix.Kernel.Env.findProj?_of_table (hext.find hf₁) hi
  | none =>
    cases hfp₂ : env₂.findProj? sn i with
    | none => rfl
    | some entry =>
      exfalso
      obtain ⟨tbl, hf₂, hi, rfl⟩ := Ix.Kernel.Env.findProj?_some hfp₂
      have hname : (ConstantInfo.projInfo tbl).name = Ix.Kernel.projTableName sn :=
        eq_of_beq (by simpa using List.find?_some hf₂)
      have hst : tbl.structName = sn := Ix.Kernel.projTableName_inj hname
      have hth := hpok₂ _ _ hf₂ i hi
      obtain ⟨-, -, -, ⟨cvT, caps, hfT₂, -, -⟩, -, -⟩ := hth
      simp only [ProjTable.entry, hst] at hfT₂
      cases hsn₁ : env₁.find? sn with
      | none => rw [hsn₁] at hsn; exact nomatch hsn
      | some ci =>
        have hEq := (hext.find hsn₁).symm.trans hfT₂
        obtain rfl := Option.some.inj hEq
        have htab := hext.tables hsn₁
        rw [hf₂] at htab
        have hsome := Ix.Kernel.Env.findProj?_of_table htab.symm hi
        rw [hfp₁] at hsome
        exact nomatch hsome

/-- Every successful `denoteMeta` reading of a resolving expression transfers
unchanged across any `EnvExt` + `ModelExt`. -/
theorem denoteMeta_of_modelExt_envExt {env₁ env₂ : Env md}
    {mp₁ : EnvModelM V μ env₁} {mp₂ : EnvModelM V μ env₂}
    (hext : EnvExt env₁ env₂) (hmext : ModelExt mp₁ mp₂) (φ : LevelParam → Nat) :
    ∀ (d : Nat) (e : Expr md), e.constsResolve env₁ = true →
      ∀ {ea : AnnotTerm},
        denoteMeta mp₁.base2.acval env₁ φ d e = some ea →
        denoteMeta mp₂.base2.acval env₂ φ d e = some ea := by
  have hag : ∀ n, (env₁.find? n).isSome = true → mp₂.base2.acval n = mp₁.base2.acval n :=
    fun n hn => (modelExt_find?_isSome_and_acval hmext n hn).2
  intro d e
  induction d, e using denoteMeta.induct (env := env₁) with
  | case1 d u => intro _ ea h; rw [denoteMeta] at h ⊢; exact h
  | case2 d idx ty => intro _ ea h; rw [denoteMeta] at h ⊢; exact h
  | case3 d n us ci hf hlen =>
    intro _ ea h
    rw [denoteMeta, hf] at h
    rw [denoteMeta, hext.find hf, hag n (by rw [hf]; rfl)]
    exact h
  | case4 d n us ci hf hlen =>
    intro _ ea h
    rw [denoteMeta, hf] at h
    dsimp only at h
    rw [if_neg hlen] at h
    exact nomatch h
  | case5 d n us hf =>
    intro hres
    simp [Expr.constsResolve, hf] at hres
  | case6 d ty body m ihty ihbody =>
    intro hres ea h
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    have hcb : (body.instantiate1 (.fvar d ty)).constsResolve env₁ = true :=
      expr_constsResolve_instantiate1 body (.fvar d ty) 0 hres.2 hres.1
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv h
    rw [denoteMeta, ihty hres.1 hta, ihbody hcb hba]
    rfl
  | case7 d ty body m ihty ihbody =>
    intro hres ea h
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    have hcb : (body.instantiate1 (.fvar d ty)).constsResolve env₁ = true :=
      expr_constsResolve_instantiate1 body (.fvar d ty) 0 hres.2 hres.1
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_lam_inv h
    rw [denoteMeta, ihty hres.1 hta, ihbody hcb hba]
    rfl
  | case8 d f a ihf iha =>
    intro hres ea h
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    obtain ⟨fa, aa, hf', ha', rfl⟩ := denoteMeta_app_inv h
    rw [denoteMeta, ihf hres.1 hf', iha hres.2 ha']
    rfl
  | case9 d ty val body =>
    intro _ ea h; rw [denoteMeta] at h; exact nomatch h
  | case10 d sn i e0 ihe =>
    intro hres ea h
    simp only [Expr.constsResolve, Bool.and_eq_true] at hres
    rw [denoteMeta] at h ⊢
    cases hde : denoteMeta mp₁.base2.acval env₁ φ d e0 with
    | none => simp [hde] at h
    | some ea0 =>
      rw [hde] at h
      rw [ihe hres.2 hde]
      rw [findProj?_eq_of_envExt hext mp₂.base2.proj_ok hres.1 i]
      cases hfp : env₁.findProj? sn i with
      | none => rw [hfp] at h; exact h
      | some entry =>
        rw [hfp] at h
        simp only [bind, Option.bind] at h ⊢
        unfold projNodeAV? at h ⊢
        by_cases hle : entry.off ≤ 1
        · rw [if_pos hle] at h ⊢
          exact h
        · rw [if_neg hle] at h ⊢
          have hch := mp₁.base2.proj_ok.chain_isSome hfp hle
          cases hfc : env₁.find? (Ix.Kernel.projChainKey sn i) with
          | none => rw [hfc] at hch; exact nomatch hch
          | some ci =>
            rw [hfc] at h
            rw [hext.find hfc, hag _ (by rw [hfc]; rfl)]
            exact h
  | case11 d n hsup =>
    intro _ ea h
    obtain ⟨_, _, _, _, _, _, _, _, _, hZ, hS, -⟩ := Ix.Kernel.natLitSupported_inv hsup
    rw [denoteMeta, if_pos hsup] at h
    rw [denoteMeta, if_pos (natLitSupported_of_envExt hext hsup),
      hag Ix.Kernel.natZeroName (by rw [hZ]; rfl),
      hag Ix.Kernel.natSuccName (by rw [hS]; rfl)]
    exact h
  | case12 d n hsup =>
    intro _ ea h
    rw [denoteMeta, if_neg hsup] at h
    exact nomatch h
  | case13 d s hsup =>
    intro _ ea h
    obtain ⟨hnat, _, _, _, _, _, _, _, _, _, _, _, hO, _, hN, hC, hH, hF, -⟩ :=
      Ix.Kernel.strLitSupported_inv hsup
    obtain ⟨_, _, _, _, _, _, _, _, _, hZ, hS, -⟩ := Ix.Kernel.natLitSupported_inv hnat
    rw [denoteMeta, if_pos hsup] at h
    rw [denoteMeta, if_pos (strLitSupported_of_envExt hext hsup),
      hag Ix.Kernel.stringOfListName (by rw [hO]; rfl),
      hag Ix.Kernel.listNilName (by rw [hN]; rfl),
      hag Ix.Kernel.listConsName (by rw [hC]; rfl),
      hag Ix.Kernel.charName (by rw [hH]; rfl),
      hag Ix.Kernel.charOfNatName (by rw [hF]; rfl),
      hag Ix.Kernel.natZeroName (by rw [hZ]; rfl),
      hag Ix.Kernel.natSuccName (by rw [hS]; rfl)]
    have hlpN : levelParamsAt env₂ Ix.Kernel.listNilName =
        levelParamsAt env₁ Ix.Kernel.listNilName := by
      simp only [levelParamsAt, hN, hext.find hN]
    have hlpC : levelParamsAt env₂ Ix.Kernel.listConsName =
        levelParamsAt env₁ Ix.Kernel.listConsName := by
      simp only [levelParamsAt, hC, hext.find hC]
    rw [hlpN, hlpC]
    exact h
  | case14 d s hsup =>
    intro _ ea h
    rw [denoteMeta, if_neg hsup] at h
    exact nomatch h
  | case15 d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    intro _ ea h
    cases e with
    | bvar _ => simp [denoteMeta] at h
    | sort _ => exact (h1 _ rfl).elim
    | fvar _ _ => exact (h2 _ _ rfl).elim
    | const _ _ => exact (h3 _ _ rfl).elim
    | forallE _ _ _ => exact (h4 _ _ _ rfl).elim
    | lam _ _ _ => exact (h5 _ _ _ rfl).elim
    | app _ _ => exact (h6 _ _ rfl).elim
    | letE _ _ _ _ => exact (h7 _ _ _ _ rfl).elim
    | proj _ _ _ => exact (h8 _ _ _ rfl).elim
    | lit l =>
      cases l with
      | natVal _ => exact (h9 _ rfl).elim
      | strVal _ => exact (h10 _ rfl).elim

/-- **General `EnvModelU` transport**: any `EnvExt` + `ModelExt` step lifts
`EnvModelU V μ env₁` to `EnvModelU V μ env₂` preserving `lfpBlocks` verbatim. -/
def EnvModelU.ofModelExt {env₁ env₂ : Env md} (u : EnvModelU V μ env₁)
    (mp₂ : EnvModelM V μ env₂) (hext : EnvExt env₁ env₂) (hmext : ModelExt u.mp mp₂) :
    EnvModelU V μ env₂ :=
  u.transport mp₂
    (fun _ _ hf _ => hext.find hf)
    (fun n _ hf _ => (modelExt_find?_isSome_and_acval hmext n (by rw [hf]; rfl)).2)
    (fun _ cv _ hf ψ _ hta =>
      denoteMeta_of_modelExt_envExt hext hmext ψ 0 cv.type
        (u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1 hta)

@[simp] theorem EnvModelU.ofModelExt_mp {env₁ env₂ : Env md} (u : EnvModelU V μ env₁)
    (mp₂ : EnvModelM V μ env₂) (hext : EnvExt env₁ env₂) (hmext : ModelExt u.mp mp₂) :
    (u.ofModelExt mp₂ hext hmext).mp = mp₂ := rfl

@[simp] theorem EnvModelU.ofModelExt_lfpBlocks {env₁ env₂ : Env md} (u : EnvModelU V μ env₁)
    (mp₂ : EnvModelM V μ env₂) (hext : EnvExt env₁ env₂) (hmext : ModelExt u.mp mp₂) :
    (u.ofModelExt mp₂ hext hmext).lfpBlocks = u.lfpBlocks := rfl

/-! ### Native-route & twin-recursor `EnvModelU` step corollaries (`rulesJ` and `rulesJND`) -/

/-- Native block step (`DeclNativeRunJ` at `rulesJ`) preserving `EnvModelU`,
`ModelExt`, `EtaFamiliesClosed`, and `ThmValOk`. -/
theorem declNativeRunJ_envModelU_rulesJ {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : NativeParts md}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (hdp : Ix.Kernel.nativeParts? nP block = some p₀)
    (h : DeclNativeRunJ rulesJ env p₀ env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks := by
  obtain ⟨hE₂, mp₂, hmext⟩ := nativeStep_rulesJ u.mp hT hE hdp h
  exact ⟨hE₂, u.ofModelExt mp₂ (declNativeRunJ_envExt h) hmext, hmext, hT.of_ext hmext, rfl⟩

/-- Native block step (`DeclNativeRunJ` at `rulesJND`) preserving `EnvModelU`. -/
theorem declNativeRunJ_envModelU_rulesJND {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : NativeParts md}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (hdp : Ix.Kernel.nativeParts? nP block = some p₀)
    (h : DeclNativeRunJ rulesJND env p₀ env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks :=
  declNativeRunJ_envModelU_rulesJ u hT hE hdp (h.mapJ rulesJND_to_rulesJ)

/-- Recursor-less native block step (`DeclNativeNoRecRunJ` at `rulesJ`) preserving `EnvModelU`. -/
theorem declNativeNoRecRunJ_envModelU_rulesJ {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : NativeParts md}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (hdp : nativePartsNoRec? nP block = some p₀)
    (h : DeclNativeNoRecRunJ rulesJ env p₀ env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks := by
  obtain ⟨hE₂, mp₂, hmext⟩ := nativeNoRecStep_rulesJ u.mp hT hE hdp h
  exact ⟨hE₂, u.ofModelExt mp₂ (declNativeNoRecRunJ_envExt h) hmext, hmext, hT.of_ext hmext, rfl⟩

/-- Recursor-less native block step (`DeclNativeNoRecRunJ` at `rulesJND`) preserving `EnvModelU`. -/
theorem declNativeNoRecRunJ_envModelU_rulesJND {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : NativeParts md}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (hdp : nativePartsNoRec? nP block = some p₀)
    (h : DeclNativeNoRecRunJ rulesJND env p₀ env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks :=
  declNativeNoRecRunJ_envModelU_rulesJ u hT hE hdp (h.mapJ rulesJND_to_rulesJ)

/-- Index-counted native block step (`NativeAtRunJ` at `rulesJ`) preserving `EnvModelU`. -/
theorem nativeAtRunJ_envModelU_rulesJ {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : NativeAtRunJ rulesJ env block nP env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks := by
  obtain ⟨hE₂, mp₂, hmext⟩ := nativeAtStep_rulesJ u.mp hT hE h
  exact ⟨hE₂, u.ofModelExt mp₂ (nativeAtRunJ_envExt h) hmext, hmext, hT.of_ext hmext, rfl⟩

/-- Index-counted native block step (`NativeAtRunJ` at `rulesJND`) preserving `EnvModelU`. -/
theorem nativeAtRunJ_envModelU_rulesJND {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : NativeAtRunJ rulesJND env block nP env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks := by
  obtain ⟨nIdx, p₀, hdp, hN⟩ := h
  exact nativeAtRunJ_envModelU_rulesJ u hT hE ⟨nIdx, p₀, hdp, hN.mapJ rulesJND_to_rulesJ⟩

/-- Twin recursor step (`DeclRecTwinRunJ` at `rulesJ`) preserving `EnvModelU`. -/
theorem declRecTwinRunJ_envModelU_rulesJ {env env₂ : Env md}
    {block : List (ConstantInfo md)}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : DeclRecTwinRunJ rulesJ env block env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks := by
  obtain ⟨hE₂, mp₂, hmext⟩ := twinStep_rulesJ u.mp hE h
  exact ⟨hE₂, u.ofModelExt mp₂ (declRecTwinRunJ_envExt h) hmext, hmext, hT.of_ext hmext, rfl⟩

/-- Twin recursor step (`DeclRecTwinRunJ` at `rulesJND`) preserving `EnvModelU`. -/
theorem declRecTwinRunJ_envModelU_rulesJND {env env₂ : Env md}
    {block : List (ConstantInfo md)}
    (u : EnvModelU V μ env) (hT : ThmValOk u.mp) (hE : EtaFamiliesClosed env)
    (h : DeclRecTwinRunJ rulesJND env block env₂) :
    EtaFamiliesClosed env₂ ∧
    ∃ u₂ : EnvModelU V μ env₂,
      ModelExt u.mp u₂.mp ∧ ThmValOk u₂.mp ∧ u₂.lfpBlocks = u.lfpBlocks :=
  declRecTwinRunJ_envModelU_rulesJ u hT hE (h.mapJ rulesJND_to_rulesJ)

end EnvModelUTransport

/-! ## Part 2: Syntactic & positivity bridge (`DeclNativeNoRecRunJ → UniformBlockRecord`) -/

section NativeAsUniformRecord

/-- Shift every free-variable index `≥ cut` up by `1` (making room for member `0`'s
hole at index `cut = nP`), leaving parameter fvars `< cut` untouched. -/
def shiftFvar (cut : Nat) : Expr md → Expr md
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .fvar idx ty => .fvar (if cut ≤ idx then idx + 1 else idx) (shiftFvar cut ty)
  | .const n us => .const n us
  | .app f a => .app (shiftFvar cut f) (shiftFvar cut a)
  | .lam ty b m => .lam (shiftFvar cut ty) (shiftFvar cut b) m
  | .forallE ty b m => .forallE (shiftFvar cut ty) (shiftFvar cut b) m
  | .letE ty v b m => .letE (shiftFvar cut ty) (shiftFvar cut v) (shiftFvar cut b) m
  | .proj s i e => .proj s i (shiftFvar cut e)
  | .lit l => .lit l

/-- Replace exact occurrences of `pat` (the family head applied to its opened
parameters `T.{lps} p₀ ... p_{nP-1}`) with `rep` (the member hole `.fvar nP _`). -/
def replaceHead (pat rep : Expr md) : Expr md → Expr md
  | .bvar i => if (Expr.bvar i : Expr md) == pat then rep else .bvar i
  | .sort u => if (Expr.sort u : Expr md) == pat then rep else .sort u
  | .fvar idx ty =>
    if (Expr.fvar idx ty : Expr md) == pat then rep else .fvar idx (replaceHead pat rep ty)
  | .const n us => if (Expr.const n us : Expr md) == pat then rep else .const n us
  | .app f a =>
    if (Expr.app f a : Expr md) == pat then rep
    else .app (replaceHead pat rep f) (replaceHead pat rep a)
  | .lam ty b m =>
    if (Expr.lam ty b m : Expr md) == pat then rep
    else .lam (replaceHead pat rep ty) (replaceHead pat rep b) m
  | .forallE ty b m =>
    if (Expr.forallE ty b m : Expr md) == pat then rep
    else .forallE (replaceHead pat rep ty) (replaceHead pat rep b) m
  | .letE ty v b m =>
    if (Expr.letE ty v b m : Expr md) == pat then rep
    else .letE (replaceHead pat rep ty) (replaceHead pat rep v) (replaceHead pat rep b) m
  | .proj s i sub =>
    if (Expr.proj s i sub : Expr md) == pat then rep
    else .proj s i (replaceHead pat rep sub)
  | .lit l => if (Expr.lit l : Expr md) == pat then rep else .lit l

theorem replaceHead_self (pat rep : Expr md) : replaceHead pat rep pat = rep := by
  cases pat <;> simp [replaceHead]

theorem shiftFvar_instantiate1 (cut : Nat) :
    ∀ (e v : Expr md) (k : Nat),
      shiftFvar cut (e.instantiate1 v k) = (shiftFvar cut e).instantiate1 (shiftFvar cut v) k
  | .bvar i, v, k => by
    simp only [shiftFvar, Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .sort _, _, _ => rfl
  | .fvar _ _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .lit _, _, _ => rfl
  | .app f a, v, k => by
    simp only [Expr.instantiate1, shiftFvar, shiftFvar_instantiate1 cut f v k,
      shiftFvar_instantiate1 cut a v k]
  | .lam t b _, v, k => by
    simp only [Expr.instantiate1, shiftFvar, shiftFvar_instantiate1 cut t v k,
      shiftFvar_instantiate1 cut b v (k + 1)]
  | .forallE t b _, v, k => by
    simp only [Expr.instantiate1, shiftFvar, shiftFvar_instantiate1 cut t v k,
      shiftFvar_instantiate1 cut b v (k + 1)]
  | .letE t vl b _, v, k => by
    simp only [Expr.instantiate1, shiftFvar, shiftFvar_instantiate1 cut t v k,
      shiftFvar_instantiate1 cut vl v k, shiftFvar_instantiate1 cut b v (k + 1)]
  | .proj _ _ e0, v, k => by
    simp only [Expr.instantiate1, shiftFvar, shiftFvar_instantiate1 cut e0 v k]

theorem shiftFvar_mkAppN (cut : Nat) (f : Expr md) :
    ∀ (args : List (Expr md)),
      shiftFvar cut (Expr.mkAppN f args) = Expr.mkAppN (shiftFvar cut f) (args.map (shiftFvar cut))
  | [] => rfl
  | a :: as => by
    simp only [Expr.mkAppN, List.map_cons]
    exact shiftFvar_mkAppN cut (.app f a) as

theorem shiftFvar_noHole (cut : Nat) :
    ∀ (e : Expr md), exprNoFvarIn cut (cut + 1) (shiftFvar cut e) = true
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .fvar idx _ => by
    simp only [shiftFvar, exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    split <;> omega
  | .app f a => by
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨shiftFvar_noHole cut f, shiftFvar_noHole cut a⟩
  | .lam t b _ => by
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨shiftFvar_noHole cut t, shiftFvar_noHole cut b⟩
  | .forallE t b _ => by
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨shiftFvar_noHole cut t, shiftFvar_noHole cut b⟩
  | .letE t v b _ => by
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨⟨shiftFvar_noHole cut t, shiftFvar_noHole cut v⟩, shiftFvar_noHole cut b⟩
  | .proj _ _ e0 => shiftFvar_noHole cut e0

theorem shiftFvar_constsResolveShallow (cut : Nat) (env : Env md) :
    ∀ (e : Expr md),
      (shiftFvar cut e).constsResolveShallow env = e.constsResolveShallow env
  | .bvar _ => rfl
  | .sort _ => rfl
  | .fvar _ _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .app f a => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, shiftFvar]
    rw [← Expr.constsResolveShallow, ← Expr.constsResolveShallow,
      shiftFvar_constsResolveShallow cut env f, shiftFvar_constsResolveShallow cut env a]; rfl
  | .lam t b _ => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, shiftFvar]
    rw [← Expr.constsResolveShallow, ← Expr.constsResolveShallow,
      shiftFvar_constsResolveShallow cut env t, shiftFvar_constsResolveShallow cut env b]; rfl
  | .forallE t b _ => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, shiftFvar]
    rw [← Expr.constsResolveShallow, ← Expr.constsResolveShallow,
      shiftFvar_constsResolveShallow cut env t, shiftFvar_constsResolveShallow cut env b]; rfl
  | .letE t v b _ => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, shiftFvar]
    rw [← Expr.constsResolveShallow, ← Expr.constsResolveShallow, ← Expr.constsResolveShallow,
      shiftFvar_constsResolveShallow cut env t, shiftFvar_constsResolveShallow cut env v,
      shiftFvar_constsResolveShallow cut env b]; rfl
  | .proj _ _ e0 => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, shiftFvar]
    rw [← Expr.constsResolveShallow, shiftFvar_constsResolveShallow cut env e0]; rfl

theorem shiftFvar_looseBVarsBounded (cut : Nat) :
    ∀ (e : Expr md) (k : Nat),
      (shiftFvar cut e).looseBVarsBounded k = e.looseBVarsBounded k
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .fvar _ _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .app f a, k => by
    simp only [shiftFvar, Expr.looseBVarsBounded, shiftFvar_looseBVarsBounded cut f k,
      shiftFvar_looseBVarsBounded cut a k]
  | .lam t b _, k => by
    simp only [shiftFvar, Expr.looseBVarsBounded, shiftFvar_looseBVarsBounded cut t k,
      shiftFvar_looseBVarsBounded cut b (k + 1)]
  | .forallE t b _, k => by
    simp only [shiftFvar, Expr.looseBVarsBounded, shiftFvar_looseBVarsBounded cut t k,
      shiftFvar_looseBVarsBounded cut b (k + 1)]
  | .letE t v b _, k => by
    simp only [shiftFvar, Expr.looseBVarsBounded, shiftFvar_looseBVarsBounded cut t k,
      shiftFvar_looseBVarsBounded cut v k, shiftFvar_looseBVarsBounded cut b (k + 1)]
  | .proj _ _ e0, k => shiftFvar_looseBVarsBounded cut e0 k

theorem shiftFvar_noFvarIn_of_not_mentionsFvar {cut q : Nat} (hq : cut ≤ q) :
    ∀ (e : Expr md),
      e.mentionsFvar q = false → exprNoFvarIn (q + 1) (q + 2) (shiftFvar cut e) = true
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .fvar idx ty, hm => by
    rw [Ix.Kernel.Expr.mentionsFvar_fvar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
    simp only [shiftFvar, exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    split <;> omega
  | .app f a, hm => by
    rw [Ix.Kernel.Expr.mentionsFvar_app, Bool.or_eq_false_iff] at hm
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨shiftFvar_noFvarIn_of_not_mentionsFvar hq f hm.1,
      shiftFvar_noFvarIn_of_not_mentionsFvar hq a hm.2⟩
  | .lam t b _, hm => by
    rw [Ix.Kernel.Expr.mentionsFvar_lam, Bool.or_eq_false_iff] at hm
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨shiftFvar_noFvarIn_of_not_mentionsFvar hq t hm.1,
      shiftFvar_noFvarIn_of_not_mentionsFvar hq b hm.2⟩
  | .forallE t b _, hm => by
    rw [Ix.Kernel.Expr.mentionsFvar_forallE, Bool.or_eq_false_iff] at hm
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨shiftFvar_noFvarIn_of_not_mentionsFvar hq t hm.1,
      shiftFvar_noFvarIn_of_not_mentionsFvar hq b hm.2⟩
  | .letE t v b _, hm => by
    rw [Ix.Kernel.Expr.mentionsFvar_letE, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hm
    simp only [shiftFvar, exprNoFvarIn, Bool.and_eq_true]
    exact ⟨⟨shiftFvar_noFvarIn_of_not_mentionsFvar hq t hm.1.1,
      shiftFvar_noFvarIn_of_not_mentionsFvar hq v hm.1.2⟩,
      shiftFvar_noFvarIn_of_not_mentionsFvar hq b hm.2⟩
  | .proj _ _ e0, hm => by
    rw [Ix.Kernel.Expr.mentionsFvar_proj] at hm
    exact shiftFvar_noFvarIn_of_not_mentionsFvar hq e0 hm

theorem shiftFvar_eq_self_of_lt {cut : Nat} :
    ∀ (e : Expr md), (∀ l ∈ e.fvarLeaves, l.1 < cut) → shiftFvar cut e = e
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .fvar idx ty, hl => by
    have h0 : idx < cut := hl (idx, ty) (by simp [Expr.fvarLeaves])
    have hty : ∀ l ∈ ty.fvarLeaves, l.1 < cut := fun l h => hl l (by simp [Expr.fvarLeaves, h])
    simp only [shiftFvar, show ¬ cut ≤ idx by omega, ↓reduceIte,
      shiftFvar_eq_self_of_lt ty hty]
  | .app f a, hl => by
    simp only [shiftFvar,
      shiftFvar_eq_self_of_lt f (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      shiftFvar_eq_self_of_lt a (fun l h => hl l (by simp [Expr.fvarLeaves, h]))]
  | .lam t b _, hl => by
    simp only [shiftFvar,
      shiftFvar_eq_self_of_lt t (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      shiftFvar_eq_self_of_lt b (fun l h => hl l (by simp [Expr.fvarLeaves, h]))]
  | .forallE t b _, hl => by
    simp only [shiftFvar,
      shiftFvar_eq_self_of_lt t (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      shiftFvar_eq_self_of_lt b (fun l h => hl l (by simp [Expr.fvarLeaves, h]))]
  | .letE t v b _, hl => by
    simp only [shiftFvar,
      shiftFvar_eq_self_of_lt t (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      shiftFvar_eq_self_of_lt v (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      shiftFvar_eq_self_of_lt b (fun l h => hl l (by simp [Expr.fvarLeaves, h]))]
  | .proj _ _ e0, hl => by
    simp only [shiftFvar, shiftFvar_eq_self_of_lt e0 (fun l h => hl l (by simp [Expr.fvarLeaves, h]))]

/-- Shallow constant resolution before `T` is introduced implies `exprMemberFree [T]`. -/
theorem exprMemberFree_of_constsResolveShallow {env : Env md} {T : Key md}
    (hfresh : env.find? T = none) :
    ∀ (e : Expr md), e.constsResolveShallow env = true → exprMemberFree [T] e = true
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .fvar _ _, _ => rfl
  | .lit _, _ => rfl
  | .const n _, hres => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve] at hres
    have hne : n ≠ T := fun heq => by subst heq; rw [hfresh] at hres; exact nomatch hres
    simp only [exprMemberFree, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.not_eq_true', beq_eq_false_iff_ne]
    exact hne
  | .app f a, hres => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_constsResolveShallow hfresh f hres.1,
      exprMemberFree_of_constsResolveShallow hfresh a hres.2⟩
  | .lam t b _, hres => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_constsResolveShallow hfresh t hres.1,
      exprMemberFree_of_constsResolveShallow hfresh b hres.2⟩
  | .forallE t b _, hres => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_constsResolveShallow hfresh t hres.1,
      exprMemberFree_of_constsResolveShallow hfresh b hres.2⟩
  | .letE t v b _, hres => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨⟨exprMemberFree_of_constsResolveShallow hfresh t hres.1.1,
      exprMemberFree_of_constsResolveShallow hfresh v hres.1.2⟩,
      exprMemberFree_of_constsResolveShallow hfresh b hres.2⟩
  | .proj sn _ e0, hres => by
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    have hne : sn ≠ T := fun heq => by subst heq; rw [hfresh] at hres; exact nomatch hres.1
    simp only [exprMemberFree, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨hne, exprMemberFree_of_constsResolveShallow hfresh e0 hres.2⟩

theorem constsResolveShallow_mkAppN {env : Env md} (f : Expr md) :
    ∀ (args : List (Expr md)),
      (Expr.mkAppN f args).constsResolveShallow env =
        (f.constsResolveShallow env && args.all (Expr.constsResolveShallow env))
  | [] => by simp [Expr.mkAppN]
  | a :: as => by
    simp only [Expr.mkAppN, List.all_cons]
    rw [constsResolveShallow_mkAppN (.app f a) as]
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, Bool.and_assoc]

theorem replaceHead_constsResolveShallow {env : Env md} {pat rep : Expr md}
    (hpat : pat.constsResolveShallow env = false) :
    ∀ (e : Expr md), e.constsResolveShallow env = true →
      (replaceHead pat rep e).constsResolveShallow env = true
  | e, hres => by
    have hne : (e == pat) = false := by
      cases heq : (e == pat)
      · rfl
      · have h := eq_of_beq heq
        rw [h, hpat] at hres
        exact nomatch hres
    cases e with
    | bvar _ | sort _ | const _ _ | lit _ =>
      rw [replaceHead, if_neg (by simp [hne])]; exact hres
    | fvar idx ty =>
      rw [replaceHead, if_neg (by simp [hne])]; rfl
    | app f a =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres ⊢
      exact ⟨replaceHead_constsResolveShallow hpat f hres.1,
        replaceHead_constsResolveShallow hpat a hres.2⟩
    | lam t b m =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres ⊢
      exact ⟨replaceHead_constsResolveShallow hpat t hres.1,
        replaceHead_constsResolveShallow hpat b hres.2⟩
    | forallE t b m =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres ⊢
      exact ⟨replaceHead_constsResolveShallow hpat t hres.1,
        replaceHead_constsResolveShallow hpat b hres.2⟩
    | letE t v b m =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres ⊢
      exact ⟨⟨replaceHead_constsResolveShallow hpat t hres.1.1,
        replaceHead_constsResolveShallow hpat v hres.1.2⟩,
        replaceHead_constsResolveShallow hpat b hres.2⟩
    | proj sn i e0 =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres ⊢
      exact ⟨hres.1, replaceHead_constsResolveShallow hpat e0 hres.2⟩

theorem replaceHead_noFvarIn {env : Env md} {pat rep : Expr md} {lo hi : Nat}
    (hpat : pat.constsResolveShallow env = false) :
    ∀ (e : Expr md), e.constsResolveShallow env = true → exprNoFvarIn lo hi e = true →
      exprNoFvarIn lo hi (replaceHead pat rep e) = true
  | e, hres, hnf => by
    have hne : (e == pat) = false := by
      cases heq : (e == pat)
      · rfl
      · have h := eq_of_beq heq
        rw [h, hpat] at hres
        exact nomatch hres
    cases e with
    | bvar _ | sort _ | const _ _ | lit _ | fvar _ _ =>
      rw [replaceHead, if_neg (by simp [hne])]; exact hnf
    | app f a =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres
      simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
      exact ⟨replaceHead_noFvarIn hpat f hres.1 hnf.1,
        replaceHead_noFvarIn hpat a hres.2 hnf.2⟩
    | lam t b m =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres
      simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
      exact ⟨replaceHead_noFvarIn hpat t hres.1 hnf.1,
        replaceHead_noFvarIn hpat b hres.2 hnf.2⟩
    | forallE t b m =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres
      simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
      exact ⟨replaceHead_noFvarIn hpat t hres.1 hnf.1,
        replaceHead_noFvarIn hpat b hres.2 hnf.2⟩
    | letE t v b m =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres
      simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
      exact ⟨⟨replaceHead_noFvarIn hpat t hres.1.1 hnf.1.1,
        replaceHead_noFvarIn hpat v hres.1.2 hnf.1.2⟩,
        replaceHead_noFvarIn hpat b hres.2 hnf.2⟩
    | proj sn i e0 =>
      rw [replaceHead, if_neg (by simp [hne])]
      simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
        Bool.and_eq_true] at hres
      exact replaceHead_noFvarIn hpat e0 hres.2 hnf

theorem replaceHead_noFvarIn_of_rep {pat rep : Expr md} {lo hi : Nat}
    (hrep : exprNoFvarIn lo hi rep = true) :
    ∀ (e : Expr md), exprNoFvarIn lo hi e = true →
      exprNoFvarIn lo hi (replaceHead pat rep e) = true
  | e, hnf => by
    by_cases heq : (e == pat) = true
    · rw [eq_of_beq heq, replaceHead_self]; exact hrep
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ | fvar _ _ =>
        rw [replaceHead, if_neg heq]; exact hnf
      | app f a =>
        rw [replaceHead, if_neg heq]
        simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
        exact ⟨replaceHead_noFvarIn_of_rep hrep f hnf.1,
          replaceHead_noFvarIn_of_rep hrep a hnf.2⟩
      | lam t b m =>
        rw [replaceHead, if_neg heq]
        simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
        exact ⟨replaceHead_noFvarIn_of_rep hrep t hnf.1,
          replaceHead_noFvarIn_of_rep hrep b hnf.2⟩
      | forallE t b m =>
        rw [replaceHead, if_neg heq]
        simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
        exact ⟨replaceHead_noFvarIn_of_rep hrep t hnf.1,
          replaceHead_noFvarIn_of_rep hrep b hnf.2⟩
      | letE t v b m =>
        rw [replaceHead, if_neg heq]
        simp only [exprNoFvarIn, Bool.and_eq_true] at hnf ⊢
        exact ⟨⟨replaceHead_noFvarIn_of_rep hrep t hnf.1.1,
          replaceHead_noFvarIn_of_rep hrep v hnf.1.2⟩,
          replaceHead_noFvarIn_of_rep hrep b hnf.2⟩
      | proj sn i e0 =>
        rw [replaceHead, if_neg heq]
        exact replaceHead_noFvarIn_of_rep hrep e0 hnf

private theorem expr_looseBVarsBounded_mono :
    ∀ (e : Expr md) {k₁ k₂ : Nat}, k₁ ≤ k₂ →
      e.looseBVarsBounded k₁ = true → e.looseBVarsBounded k₂ = true
  | .bvar i, _, _, hle, hb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb ⊢; omega
  | .sort _, _, _, _, _ => rfl
  | .fvar _ _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _ => rfl
  | .lit _, _, _, _, _ => rfl
  | .app f a, _, _, hle, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨expr_looseBVarsBounded_mono f hle hb.1, expr_looseBVarsBounded_mono a hle hb.2⟩
  | .lam t b _, _, _, hle, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨expr_looseBVarsBounded_mono t hle hb.1, expr_looseBVarsBounded_mono b (by omega) hb.2⟩
  | .forallE t b _, _, _, hle, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨expr_looseBVarsBounded_mono t hle hb.1, expr_looseBVarsBounded_mono b (by omega) hb.2⟩
  | .letE t v b _, _, _, hle, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨⟨expr_looseBVarsBounded_mono t hle hb.1.1, expr_looseBVarsBounded_mono v hle hb.1.2⟩,
      expr_looseBVarsBounded_mono b (by omega) hb.2⟩
  | .proj _ _ e0, _, _, hle, hb => expr_looseBVarsBounded_mono e0 hle hb

private theorem expr_instantiate1_eq_self_of_bounded :
    ∀ (e v : Expr md) (k : Nat),
      e.looseBVarsBounded k = true → e.instantiate1 v k = e
  | .bvar i, v, k, hb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.instantiate1, show ¬ i = k by omega, ↓reduceIte, show ¬ k < i by omega]
  | .sort _, _, _, _ => rfl
  | .fvar _ _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .lit _, _, _, _ => rfl
  | .app f a, v, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1, expr_instantiate1_eq_self_of_bounded f v k hb.1,
      expr_instantiate1_eq_self_of_bounded a v k hb.2]
  | .lam t b _, v, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1, expr_instantiate1_eq_self_of_bounded t v k hb.1,
      expr_instantiate1_eq_self_of_bounded b v (k + 1) hb.2]
  | .forallE t b _, v, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1, expr_instantiate1_eq_self_of_bounded t v k hb.1,
      expr_instantiate1_eq_self_of_bounded b v (k + 1) hb.2]
  | .letE t vl b _, v, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1, expr_instantiate1_eq_self_of_bounded t v k hb.1.1,
      expr_instantiate1_eq_self_of_bounded vl v k hb.1.2,
      expr_instantiate1_eq_self_of_bounded b v (k + 1) hb.2]
  | .proj _ _ e0, v, k, hb => by
    simp only [Expr.instantiate1, expr_instantiate1_eq_self_of_bounded e0 v k hb]

theorem replaceHead_looseBVarsBounded {pat rep : Expr md}
    (hrep : rep.looseBVarsBounded 0 = true) :
    ∀ (e : Expr md) (k : Nat),
      e.looseBVarsBounded k = true → (replaceHead pat rep e).looseBVarsBounded k = true
  | e, k, hb => by
    by_cases heq : (e == pat) = true
    · rw [eq_of_beq heq, replaceHead_self]
      exact expr_looseBVarsBounded_mono rep (Nat.zero_le k) hrep
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ | fvar _ _ =>
        rw [replaceHead, if_neg heq]; exact hb
      | app f a =>
        rw [replaceHead, if_neg heq]
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
        exact ⟨replaceHead_looseBVarsBounded hrep f k hb.1,
          replaceHead_looseBVarsBounded hrep a k hb.2⟩
      | lam t b m =>
        rw [replaceHead, if_neg heq]
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
        exact ⟨replaceHead_looseBVarsBounded hrep t k hb.1,
          replaceHead_looseBVarsBounded hrep b (k + 1) hb.2⟩
      | forallE t b m =>
        rw [replaceHead, if_neg heq]
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
        exact ⟨replaceHead_looseBVarsBounded hrep t k hb.1,
          replaceHead_looseBVarsBounded hrep b (k + 1) hb.2⟩
      | letE t v b m =>
        rw [replaceHead, if_neg heq]
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
        exact ⟨⟨replaceHead_looseBVarsBounded hrep t k hb.1.1,
          replaceHead_looseBVarsBounded hrep v k hb.1.2⟩,
          replaceHead_looseBVarsBounded hrep b (k + 1) hb.2⟩
      | proj sn i e0 =>
        rw [replaceHead, if_neg heq]
        exact replaceHead_looseBVarsBounded hrep e0 k hb

/-- If `e` has loose bvars `< k + 1` and instantiating `bvar k` with `.fvar idx ty`
leaves no `.fvar idx _` outside annotations, then `e` already has loose bvars `< k`. -/
private theorem expr_looseBVarsBounded_of_instantiate1_noFvarIn {idx : Nat} {ty : Expr md} :
    ∀ (e : Expr md) (k : Nat),
      e.looseBVarsBounded (k + 1) = true →
      exprNoFvarIn idx (idx + 1) (e.instantiate1 (.fvar idx ty) k) = true →
      e.looseBVarsBounded k = true
  | .bvar i, k, hb, hnf => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb ⊢
    by_cases hik : i = k
    · subst hik
      simp [Expr.instantiate1, exprNoFvarIn] at hnf
    · omega
  | .sort _, _, _, _ => rfl
  | .fvar _ _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .lit _, _, _, _ => rfl
  | .app f a, k, hb, hnf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at hnf
    exact ⟨expr_looseBVarsBounded_of_instantiate1_noFvarIn f k hb.1 hnf.1,
      expr_looseBVarsBounded_of_instantiate1_noFvarIn a k hb.2 hnf.2⟩
  | .lam t b _, k, hb, hnf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at hnf
    exact ⟨expr_looseBVarsBounded_of_instantiate1_noFvarIn t k hb.1 hnf.1,
      expr_looseBVarsBounded_of_instantiate1_noFvarIn b (k + 1) hb.2 hnf.2⟩
  | .forallE t b _, k, hb, hnf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at hnf
    exact ⟨expr_looseBVarsBounded_of_instantiate1_noFvarIn t k hb.1 hnf.1,
      expr_looseBVarsBounded_of_instantiate1_noFvarIn b (k + 1) hb.2 hnf.2⟩
  | .letE t v b _, k, hb, hnf => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    simp only [Expr.instantiate1, exprNoFvarIn, Bool.and_eq_true] at hnf
    exact ⟨⟨expr_looseBVarsBounded_of_instantiate1_noFvarIn t k hb.1.1 hnf.1.1,
      expr_looseBVarsBounded_of_instantiate1_noFvarIn v k hb.1.2 hnf.1.2⟩,
      expr_looseBVarsBounded_of_instantiate1_noFvarIn b (k + 1) hb.2 hnf.2⟩
  | .proj _ _ e0, k, hb, hnf =>
    expr_looseBVarsBounded_of_instantiate1_noFvarIn e0 k hb hnf

theorem replaceHead_instantiate1 {pat rep : Expr md} {idx : Nat} {ty : Expr md}
    (hpatB : pat.looseBVarsBounded 0 = true)
    (hrepB : rep.looseBVarsBounded 0 = true)
    (hpatNo : exprNoFvarIn idx (idx + 1) pat = true) :
    ∀ (e : Expr md) (k : Nat),
      e.looseBVarsBounded (k + 1) = true →
      replaceHead pat rep (e.instantiate1 (.fvar idx ty) k) =
        (replaceHead pat rep e).instantiate1 (replaceHead pat rep (.fvar idx ty)) k
  | e, k, hb => by
    by_cases heq : (e == pat) = true
    · have h1 := eq_of_beq heq
      subst h1
      rw [expr_instantiate1_eq_self_of_bounded e _ k
          (expr_looseBVarsBounded_mono e (Nat.zero_le k) hpatB),
        replaceHead_self,
        expr_instantiate1_eq_self_of_bounded rep _ k
          (expr_looseBVarsBounded_mono rep (Nat.zero_le k) hrepB)]
    · have heqf : (e == pat) = false := Bool.eq_false_iff.mpr heq
      have hne' : (e.instantiate1 (.fvar idx ty) k == pat) = false := by
        cases h2 : (e.instantiate1 (.fvar idx ty) k == pat)
        · rfl
        · exfalso
          have h2' := eq_of_beq h2
          have hbk : e.looseBVarsBounded k = true :=
            expr_looseBVarsBounded_of_instantiate1_noFvarIn e k hb (h2' ▸ hpatNo)
          rw [expr_instantiate1_eq_self_of_bounded e _ k hbk] at h2'
          exact heq (by rw [h2']; exact beq_self_eq_true pat)
      cases e with
      | bvar i =>
        rw [replaceHead, if_neg heq]
        simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
        by_cases hik : i = k
        · subst hik
          simp [Expr.instantiate1]
        · have hlt : ¬ k < i := by omega
          simp only [Expr.instantiate1, hik, ↓reduceIte, hlt]
          rw [replaceHead, if_neg heq]
      | sort _ | const _ _ | lit _ =>
        simp only [Expr.instantiate1, replaceHead, heqf, Bool.false_eq_true, ↓reduceIte]
      | fvar _ _ =>
        simp only [Expr.instantiate1, replaceHead, heqf, Bool.false_eq_true, ↓reduceIte]
      | app f a =>
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
        simp only [Expr.instantiate1] at hne' ⊢
        simp only [replaceHead, hne', heqf, Bool.false_eq_true, ↓reduceIte, Expr.instantiate1]
        rw [replaceHead_instantiate1 hpatB hrepB hpatNo f k hb.1,
          replaceHead_instantiate1 hpatB hrepB hpatNo a k hb.2]
        simp only [replaceHead]
      | lam t b m =>
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
        simp only [Expr.instantiate1] at hne' ⊢
        simp only [replaceHead, hne', heqf, Bool.false_eq_true, ↓reduceIte, Expr.instantiate1]
        rw [replaceHead_instantiate1 hpatB hrepB hpatNo t k hb.1,
          replaceHead_instantiate1 hpatB hrepB hpatNo b (k + 1) hb.2]
        simp only [replaceHead]
      | forallE t b m =>
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
        simp only [Expr.instantiate1] at hne' ⊢
        simp only [replaceHead, hne', heqf, Bool.false_eq_true, ↓reduceIte, Expr.instantiate1]
        rw [replaceHead_instantiate1 hpatB hrepB hpatNo t k hb.1,
          replaceHead_instantiate1 hpatB hrepB hpatNo b (k + 1) hb.2]
        simp only [replaceHead]
      | letE t v b m =>
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
        simp only [Expr.instantiate1] at hne' ⊢
        simp only [replaceHead, hne', heqf, Bool.false_eq_true, ↓reduceIte, Expr.instantiate1]
        rw [replaceHead_instantiate1 hpatB hrepB hpatNo t k hb.1.1,
          replaceHead_instantiate1 hpatB hrepB hpatNo v k hb.1.2,
          replaceHead_instantiate1 hpatB hrepB hpatNo b (k + 1) hb.2]
        simp only [replaceHead]
      | proj sn i e0 =>
        simp only [Expr.instantiate1] at hne' ⊢
        simp only [replaceHead, hne', heqf, Bool.false_eq_true, ↓reduceIte, Expr.instantiate1]
        rw [replaceHead_instantiate1 hpatB hrepB hpatNo e0 k hb]
        simp only [replaceHead]

private theorem expr_mkAppN_append (f : Expr md) :
    ∀ (as bs : List (Expr md)),
      Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs
  | [], _ => rfl
  | a :: as, bs => expr_mkAppN_append (.app f a) as bs

private theorem expr_getAppArgs_length_mkAppN (f : Expr md) :
    ∀ (args : List (Expr md)),
      (Expr.mkAppN f args).getAppArgs.length = f.getAppArgs.length + args.length
  | [] => by simp [Expr.mkAppN]
  | a :: as => by
    simp only [Expr.mkAppN, List.length_cons]
    rw [expr_getAppArgs_length_mkAppN (.app f a) as, Expr.getAppArgs]
    simp only [List.length_append, List.length_singleton]
    omega

private theorem replaceHead_mkAppN_step (pat rep : Expr md) :
    ∀ (args pref : List (Expr md)),
      replaceHead pat rep (Expr.mkAppN (Expr.mkAppN pat pref) args) =
        Expr.mkAppN (replaceHead pat rep (Expr.mkAppN pat pref))
          (args.map (replaceHead pat rep))
  | [], _ => rfl
  | a :: as, pref => by
    simp only [Expr.mkAppN, List.map_cons]
    have h1 : Expr.app (Expr.mkAppN pat pref) a = Expr.mkAppN pat (pref ++ [a]) := by
      rw [expr_mkAppN_append]; rfl
    have hne : (Expr.app (Expr.mkAppN pat pref) a == pat) = false := by
      cases h : (Expr.app (Expr.mkAppN pat pref) a == pat)
      · rfl
      · exfalso
        have heq := eq_of_beq h
        have hlen := congrArg (fun x => x.getAppArgs.length) heq
        have hl : (Expr.app (Expr.mkAppN pat pref) a).getAppArgs.length =
            pat.getAppArgs.length + pref.length + 1 := by
          rw [Expr.getAppArgs, List.length_append, List.length_singleton,
            expr_getAppArgs_length_mkAppN]
        omega
    rw [h1, replaceHead_mkAppN_step pat rep as (pref ++ [a]), ← h1, replaceHead,
      if_neg (by simp [hne])]

private theorem replaceHead_mkAppN_aux (pat rep : Expr md) (args : List (Expr md)) :
    replaceHead pat rep (Expr.mkAppN pat args) =
      Expr.mkAppN rep (args.map (replaceHead pat rep)) := by
  simpa [Expr.mkAppN, replaceHead_self] using replaceHead_mkAppN_step pat rep args []

private theorem expr_mkAppN_eq_self (e : Expr md) :
    Expr.mkAppN e.getAppFn e.getAppArgs = e := by
  induction e with
  | app f a ihf _ =>
    rw [Expr.getAppFn, Expr.getAppArgs, expr_mkAppN_append, ihf]
    rfl
  | _ => rfl

private theorem expr_getAppFn_const_ne_forallE {T : Key md} {us : List Level}
    {fvsP : List (Expr md)} {d b : Expr md} {m : Ix.Kernel.BinderMeta} :
    (Expr.forallE d b m == Expr.mkAppN (.const T us) fvsP) = false := by
  cases h : (Expr.forallE d b m == Expr.mkAppN (.const T us) fvsP)
  · rfl
  · exfalso
    have heq := eq_of_beq h
    have hfn := congrArg Expr.getAppFn heq
    rw [Ix.Kernel.Expr.getAppFn_mkAppN] at hfn
    simp [Expr.getAppFn] at hfn

private theorem expr_getAppFn_const_ne_fvar {T : Key md} {us : List Level}
    {fvsP : List (Expr md)} {idx : Nat} {ty : Expr md} :
    (Expr.fvar idx ty == Expr.mkAppN (.const T us) fvsP) = false := by
  cases h : (Expr.fvar idx ty == Expr.mkAppN (.const T us) fvsP)
  · rfl
  · exfalso
    have heq := eq_of_beq h
    have hfn := congrArg Expr.getAppFn heq
    rw [Ix.Kernel.Expr.getAppFn_mkAppN] at hfn
    simp [Expr.getAppFn] at hfn

private theorem openPisAtFvars_leaves_lt :
    ∀ {n d : Nat} {e : Expr md} {fvs : List (Expr md)} {rest : Expr md},
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ l ∈ e.fvarLeaves, l.1 < d) →
      (∀ fv ∈ fvs, ∀ l ∈ fv.fvarLeaves, l.1 < d + n) ∧
      (∀ l ∈ rest.fvarLeaves, l.1 < d + n) ∧
      (∀ fv ∈ fvs, fv.looseBVarsBounded 0 = true) ∧
      (e.looseBVarsBounded 0 = true → rest.looseBVarsBounded 0 = true)
  | 0, d, e, fvs, rest, hop, hlt => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨fun _ h => absurd h List.not_mem_nil, (by simpa using hlt),
      fun _ h => absurd h List.not_mem_nil, id⟩
  | n + 1, d, e, fvs, rest, hop, hlt => by
    cases e with
    | forallE dom body bm =>
      simp only [openPisAtFvars] at hop
      cases hop' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [hop'] at hop; exact nomatch hop
      | some p =>
        rcases p with ⟨fvs', rest'⟩
        rw [hop'] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        have hltD : ∀ l ∈ dom.fvarLeaves, l.1 < d :=
          fun l hl => hlt l (by simp [Expr.fvarLeaves, hl])
        have hltB : ∀ l ∈ (body.instantiate1 (.fvar d dom)).fvarLeaves, l.1 < d + 1 := by
          intro l hl
          rcases Expr.fvarLeaves_instantiate1 body 0 hl with h1 | h1
          · exact Nat.lt_succ_of_lt (hlt l (by simp [Expr.fvarLeaves, h1]))
          · simp only [Expr.fvarLeaves, List.mem_cons] at h1
            rcases h1 with rfl | h1
            · exact Nat.lt_succ_self d
            · exact Nat.lt_succ_of_lt (hltD l h1)
        obtain ⟨h1, h2, h3, h4⟩ := openPisAtFvars_leaves_lt hop' hltB
        have hadd : d + 1 + n = d + (n + 1) := by omega
        refine ⟨?_, by rwa [← hadd], ?_, ?_⟩
        · intro fv hfv l hl
          rcases List.mem_cons.mp hfv with rfl | hfv
          · simp only [Expr.fvarLeaves, List.mem_cons] at hl
            rcases hl with rfl | hl
            · omega
            · have := hltD l hl; omega
          · rw [← hadd]; exact h1 fv hfv l hl
        · intro fv hfv
          rcases List.mem_cons.mp hfv with rfl | hfv
          · rfl
          · exact h3 fv hfv
        · intro hlb
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
          exact h4 (Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 hlb.2)
    | _ => simp [openPisAtFvars] at hop

private theorem expr_looseBVarsBounded_mkAppN (f : Expr md) :
    ∀ (args : List (Expr md)),
      f.looseBVarsBounded 0 = true →
      (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
      (Expr.mkAppN f args).looseBVarsBounded 0 = true
  | [], hf, _ => hf
  | a :: as, hf, has => by
    simp only [Expr.mkAppN]
    refine expr_looseBVarsBounded_mkAppN (.app f a) as ?_ fun x hx => has x (.tail _ hx)
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hf, has a (.head _)⟩

private theorem expr_fvarLeaves_mkAppN (f : Expr md) :
    ∀ (args : List (Expr md)) (l : Nat × Expr md),
      l ∈ (Expr.mkAppN f args).fvarLeaves →
      l ∈ f.fvarLeaves ∨ ∃ a ∈ args, l ∈ a.fvarLeaves
  | [], _, hl => Or.inl hl
  | a :: as, l, hl => by
    simp only [Expr.mkAppN] at hl
    rcases expr_fvarLeaves_mkAppN (.app f a) as l hl with h1 | ⟨x, hx, hxl⟩
    · simp only [Expr.fvarLeaves, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨a, .head _, h1⟩
    · exact Or.inr ⟨x, .tail _ hx, hxl⟩

private theorem exprNoFvarIn_of_leaves_lt {lo hi : Nat} :
    ∀ (e : Expr md), (∀ l ∈ e.fvarLeaves, l.1 < lo) → exprNoFvarIn lo hi e = true
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .fvar idx ty, hl => by
    have h0 : idx < lo := hl (idx, ty) (by simp [Expr.fvarLeaves])
    simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega
  | .app f a, hl => by
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨exprNoFvarIn_of_leaves_lt f (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      exprNoFvarIn_of_leaves_lt a (fun l h => hl l (by simp [Expr.fvarLeaves, h]))⟩
  | .lam t b _, hl => by
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨exprNoFvarIn_of_leaves_lt t (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      exprNoFvarIn_of_leaves_lt b (fun l h => hl l (by simp [Expr.fvarLeaves, h]))⟩
  | .forallE t b _, hl => by
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨exprNoFvarIn_of_leaves_lt t (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      exprNoFvarIn_of_leaves_lt b (fun l h => hl l (by simp [Expr.fvarLeaves, h]))⟩
  | .letE t v b _, hl => by
    simp only [exprNoFvarIn, Bool.and_eq_true]
    exact ⟨⟨exprNoFvarIn_of_leaves_lt t (fun l h => hl l (by simp [Expr.fvarLeaves, h])),
      exprNoFvarIn_of_leaves_lt v (fun l h => hl l (by simp [Expr.fvarLeaves, h]))⟩,
      exprNoFvarIn_of_leaves_lt b (fun l h => hl l (by simp [Expr.fvarLeaves, h]))⟩
  | .proj _ _ e0, hl =>
    exprNoFvarIn_of_leaves_lt e0 (fun l h => hl l (by simp [Expr.fvarLeaves, h]))

private theorem fvarLeaves_mem_instantiate1 {l : Nat × Expr md} :
    ∀ (x v : Expr md) (k : Nat),
      l ∈ x.fvarLeaves → l ∈ (x.instantiate1 v k).fvarLeaves
  | .bvar _, _, _, h => by simp [Expr.fvarLeaves] at h
  | .sort _, _, _, h => by simp [Expr.fvarLeaves] at h
  | .const _ _, _, _, h => by simp [Expr.fvarLeaves] at h
  | .lit _, _, _, h => by simp [Expr.fvarLeaves] at h
  | .fvar _ _, _, _, h => h
  | .app f a, v, k, h => by
    simp only [Expr.fvarLeaves, List.mem_append, Expr.instantiate1] at h ⊢
    exact h.imp (fvarLeaves_mem_instantiate1 f v k) (fvarLeaves_mem_instantiate1 a v k)
  | .lam t b _, v, k, h => by
    simp only [Expr.fvarLeaves, List.mem_append, Expr.instantiate1] at h ⊢
    exact h.imp (fvarLeaves_mem_instantiate1 t v k) (fvarLeaves_mem_instantiate1 b v (k + 1))
  | .forallE t b _, v, k, h => by
    simp only [Expr.fvarLeaves, List.mem_append, Expr.instantiate1] at h ⊢
    exact h.imp (fvarLeaves_mem_instantiate1 t v k) (fvarLeaves_mem_instantiate1 b v (k + 1))
  | .letE t vl b _, v, k, h => by
    simp only [Expr.fvarLeaves, List.mem_append, Expr.instantiate1] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (fvarLeaves_mem_instantiate1 t v k h))
    · exact Or.inl (Or.inr (fvarLeaves_mem_instantiate1 vl v k h))
    · exact Or.inr (fvarLeaves_mem_instantiate1 b v (k + 1) h)
  | .proj _ _ e0, v, k, h => by
    simp only [Expr.fvarLeaves, Expr.instantiate1] at h ⊢
    exact fvarLeaves_mem_instantiate1 e0 v k h

private theorem mentionsFvar_false_of_openPisAtFvars {q : Nat} :
    ∀ {n d : Nat} {e : Expr md} {fvs : List (Expr md)} {rest : Expr md},
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ fv ∈ fvs, fv.fvarTypeD.mentionsFvar q = false) →
      rest.mentionsFvar q = false →
      e.mentionsFvar q = false
  | 0, _, e, fvs, rest, hop, _, hrest => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact hrest
  | n + 1, d, e, fvs, rest, hop, hfvs, hrest => by
    cases e with
    | forallE dom body bm =>
      simp only [openPisAtFvars] at hop
      cases hop' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [hop'] at hop; exact nomatch hop
      | some p =>
        rcases p with ⟨fvs', rest'⟩
        rw [hop'] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        have hdom : dom.mentionsFvar q = false := hfvs (.fvar d dom) (.head _)
        have hinst : (body.instantiate1 (.fvar d dom)).mentionsFvar q = false :=
          mentionsFvar_false_of_openPisAtFvars hop' (fun fv h => hfvs fv (.tail _ h)) hrest
        have hbody : body.mentionsFvar q = false := by
          cases hb : body.mentionsFvar q
          · rfl
          · exfalso
            simp only [Ix.Kernel.Expr.mentionsFvar, List.any_eq_true, beq_iff_eq] at hb
            obtain ⟨l, hl, hq⟩ := hb
            have hl' : l ∈ (body.instantiate1 (.fvar d dom)).fvarLeaves :=
              fvarLeaves_mem_instantiate1 body (.fvar d dom) 0 hl
            have htrue : (body.instantiate1 (.fvar d dom)).mentionsFvar q = true := by
              simp only [Ix.Kernel.Expr.mentionsFvar, List.any_eq_true, beq_iff_eq]
              exact ⟨l, hl', hq⟩
            rw [hinst] at htrue
            exact nomatch htrue
        rw [Ix.Kernel.Expr.mentionsFvar_forallE, hdom, hbody]; rfl
    | _ => simp [openPisAtFvars] at hop

/-- Reflexive field `PosFieldD` builder walking the field's own `∀`-telescope. -/
private theorem reflexiveField_posFieldD {J : JudgementsW md}
    (hw_refl : ∀ env d e, J.whnf env d e e)
    {env env₁ : Env md} {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {fvsP : List (Expr md)}
    (hfreshT : env.find? T = none)
    (hpatB : (Expr.mkAppN (.const T (lps.map .param)) fvsP).looseBVarsBounded 0 = true)
    (hpatLt : ∀ l ∈ (Expr.mkAppN (.const T (lps.map .param)) fvsP).fvarLeaves, l.1 < nP) :
    let pat := Expr.mkAppN (.const T (lps.map .param)) fvsP
    let rep : Expr md := .fvar nP (.sort .zero)
    let ctx : PosCtx md := ⟨[T], nP, [nIdx]⟩
    ∀ {k d : Nat} {dom : Expr md} {afvs : List (Expr md)} {body : Expr md},
      nP ≤ d →
      dom.looseBVarsBounded 0 = true →
      openPisAtFvars k dom d = some (afvs, body) →
      (∀ a ∈ afvs, a.fvarTypeD.constsResolveShallow env = true) →
      body.getAppFn = .const T (lps.map .param) →
      body.getAppArgs.take nP = fvsP →
      body.getAppArgs.length = nP + nIdx →
      (∀ a ∈ body.getAppArgs.drop nP, a.constsResolveShallow env = true) →
      ∃ domNf : Expr md,
        PosFieldD J env₁ ctx (d + 1) (replaceHead pat rep (shiftFvar nP dom)) domNf ∧
        (∀ q, nP ≤ q → q < d → dom.mentionsFvar q = false →
          exprNoFvarIn (q + 1) (q + 2) domNf = true) := by
  intro pat rep ctx k
  have hpatRes : pat.constsResolveShallow env = false := by
    show (Expr.mkAppN (.const T (lps.map .param)) fvsP).constsResolveShallow env = false
    rw [constsResolveShallow_mkAppN]
    simp [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, hfreshT]
  have hpatNo : ∀ idx, nP ≤ idx → exprNoFvarIn idx (idx + 1) pat = true := fun idx hidx =>
    exprNoFvarIn_of_leaves_lt pat fun l hl => Nat.lt_of_lt_of_le (hpatLt l hl) hidx
  induction k with
  | zero =>
    intro d dom afvs body hd _ hop _ hfn htake hlen hdrop
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    have hbody : dom = Expr.mkAppN pat (dom.getAppArgs.drop nP) := by
      have h1 := expr_mkAppN_eq_self dom
      have hargs : dom.getAppArgs = fvsP ++ dom.getAppArgs.drop nP := by
        rw [← htake, List.take_append_drop]
      rw [hfn, hargs, expr_mkAppN_append] at h1
      exact h1.symm
    have hshPat : shiftFvar nP pat = pat := shiftFvar_eq_self_of_lt pat hpatLt
    have hF : replaceHead pat rep (shiftFvar nP dom) =
        Expr.mkAppN rep ((dom.getAppArgs.drop nP).map (fun a => replaceHead pat rep (shiftFvar nP a))) := by
      have hsh : shiftFvar nP dom = Expr.mkAppN pat ((dom.getAppArgs.drop nP).map (shiftFvar nP)) :=
        (congrArg (shiftFvar nP) hbody).trans (by rw [shiftFvar_mkAppN, hshPat])
      rw [hsh, replaceHead_mkAppN_aux, List.map_map]
      rfl
    refine ⟨Expr.mkAppN rep ((dom.getAppArgs.drop nP).map
        (fun a => replaceHead pat rep (shiftFvar nP a))), ?_, ?_⟩
    · rw [hF]
      refine PosFieldD.hole (m := 0) (hty := .sort .zero) (by simpa [rep] using hw_refl env₁ (d + 1) _)
        Nat.zero_lt_one (by simp [ctx]; omega) ?_
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      have hres0 := hdrop a₀ ha₀
      have hres1 : (shiftFvar nP a₀).constsResolveShallow env = true := by
        rwa [shiftFvar_constsResolveShallow]
      exact ⟨exprMemberFree_of_constsResolveShallow hfreshT _
          (replaceHead_constsResolveShallow hpatRes _ hres1),
        replaceHead_noFvarIn hpatRes _ hres1 (shiftFvar_noHole nP a₀)⟩
    · intro q hqn hqd hm
      rw [← hF]
      exact replaceHead_noFvarIn_of_rep
        (by simp only [rep, exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not]; left; omega)
        (shiftFvar nP dom) (shiftFvar_noFvarIn_of_not_mentionsFvar hqn dom hm)
  | succ k ih =>
    intro d dom afvs body hd hlb hop hafvs hfn htake hlen hdrop
    cases dom with
    | forallE aDom aBody aMb =>
      simp only [openPisAtFvars] at hop
      cases hop' : openPisAtFvars k (aBody.instantiate1 (.fvar d aDom)) (d + 1) with
      | none => rw [hop'] at hop; exact nomatch hop
      | some p =>
        rcases p with ⟨afvs', body'⟩
        rw [hop'] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        have haDomRes : aDom.constsResolveShallow env = true := hafvs (.fvar d aDom) (.head _)
        have hFdom : replaceHead pat rep (shiftFvar nP (.forallE aDom aBody aMb)) =
            .forallE (replaceHead pat rep (shiftFvar nP aDom))
              (replaceHead pat rep (shiftFvar nP aBody)) aMb := by
          simp only [shiftFvar]
          rw [replaceHead, if_neg (by simp [pat, expr_getAppFn_const_ne_forallE])]
        have hinst : replaceHead pat rep (shiftFvar nP (aBody.instantiate1 (.fvar d aDom))) =
            (replaceHead pat rep (shiftFvar nP aBody)).instantiate1
              (.fvar (d + 1) (replaceHead pat rep (shiftFvar nP aDom))) := by
          rw [shiftFvar_instantiate1, shiftFvar, if_pos hd]
          rw [replaceHead_instantiate1 hpatB rfl (hpatNo (d + 1) (by omega))
            (shiftFvar nP aBody) 0 (by rw [shiftFvar_looseBVarsBounded]; exact hlb.2)]
          rw [replaceHead, if_neg (by simp [expr_getAppFn_const_ne_fvar])]
        obtain ⟨bodyNf, hfdB, hnoB⟩ := ih (d := d + 1) (by omega)
          (Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 hlb.2) hop'
          (fun a ha => hafvs a (.tail _ ha)) hfn htake hlen hdrop
        rw [hinst] at hfdB
        have hshRes : (shiftFvar nP aDom).constsResolveShallow env = true := by
          rwa [shiftFvar_constsResolveShallow]
        refine ⟨.forallE (replaceHead pat rep (shiftFvar nP aDom)) (bodyNf.abstract1 (d + 1)) aMb, ?_, ?_⟩
        · rw [hFdom]
          exact PosFieldD.pi (hw_refl env₁ (d + 1) _)
            (exprMemberFree_of_constsResolveShallow hfreshT _
              (replaceHead_constsResolveShallow hpatRes _ hshRes))
            (replaceHead_noFvarIn hpatRes _ hshRes (shiftFvar_noHole nP aDom))
            hfdB
        · intro q hqn hqd hm
          rw [Ix.Kernel.Expr.mentionsFvar_forallE, Bool.or_eq_false_iff] at hm
          simp only [exprNoFvarIn, Bool.and_eq_true]
          refine ⟨replaceHead_noFvarIn hpatRes _ hshRes
              (shiftFvar_noFvarIn_of_not_mentionsFvar hqn aDom hm.1),
            exprNoFvarIn_abstract1 (d + 1) bodyNf 0
              (hnoB q hqn (by omega) ?_)⟩
          have hfvM : (Expr.fvar d aDom).mentionsFvar q = false := by
            rw [Ix.Kernel.Expr.mentionsFvar_fvar, hm.1, Bool.or_false, beq_eq_false_iff_ne]
            omega
          have go : ∀ (x v : Expr md) (k0 : Nat),
              x.mentionsFvar q = false → v.mentionsFvar q = false →
              (x.instantiate1 v k0).mentionsFvar q = false := by
            intro x v k0 hx hv
            induction x generalizing k0 with
            | bvar i =>
              unfold Expr.instantiate1
              split
              · exact hv
              · split <;> simp [Ix.Kernel.Expr.mentionsFvar, Expr.fvarLeaves]
            | sort _ | const _ _ | lit _ =>
              simp [Expr.instantiate1, Ix.Kernel.Expr.mentionsFvar, Expr.fvarLeaves]
            | fvar _ _ => exact hx
            | app f a ihf iha =>
              rw [Ix.Kernel.Expr.mentionsFvar_app, Bool.or_eq_false_iff] at hx
              rw [Expr.instantiate1, Ix.Kernel.Expr.mentionsFvar_app, ihf k0 hx.1, iha k0 hx.2]; rfl
            | lam t b _ iht ihb =>
              rw [Ix.Kernel.Expr.mentionsFvar_lam, Bool.or_eq_false_iff] at hx
              rw [Expr.instantiate1, Ix.Kernel.Expr.mentionsFvar_lam, iht k0 hx.1, ihb (k0 + 1) hx.2]; rfl
            | forallE t b _ iht ihb =>
              rw [Ix.Kernel.Expr.mentionsFvar_forallE, Bool.or_eq_false_iff] at hx
              rw [Expr.instantiate1, Ix.Kernel.Expr.mentionsFvar_forallE, iht k0 hx.1, ihb (k0 + 1) hx.2]; rfl
            | letE t vl b _ iht ihv ihb =>
              rw [Ix.Kernel.Expr.mentionsFvar_letE, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hx
              rw [Expr.instantiate1, Ix.Kernel.Expr.mentionsFvar_letE,
                iht k0 hx.1.1, ihv k0 hx.1.2, ihb (k0 + 1) hx.2]; rfl
            | proj _ _ e0 ih0 =>
              rw [Ix.Kernel.Expr.mentionsFvar_proj] at hx
              rw [Expr.instantiate1, Ix.Kernel.Expr.mentionsFvar_proj, ih0 k0 hx]
          exact go aBody (.fvar d aDom) 0 hm.2 hfvM
    | _ => simp [openPisAtFvars] at hop

/-- Constructor telescope `PosTeleD` builder from `nativeOpenedOk` + `classifyFixKinds`. -/
private theorem nativeCtor_posTeleD_loop {J : JudgementsW md}
    (hw_refl : ∀ env d e, J.whnf env d e e)
    {env env₁ : Env md} {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {fvsP : List (Expr md)}
    (hfreshT : env.find? T = none)
    (hpatB : (Expr.mkAppN (.const T (lps.map .param)) fvsP).looseBVarsBounded 0 = true)
    (hpatLt : ∀ l ∈ (Expr.mkAppN (.const T (lps.map .param)) fvsP).fvarLeaves, l.1 < nP) :
    let pat := Expr.mkAppN (.const T (lps.map .param)) fvsP
    let rep : Expr md := .fvar nP (.sort .zero)
    let ctx : PosCtx md := ⟨[T], nP, [nIdx]⟩
    ∀ {nF j : Nat} {cur : Expr md} {xFvs : List (Expr md)} {idxArgs : List (Expr md)}
      {ks : List RecFieldKind},
      cur.looseBVarsBounded 0 = true →
      openPisAtFvars nF cur (nP + j) = some (xFvs, Expr.mkAppN pat idxArgs) →
      idxArgs.length = nIdx →
      (∀ e ∈ idxArgs, e.constsResolveShallow env = true) →
      ks.length = nF →
      (∀ i, i < nF → match xFvs[i]?, ks[i]? with
        | some x, some .ordinary => x.fvarTypeD.constsResolveShallow env = true
        | some x, some .recursive =>
          x.fvarTypeD.getAppFn = .const T (lps.map .param) ∧
          x.fvarTypeD.getAppArgs.take nP = fvsP ∧
          x.fvarTypeD.getAppArgs.length = nP + nIdx ∧
          (∀ e ∈ x.fvarTypeD.getAppArgs.drop nP, e.constsResolveShallow env = true) ∧
          (∀ y ∈ xFvs.drop (i + 1), y.fvarTypeD.mentionsFvar (nP + j + i) = false) ∧
          (Expr.mkAppN pat idxArgs).mentionsFvar (nP + j + i) = false
        | some x, some .reflexive =>
          ∃ afvs body,
            openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + j + i) = some (afvs, body) ∧
            (∀ a ∈ afvs, a.fvarTypeD.constsResolveShallow env = true) ∧
            body.getAppFn = .const T (lps.map .param) ∧
            body.getAppArgs.take nP = fvsP ∧
            body.getAppArgs.length = nP + nIdx ∧
            (∀ e ∈ body.getAppArgs.drop nP, e.constsResolveShallow env = true) ∧
            (∀ y ∈ xFvs.drop (i + 1), y.fvarTypeD.mentionsFvar (nP + j + i) = false) ∧
            (Expr.mkAppN pat idxArgs).mentionsFvar (nP + j + i) = false
        | _, _ => False) →
      ∃ domNfs : List (Expr md),
        PosTeleD J env₁ ctx (nP + 1) nF j (replaceHead pat rep (shiftFvar nP cur))
          (ks.map (· == .ordinary)) domNfs 0
          (idxArgs.map (fun a => replaceHead pat rep (shiftFvar nP a))) ∧
        (∀ q, nP ≤ q → q < nP + j →
          (∀ y ∈ xFvs, y.fvarTypeD.mentionsFvar q = false) →
          ∀ nf ∈ domNfs, exprNoFvarIn (q + 1) (q + 2) nf = true) := by
  intro pat rep ctx nF
  have hpatRes : pat.constsResolveShallow env = false := by
    show (Expr.mkAppN (.const T (lps.map .param)) fvsP).constsResolveShallow env = false
    rw [constsResolveShallow_mkAppN]
    simp [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, hfreshT]
  have hpatNo : ∀ idx, nP ≤ idx → exprNoFvarIn idx (idx + 1) pat = true := fun idx hidx =>
    exprNoFvarIn_of_leaves_lt pat fun l hl => Nat.lt_of_lt_of_le (hpatLt l hl) hidx
  have hshPat : shiftFvar nP pat = pat := shiftFvar_eq_self_of_lt pat hpatLt
  induction nF with
  | zero =>
    intro j cur xFvs idxArgs ks _ hop hlen hidxRes hksLen _
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    obtain rfl := List.eq_nil_of_length_eq_zero hksLen
    have hF : replaceHead pat rep (shiftFvar nP (Expr.mkAppN pat idxArgs)) =
        Expr.mkAppN rep (idxArgs.map (fun a => replaceHead pat rep (shiftFvar nP a))) := by
      rw [shiftFvar_mkAppN, hshPat, replaceHead_mkAppN_aux, List.map_map]; rfl
    refine ⟨[], ?_, fun _ _ _ _ _ h => nomatch h⟩
    rw [hF]
    refine PosTeleD.nil (m := 0) (hty := .sort .zero) (by simpa [rep] using hw_refl env₁ (nP + 1 + j) _)
      Nat.zero_lt_one (by simp [ctx, hlen]) ?_
    intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    have hres1 : (shiftFvar nP a₀).constsResolveShallow env = true := by
      rw [shiftFvar_constsResolveShallow]; exact hidxRes a₀ ha₀
    exact ⟨exprMemberFree_of_constsResolveShallow hfreshT _
        (replaceHead_constsResolveShallow hpatRes _ hres1),
      replaceHead_noFvarIn hpatRes _ hres1 (shiftFvar_noHole nP a₀)⟩
  | succ nF ih =>
    intro j cur xFvs idxArgs ks hlb hop hlen hidxRes hksLen hall
    cases cur with
    | forallE dom body bm =>
      simp only [openPisAtFvars] at hop
      cases hop' : openPisAtFvars nF (body.instantiate1 (.fvar (nP + j) dom)) (nP + j + 1) with
      | none => rw [hop'] at hop; exact nomatch hop
      | some p =>
        rcases p with ⟨xFvs', rest'⟩
        rw [hop'] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, hrestEq⟩ := hop
        subst hrestEq
        cases ks with
        | nil => simp at hksLen
        | cons k0 ksRest =>
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
          have hFcur : replaceHead pat rep (shiftFvar nP (.forallE dom body bm)) =
              .forallE (replaceHead pat rep (shiftFvar nP dom))
                (replaceHead pat rep (shiftFvar nP body)) bm := by
            simp only [shiftFvar]
            rw [replaceHead, if_neg (by simp [pat, expr_getAppFn_const_ne_forallE])]
          have hinst : replaceHead pat rep (shiftFvar nP (body.instantiate1 (.fvar (nP + j) dom))) =
              (replaceHead pat rep (shiftFvar nP body)).instantiate1
                (.fvar (nP + 1 + j) (replaceHead pat rep (shiftFvar nP dom))) := by
            rw [shiftFvar_instantiate1, shiftFvar, if_pos (Nat.le_add_right nP j)]
            rw [show nP + j + 1 = nP + 1 + j by omega]
            rw [replaceHead_instantiate1 hpatB rfl (hpatNo (nP + 1 + j) (by omega))
              (shiftFvar nP body) 0 (by rw [shiftFvar_looseBVarsBounded]; exact hlb.2)]
            rw [replaceHead, if_neg (by simp [expr_getAppFn_const_ne_fvar])]
          have hop'' : openPisAtFvars nF (body.instantiate1 (.fvar (nP + j) dom)) (nP + (j + 1)) =
              some (xFvs', Expr.mkAppN pat idxArgs) := by
            rwa [show nP + (j + 1) = nP + j + 1 by omega]
          obtain ⟨restNfs, hteleRest, hnoRest⟩ := ih (j := j + 1)
            (Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 hlb.2) hop'' hlen hidxRes (by simpa using hksLen)
            (fun i hi => by
              have hi' := hall (i + 1) (by omega)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi')
          rw [hinst] at hteleRest
          have h0 := hall 0 (Nat.zero_lt_succ nF)
          simp only [List.getElem?_cons_zero, Nat.add_zero, List.drop_succ_cons, List.drop_zero,
            Expr.fvarTypeD] at h0
          -- Helper for U4 boundedness of `replaceHead pat rep (shiftFvar nP body)`
          have hU4_body : (∀ y ∈ xFvs', y.fvarTypeD.mentionsFvar (nP + j) = false) →
              (Expr.mkAppN pat idxArgs).mentionsFvar (nP + j) = false →
              (replaceHead pat rep (shiftFvar nP body)).looseBVarsBounded 0 = true := by
            intro hy hresM
            have hinstM : (body.instantiate1 (.fvar (nP + j) dom)).mentionsFvar (nP + j) = false :=
              mentionsFvar_false_of_openPisAtFvars hop' hy hresM
            have hshNo : exprNoFvarIn (nP + j + 1) (nP + j + 2)
                ((shiftFvar nP body).instantiate1 (.fvar (nP + j + 1) (shiftFvar nP dom))) = true := by
              rw [← show shiftFvar nP (.fvar (nP + j) dom) = .fvar (nP + j + 1) (shiftFvar nP dom) by
                    simp [shiftFvar, Nat.le_add_right],
                ← shiftFvar_instantiate1]
              exact shiftFvar_noFvarIn_of_not_mentionsFvar (Nat.le_add_right nP j) _ hinstM
            have hbody0 : (shiftFvar nP body).looseBVarsBounded 0 = true :=
              expr_looseBVarsBounded_of_instantiate1_noFvarIn (shiftFvar nP body) 0
                (by rw [shiftFvar_looseBVarsBounded]; exact hlb.2) hshNo
            exact replaceHead_looseBVarsBounded rfl _ 0 hbody0
          cases k0 with
          | ordinary =>
            have hshRes : (shiftFvar nP dom).constsResolveShallow env = true := by
              rw [shiftFvar_constsResolveShallow]; exact h0
            have hfd0 : PosFieldD J env₁ ctx (nP + 1 + j)
                (replaceHead pat rep (shiftFvar nP dom)) (replaceHead pat rep (shiftFvar nP dom)) :=
              PosFieldD.const (hw_refl env₁ (nP + 1 + j) _)
                (exprMemberFree_of_constsResolveShallow hfreshT _
                  (replaceHead_constsResolveShallow hpatRes _ hshRes))
                (replaceHead_noFvarIn hpatRes _ hshRes (shiftFvar_noHole nP dom))
            refine ⟨replaceHead pat rep (shiftFvar nP dom) :: restNfs, ?_, ?_⟩
            · simp only [List.map_cons, beq_self_eq_true]
              rw [hFcur]
              exact PosTeleD.cons (hw_refl env₁ (nP + 1 + j) _) hfd0
                (fun _ => replaceHead_noFvarIn hpatRes _ hshRes (shiftFvar_noHole nP dom))
                (fun h => nomatch h) hteleRest
            · intro q hqn hqj hy nf hnf
              rcases List.mem_cons.mp hnf with rfl | hnf
              · exact replaceHead_noFvarIn hpatRes _ hshRes
                  (shiftFvar_noFvarIn_of_not_mentionsFvar hqn dom (hy (.fvar (nP + j) dom) (.head _)))
              · exact hnoRest q hqn (by omega) (fun y h => hy y (.tail _ h)) nf hnf
          | recursive =>
            obtain ⟨hfn, htake, hlenD, hdropD, hy, hresM⟩ := h0
            have hdomEq : dom = Expr.mkAppN pat (dom.getAppArgs.drop nP) := by
              have h1 := expr_mkAppN_eq_self dom
              have hargs : dom.getAppArgs = fvsP ++ dom.getAppArgs.drop nP := by
                rw [← htake, List.take_append_drop]
              rw [hfn, hargs, expr_mkAppN_append] at h1
              exact h1.symm
            have hFdom : replaceHead pat rep (shiftFvar nP dom) =
                Expr.mkAppN rep ((dom.getAppArgs.drop nP).map
                  (fun a => replaceHead pat rep (shiftFvar nP a))) := by
              have hsh : shiftFvar nP dom = Expr.mkAppN pat ((dom.getAppArgs.drop nP).map (shiftFvar nP)) :=
                (congrArg (shiftFvar nP) hdomEq).trans (by rw [shiftFvar_mkAppN, hshPat])
              rw [hsh, replaceHead_mkAppN_aux, List.map_map]; rfl
            have hfd0 : PosFieldD J env₁ ctx (nP + 1 + j)
                (replaceHead pat rep (shiftFvar nP dom)) (replaceHead pat rep (shiftFvar nP dom)) := by
              rw [hFdom]
              refine PosFieldD.hole (m := 0) (hty := .sort .zero)
                (by simpa [rep] using hw_refl env₁ (nP + 1 + j) _)
                Nat.zero_lt_one (by simp [ctx, hlenD]) ?_
              intro a ha
              obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
              have hres1 : (shiftFvar nP a₀).constsResolveShallow env = true := by
                rw [shiftFvar_constsResolveShallow]; exact hdropD a₀ ha₀
              exact ⟨exprMemberFree_of_constsResolveShallow hfreshT _
                  (replaceHead_constsResolveShallow hpatRes _ hres1),
                replaceHead_noFvarIn hpatRes _ hres1 (shiftFvar_noHole nP a₀)⟩
            refine ⟨replaceHead pat rep (shiftFvar nP dom) :: restNfs, ?_, ?_⟩
            · simp only [List.map_cons]
              change PosTeleD J env₁ ctx (nP + 1) (nF + 1) j _ (false :: ksRest.map (· == .ordinary)) _ 0 _
              rw [hFcur]
              refine PosTeleD.cons (hw_refl env₁ (nP + 1 + j) _) hfd0 (fun h => nomatch h) ?_ hteleRest
              intro _
              refine ⟨hU4_body hy hresM, fun nf hnf => ?_⟩
              have := hnoRest (nP + j) (Nat.le_add_right nP j) (by omega) hy nf hnf
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
            · intro q hqn hqj hy0 nf hnf
              rcases List.mem_cons.mp hnf with rfl | hnf
              · exact replaceHead_noFvarIn_of_rep
                  (by simp only [rep, exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff,
                        decide_eq_false_iff_not]; left; omega)
                  (shiftFvar nP dom)
                  (shiftFvar_noFvarIn_of_not_mentionsFvar hqn dom (hy0 (.fvar (nP + j) dom) (.head _)))
              · exact hnoRest q hqn (by omega) (fun y h => hy0 y (.tail _ h)) nf hnf
          | reflexive =>
            obtain ⟨afvs, rbody, hopR, hafvs, hfn, htake, hlenR, hdropR, hy, hresM⟩ := h0
            obtain ⟨domNf, hfd0, hno0⟩ := reflexiveField_posFieldD hw_refl hfreshT hpatB hpatLt
              (d := nP + j) (Nat.le_add_right nP j) hlb.1 hopR hafvs hfn htake hlenR hdropR
            have hfd0' : PosFieldD J env₁ ctx (nP + 1 + j)
                (replaceHead pat rep (shiftFvar nP dom)) domNf := by
              rwa [show nP + 1 + j = nP + j + 1 by omega]
            refine ⟨domNf :: restNfs, ?_, ?_⟩
            · simp only [List.map_cons]
              change PosTeleD J env₁ ctx (nP + 1) (nF + 1) j _ (false :: ksRest.map (· == .ordinary)) _ 0 _
              rw [hFcur]
              refine PosTeleD.cons (hw_refl env₁ (nP + 1 + j) _) hfd0' (fun h => nomatch h) ?_ hteleRest
              intro _
              refine ⟨hU4_body hy hresM, fun nf hnf => ?_⟩
              have := hnoRest (nP + j) (Nat.le_add_right nP j) (by omega) hy nf hnf
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
            · intro q hqn hqj hy0 nf hnf
              rcases List.mem_cons.mp hnf with rfl | hnf
              · exact hno0 q hqn hqj (hy0 (.fvar (nP + j) dom) (.head _))
              · exact hnoRest q hqn (by omega) (fun y h => hy0 y (.tail _ h)) nf hnf
          | negative => exact h0.elim
          | unsupported => exact h0.elim
    | _ => simp [openPisAtFvars] at hop

private theorem foldl_max_eval_zero (cty : Expr md) (nP : Nat) (sorts : List Level)
    (ψ : LevelParam → Nat) (hsorts : ∀ j, Level.eval ψ (sorts.getD j .zero) = 0) :
    ∀ (js : List Nat) (acc : Level),
      Level.eval ψ acc = 0 →
      Level.eval ψ
        (js.foldl (fun a j => if Ix.Kernel.structUsedLater cty nP j then .max a (sorts.getD j .zero) else a) acc)
        = 0
  | [], acc, hacc => hacc
  | j :: js, acc, hacc => by
    simp only [List.foldl_cons]
    split
    · exact foldl_max_eval_zero cty nP sorts ψ hsorts js _
        (by rw [Level.eval, hacc, hsorts j]; rfl)
    · exact foldl_max_eval_zero cty nP sorts ψ hsorts js acc hacc

private theorem structProjGuards_o5 {cty : Expr md} {nP nF : Nat} {resSort : Level}
    {sorts : List Level} {isProp large : Bool} {J : Judgements md} {env : Env md}
    {xFvs idxArgs : List (Expr md)}
    (hisProp : isProp = (Level.isEquiv resSort .zero == some true))
    (hfs : FieldSortsJ J env isProp large resSort nP xFvs idxArgs nF sorts)
    (i : Nat) (hi : i < nF) :
    (Level.isEquiv resSort .zero == some true) = false →
    ∀ ψ : LevelParam → Nat, Level.eval ψ resSort = 0 →
      Level.eval ψ ((Ix.Kernel.structProjGuards cty nP nF sorts).getD i .zero) = 0 := by
  intro hne ψ h0
  have hfp : isProp = false := hisProp.trans hne
  have hlenS : sorts.length = nF := hfs.1
  have hsorts0 : ∀ j, Level.eval ψ (sorts.getD j .zero) = 0 := by
    intro j
    by_cases hj : j < nF
    · obtain ⟨_, _, u, _, hu, _, _, hle, _⟩ := hfs.2 j hj
      have hget : sorts.getD j .zero = u := by
        rw [List.getD_eq_getElem?_getD, hu]; rfl
      rw [hget]
      have := hle hfp ψ
      omega
    · have hget : sorts.getD j .zero = .zero := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hget]; rfl
  unfold Ix.Kernel.structProjGuards
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  dsimp only [Option.map_some, Option.getD_some]
  exact foldl_max_eval_zero cty nP sorts ψ hsorts0 (List.range i) _ (hsorts0 i)

private theorem consSumCtors_eq_consInfos (nP : Nat) :
    ∀ (ctorsA : List (ConstantVal md × Nat)) (env : Env md),
      Ix.Kernel.consSumCtors nP ctorsA env =
        consInfos env (ctorsA.map fun c => ConstantInfo.ctorInfo c.1 nP c.2)
  | [], _ => rfl
  | c :: cs, env => consSumCtors_eq_consInfos nP cs ⟨.ctorInfo c.1 nP c.2 :: env.consts⟩

/-- **Native-to-`UniformBlockRecord` bridge (recursor-less native route)**:
any `DeclNativeNoRecRunJ J.toJudgements env p₀ env₂` (with `NativeRecog p₀`,
discharged immediately by `nativeRecog_of`, `nativeRecog_noRec`, or `nativeRecog_at`)
over any judgement package `J : JudgementsW md` with reflexive `whnf` produces a
genuine 1-member `UniformBlockRecord J env spec env₂` carrying `PosTeleD J`
derivations for every constructor and `TowerHead`/`TowerO5` for any projection table. -/
theorem declNativeNoRecRunJ_uniformBlockRecord {J : JudgementsW md}
    (hfr : ∀ e : Env md, JudgeFrames J.toJudgements e)
    (hw_refl : ∀ env d e, J.whnf env d e e)
    {env env₂ : Env md} {p₀ : NativeParts md}
    (hrecog : NativeRecog p₀)
    (h : DeclNativeNoRecRunJ J.toJudgements env p₀ env₂) :
    ∃ spec : UniformBlockSpec md, UniformBlockRecord J env spec env₂ := by
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, hopT2, hsortsIdx, hFOk, hTbl, hFR⟩ := h
  obtain ⟨hTn_ta, hTlps_ta, hTfresh, hTsh⟩ := hInd.former
  obtain ⟨cvTa₀, s, bsT, cvS, hcv₀, hbrT, hstripT, hSt, hp₁, henv₁⟩ := hInd
  subst hp₁; subst henv₁
  have hp_cvT : p.cvT = p₀.cvT := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hp_ctors : p.ctors = p₀.ctors := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hp_nP : p.nP = p₀.nP := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hp_nIdx : p.nIdx = p₀.nIdx := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hp_resSort : p.resSort = s := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hp_isProp : p.isProp = (Level.isEquiv s .zero == some true) := by
    rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hp_kinds : p.kinds = kinds := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hcvS_check : ∃ rawFormerTy : Expr md,
      ConstantValRunJ J.toJudgements env ⟨cvS.name, cvS.levelParams, rawFormerTy⟩ cvS.type := by
    rcases hSt with rfl | ⟨rfl, -, -⟩
    · rcases hbrT with rfl | ⟨ty, hty⟩
      · obtain ⟨t', hr, heq⟩ := hcv₀
        subst heq; exact ⟨p₀.cvT.type, hr⟩
      · obtain ⟨t', hr, heq⟩ := hty
        subst heq; exact ⟨ty, hr⟩
    · obtain ⟨t', hr, heq⟩ := hcv₀
      subst heq; exact ⟨p₀.cvT.type, hr⟩
  obtain ⟨rawFormerTy, hFormerRun⟩ := hcvS_check
  have hcvS_name : cvS.name = p.cvT.name := by
    rw [hp_cvT]
    rcases hSt with rfl | ⟨rfl, -, -⟩
    · exact hTn_ta
    · exact hcv₀.name_eq
  have hcvS_lps : cvS.levelParams = p.cvT.levelParams := by
    rw [hp_cvT]
    rcases hSt with rfl | ⟨rfl, -, -⟩
    · exact hTlps_ta
    · exact hcv₀.levelParams_eq
  let caps : IndCaps md := Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec
  let envF : Env md := ⟨.indInfo cvS caps :: env.consts⟩
  have hTfresh_p : env.find? p.cvT.name = none := by rw [hp_cvT]; exact hTfresh
  -- Extract per-constructor `UniformCtorSpec` with carried `PosTeleD`
  obtain ⟨hlenA, hlenS, hallC⟩ := hCtors
  obtain ⟨hmapK, hnoNeg, hnoUnsup, hlenK⟩ := Ix.Kernel.classifyFixKinds_inv hK
  simp only [Ix.Kernel.nativeFieldsOk, hp_kinds, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hFOk
  have hctorBuilt : ∀ (j : Nat) (hj : j < ctorsA.length),
      ∃ cs : UniformCtorSpec md,
        cs.cv = ctorsA[j].1 ∧
        cs.nF = ctorsA[j].2 ∧
        cs.cv.levelParams = p.cvT.levelParams ∧
        ConstantValRunJ J.toJudgements envF ⟨cs.cv.name, cs.cv.levelParams, cs.rawType⟩ cs.cv.type ∧
        PosTeleD J envF ⟨[p.cvT.name], p.nP, [p.nIdx]⟩ (p.nP + 1)
          cs.nF 0 cs.openedCur cs.ords cs.domNfs 0 cs.resArgs := by
    intro j hj
    have hjP : j < p.ctors.length := by omega
    have hhallJ := hallC j p.ctors[j] ctorsA[j] (List.getElem?_eq_getElem hjP)
      (List.getElem?_eq_getElem hj)
    have hnFj : ctorsA[j].2 = p.ctors[j].2 := hhallJ.1
    obtain ⟨sorts, _, hCtor⟩ := hhallJ.2
    obtain ⟨hCname, hClps, -, -⟩ := hCtor.names
    obtain ⟨rawTy, hCcheck⟩ := hCtor.check
    obtain ⟨type', hCrun, hCeq⟩ := hCcheck
    have hCrun' : ConstantValRunJ J.toJudgements envF
        ⟨ctorsA[j].1.name, ctorsA[j].1.levelParams, rawTy⟩ ctorsA[j].1.type := by
      rw [hCeq]; exact hCrun
    have hClps_eq : ctorsA[j].1.levelParams = p.cvT.levelParams := by
      rw [hClps, hp_cvT]
      exact (hrecog.1 p.ctors[j] (by rw [← hp_ctors]; exact List.getElem_mem hjP)).1
    obtain ⟨-, -, fvsP, crest, tfvs', trest', xFvs, idxArgs, hopP, _, _, hopF, hidxLen, -, -, -⟩ :=
      hCtor
    rw [← hnFj] at hopF
    obtain ⟨hCfv, hClb⟩ : ctorsA[j].1.type.hasFvar = false ∧
        ctorsA[j].1.type.looseBVarsBounded 0 = true := by
      obtain ⟨-, -, -, -, hlb0, hfv0, hann0, -, -, -⟩ := hCrun'
      exact (hfr envF).annot_syntax hann0 hfv0 hlb0
    have hCleaves : ∀ l ∈ ctorsA[j].1.type.fvarLeaves, l.1 < 0 := by
      have hnil : ∀ (x : Expr md), x.hasFvar = false → x.fvarLeaves = [] := by
        intro x
        induction x with
        | bvar _ | sort _ | const _ _ | lit _ => intro _; simp [Expr.fvarLeaves]
        | fvar _ _ => intro h; simp [Expr.hasFvar] at h
        | app f a ihf iha =>
          intro h
          simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
          simp [Expr.fvarLeaves, ihf h.1, iha h.2]
        | lam t b _ iht ihb =>
          intro h
          simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
          simp [Expr.fvarLeaves, iht h.1, ihb h.2]
        | forallE t b _ iht ihb =>
          intro h
          simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
          simp [Expr.fvarLeaves, iht h.1, ihb h.2]
        | letE t v b _ iht ihv ihb =>
          intro h
          simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
          simp [Expr.fvarLeaves, iht h.1.1, ihv h.1.2, ihb h.2]
        | proj _ _ e0 ih0 =>
          intro h
          simp only [Expr.hasFvar] at h
          simpa [Expr.fvarLeaves] using ih0 h
      intro l hl
      rw [hnil _ hCfv] at hl
      exact nomatch hl
    obtain ⟨hfvsPLt, hcrestLt, hfvsPB, hcrestLB⟩ := openPisAtFvars_leaves_lt hopP hCleaves
    have hpatB : (Expr.mkAppN (.const p.cvT.name (p.cvT.levelParams.map .param)) fvsP).looseBVarsBounded 0 = true :=
      expr_looseBVarsBounded_mkAppN _ fvsP rfl hfvsPB
    have hpatLt : ∀ l ∈ (Expr.mkAppN (.const p.cvT.name (p.cvT.levelParams.map .param)) fvsP).fvarLeaves,
        l.1 < p.nP := by
      intro l hl
      rcases expr_fvarLeaves_mkAppN _ fvsP l hl with h1 | ⟨fv, hfv, hfl⟩
      · simp [Expr.fvarLeaves] at h1
      · simpa using hfvsPLt fv hfv l hfl
    have hFOkj := hFOk.2 j hj
    have hjK : j < kinds.length := by omega
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjK] at hFOkj
    simp only [Bool.and_eq_true, beq_iff_eq] at hFOkj
    obtain ⟨hksLen, hopenOk⟩ := hFOkj
    unfold Ix.Kernel.nativeOpenedOk at hopenOk
    rw [hopP] at hopenOk
    dsimp only at hopenOk
    rw [hopF] at hopenOk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hopenOk
    obtain ⟨hdropRes, hfieldsOk⟩ := hopenOk
    have hidxRes : ∀ e ∈ idxArgs, e.constsResolveShallow env = true := by
      intro e he
      have hargs : (Expr.mkAppN (.const p.cvT.name (p.cvT.levelParams.map .param)) (fvsP ++ idxArgs)).getAppArgs.drop p.nP = idxArgs := by
        rw [Ix.Kernel.Expr.getAppArgs_mkAppN]
        have hfvsLen : fvsP.length = p.nP := by
          have hlen : ∀ {n d} {e : Expr md} {fvs rest},
              Ix.Kernel.openPisAtFvars n e d = some (fvs, rest) → fvs.length = n := by
            intro n; induction n with
            | zero => intro _ _ _ _ h; simp [Ix.Kernel.openPisAtFvars] at h; rcases h with ⟨rfl, rfl⟩; rfl
            | succ k ih =>
              intro d e fvs rest h
              cases e with
              | forallE dom body _ =>
                simp only [Ix.Kernel.openPisAtFvars] at h
                cases hrec : Ix.Kernel.openPisAtFvars k (body.instantiate1 (.fvar d dom)) (d + 1) with
                | none => rw [hrec] at h; exact nomatch h
                | some q =>
                  rw [hrec] at h; cases h
                  simp [ih hrec]
              | _ => simp [Ix.Kernel.openPisAtFvars] at h
          exact hlen hopP
        simp [Expr.getAppArgs, hfvsLen]
      rw [hargs] at hdropRes
      exact hdropRes e he
    have hnoNegJ : ∀ k ∈ kinds[j], k ≠ .negative := by
      intro k hk heq
      subst heq
      have htrue : kinds.any (fun ks => ks.any (· == .negative)) = true := by
        simp only [List.any_eq_true, beq_iff_eq]
        exact ⟨kinds[j], List.getElem_mem hjK, .negative, hk, rfl⟩
      rw [hnoNeg] at htrue; exact nomatch htrue
    have hnoUnsupJ : ∀ k ∈ kinds[j], k ≠ .unsupported := by
      intro k hk heq
      subst heq
      have htrue : kinds.any (fun ks => ks.any (· == .unsupported)) = true := by
        simp only [List.any_eq_true, beq_iff_eq]
        exact ⟨kinds[j], List.getElem_mem hjK, .unsupported, hk, rfl⟩
      rw [hnoUnsup] at htrue; exact nomatch htrue
    let pat := Expr.mkAppN (.const p.cvT.name (p.cvT.levelParams.map .param)) fvsP
    let rep : Expr md := .fvar p.nP (.sort .zero)
    have hopF' : openPisAtFvars ctorsA[j].2 crest (p.nP + 0) =
        some (xFvs, Expr.mkAppN pat idxArgs) := by
      simpa [pat, expr_mkAppN_append] using hopF
    obtain ⟨domNfs, htele, -⟩ := nativeCtor_posTeleD_loop hw_refl hTfresh_p hpatB hpatLt
      (hcrestLB hClb) hopF' hidxLen hidxRes hksLen (fun i hi => by
        have hfi := hfieldsOk i hi
        have hiK : i < kinds[j].length := by omega
        have hgetD : kinds[j].getD i .ordinary = kinds[j][i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiK]; rfl
        rw [hgetD] at hfi
        rw [List.getElem?_eq_getElem hiK]
        cases hx : xFvs[i]? with
        | none => rw [hx] at hfi; exact nomatch hfi
        | some x =>
          rw [hx] at hfi
          have hmemK : kinds[j][i] ∈ kinds[j] := List.getElem_mem hiK
          cases hk : kinds[j][i] with
          | ordinary =>
            rw [hk] at hfi; exact hfi
          | recursive =>
            rw [hk] at hfi
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false,
              List.all_eq_true, Bool.not_eq_true] at hfi
            refine ⟨hfi.1.1.1.1.1, hfi.1.1.1.1.2, hfi.1.1.1.2, hfi.1.1.2, ?_, ?_⟩
            · intro y hy
              simpa only [Nat.add_zero] using hfi.1.2 y hy
            · simpa only [Nat.add_zero, pat, expr_mkAppN_append] using hfi.2
          | reflexive =>
            rw [hk] at hfi
            dsimp only at hfi ⊢
            cases hopR : openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (p.nP + i) with
            | none => rw [hopR] at hfi; exact nomatch hfi
            | some q =>
              rw [hopR] at hfi
              dsimp only at hfi
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false,
                List.all_eq_true, Bool.not_eq_true] at hfi
              refine ⟨q.1, q.2, rfl,
                hfi.1.1.1.1.1.1.2, hfi.1.1.1.1.1.2, hfi.1.1.1.1.2, hfi.1.1.1.2, hfi.1.1.2, ?_, ?_⟩
              · intro y hy
                simpa only [Nat.add_zero] using hfi.1.2 y hy
              · simpa only [Nat.add_zero, pat, expr_mkAppN_append] using hfi.2
          | negative => exact absurd hk (hnoNegJ _ hmemK)
          | unsupported => exact absurd hk (hnoUnsupJ _ hmemK))
    exact ⟨⟨ctorsA[j].1, rawTy, ctorsA[j].2, kinds[j].map (· == .ordinary), domNfs,
        idxArgs.map (fun a => replaceHead pat rep (shiftFvar p.nP a)),
        replaceHead pat rep (shiftFvar p.nP crest)⟩,
      rfl, rfl, hClps_eq, hCrun', htele⟩
  -- Assemble list of `UniformCtorSpec`s via `List.ofFn`
  let ctorSpecs : List (UniformCtorSpec md) :=
    List.ofFn fun j : Fin ctorsA.length => Classical.choose (hctorBuilt j.1 j.2)
  have hctorSpecs_len : ctorSpecs.length = ctorsA.length := by simp [ctorSpecs]
  have hctorSpecs_get : ∀ (j : Nat) (hj : j < ctorsA.length),
      ctorSpecs[j]'(by omega) = Classical.choose (hctorBuilt j hj) := by
    intro j hj; simp [ctorSpecs]
  -- Extract optional projection table from `checkNativeTable`
  have htblCase :
      (env₂ = Ix.Kernel.consSumCtors p.nP ctorsA envF ∧
        ∃ tables : List (ProjTable md), tables = [] ∧ env₂ = envAfterTables
          ⟨p.cvT.levelParams, p.nP, p.resSort, p.isProp, p.large,
            [⟨cvS, rawFormerTy, caps, p.nIdx, .zero, ctorSpecs⟩], [], tables⟩ env) ∨
      (∃ (cA : ConstantVal md × Nat) (sorts : List Level) (tbl : ProjTable md),
        ctorsA = [cA] ∧ sortss = [sorts] ∧ p.nIdx = 0 ∧
        tbl.structName = p.cvT.name ∧
        tbl.levelParams = p.cvT.levelParams ∧
        tbl.numParams = p.nP ∧
        tbl.ctor = cA.1.name ∧
        tbl.numFields = cA.2 ∧
        tbl.structSort = p.resSort ∧
        tbl.guards = Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts ∧
        tbl.off = 1 ∧
        tbl.bodies.size = cA.2 ∧
        (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
          b.hasFvar = false ∧ b.allLevelParamsDefined p.cvT.levelParams = true ∧
          b.constsResolve (Ix.Kernel.consSumCtors p.nP ctorsA envF) = true ∧
          b.looseBVarsBounded (p.nP + 1) = true) ∧
        (Ix.Kernel.consSumCtors p.nP ctorsA envF).find? (Ix.Kernel.projTableName p.cvT.name) = none ∧
        env₂ = ⟨.projInfo tbl :: (Ix.Kernel.consSumCtors p.nP ctorsA envF).consts⟩) := by
    unfold Ix.Kernel.checkNativeTable at hTbl
    split at hTbl
    · rename_i cA sorts
      split at hTbl
      · rename_i hnIdx
        obtain ⟨bodies, _, ⟨hsz, hallB⟩, _, hfreshT, henv₂⟩ :=
          Ix.Kernel.checkStructProjTable_inv hTbl
        right
        refine ⟨cA, sorts, ⟨p.cvT.name, p.cvT.levelParams, p.nP, cA.1.name, cA.2, p.resSort,
          bodies, Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩,
          rfl, rfl, beq_iff_eq.mp hnIdx, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsz, ?_, hfreshT, henv₂⟩
        intro i b hb
        have hmem := Array.mem_of_getElem? hb
        have hb' := (Array.all_eq_true_iff_forall_mem.mp hallB) b hmem
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb'
        exact ⟨hb'.1.1.1, hb'.1.1.2, hb'.1.2, hb'.2⟩
      · left
        have henv₂ := Except.ok.inj hTbl
        refine ⟨henv₂.symm, [], rfl, ?_⟩
        rw [← henv₂]
        unfold envAfterTables envAfterRecs envAfterCtors envAfterFormers UniformBlockSpec.flatCtors
        simp only [List.map_nil, consInfos_nil, List.mapIdx_cons, List.mapIdx_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, consInfos_cons]
        rw [consSumCtors_eq_consInfos]
        congr 1
        apply List.ext_getElem
        · simp [ctorSpecs]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_mapIdx]
          have hspec := Classical.choose_spec (hctorBuilt i (by simpa [ctorSpecs] using h2))
          simp only [UniformBlockSpec.ctorInfo, hctorSpecs_get i (by simpa [ctorSpecs] using h2),
            hspec.1, hspec.2.1]
    · left
      have henv₂ := Except.ok.inj hTbl
      refine ⟨henv₂.symm, [], rfl, ?_⟩
      rw [← henv₂]
      unfold envAfterTables envAfterRecs envAfterCtors envAfterFormers UniformBlockSpec.flatCtors
      simp only [List.map_nil, consInfos_nil, List.mapIdx_cons, List.mapIdx_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons, consInfos_cons]
      rw [consSumCtors_eq_consInfos]
      congr 1
      apply List.ext_getElem
      · simp [ctorSpecs]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_mapIdx]
        have hspec := Classical.choose_spec (hctorBuilt i (by simpa [ctorSpecs] using h2))
        simp only [UniformBlockSpec.ctorInfo, hctorSpecs_get i (by simpa [ctorSpecs] using h2),
          hspec.1, hspec.2.1]
  -- Common facts for the former and constructors
  have hcapsWF : Ix.Kernel.IndCapsWF (.indInfo cvS caps) := by
    refine Ix.Kernel.IndCapsWF.of_caps ?_ ?_
    · intro hu
      have hnp : caps.unitParams = p₀.nP := (nativeCapsAt_params _ isRec).1 hu
      have hnIdx0 : p₀.nIdx = 0 := by
        unfold caps Ix.Kernel.nativeCapsAt at hu
        split at hu
        · simp only [InductiveShape.withSort_nIdx, Bool.and_eq_true, beq_iff_eq] at hu
          exact hu.1
        · exact nomatch hu
      have hcvEq : cvS = cvTa := by
        rcases hSt with rfl | ⟨_, _, hne⟩
        · rfl
        · exact absurd hnIdx0 hne
      rw [hnp, hcvEq]
      exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right p₀.nP p₀.nIdx) (by rw [hstripT]; rfl)
    · intro he
      have hnp : caps.etaParams = p₀.nP := (nativeCapsAt_params _ isRec).2 he
      have hnIdx0 : p₀.nIdx = 0 := by
        unfold caps Ix.Kernel.nativeCapsAt at he
        split at he
        · simp only [InductiveShape.withSort_nIdx, Bool.and_eq_true, beq_iff_eq] at he
          exact he.1.1
        · exact nomatch he
      have hcvEq : cvS = cvTa := by
        rcases hSt with rfl | ⟨_, _, hne⟩
        · rfl
        · exact absurd hnIdx0 hne
      rw [hnp, hcvEq]
      exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right p₀.nP p₀.nIdx) (by rw [hstripT]; rfl)
  have hctors_names : ctorsA.map (·.1.name) = p₀.ctors.map (·.1.name) := by
    rw [← hp_ctors]
    apply List.ext_getElem
    · simp [hlenA]
    · intro j h1 h2
      simp only [List.getElem_map]
      have hj : j < p.ctors.length := by simpa using h2
      exact (hallC j p.ctors[j] ctorsA[j] (List.getElem?_eq_getElem hj)
        (List.getElem?_eq_getElem (by omega))).2.choose_spec.2.names.1
  have hctors_nodup : (ctorsA.map (·.1.name)).Nodup := by rw [hctors_names]; exact hnd₀
  have hctor_info_facts : ∀ (j : Nat) (hj : j < ctorsA.length),
      envF.find? ctorsA[j].1.name = none ∧
      env.find? ctorsA[j].1.name = none ∧
      ctorsA[j].1.name ≠ cvS.name ∧
      Ix.Kernel.reservedBasisNames.contains ctorsA[j].1.name = false ∧
      ctorsA[j].1.name.isProjFnShape = false := by
    intro j hj
    have hspec := Classical.choose_spec (hctorBuilt j hj)
    have hrun := hspec.2.2.2.1
    rw [hspec.1] at hrun
    have hfrF : envF.find? ctorsA[j].1.name = none := Option.isNone_iff_eq_none.mp hrun.1
    have hne : ctorsA[j].1.name ≠ cvS.name := by
      intro heq
      rw [heq] at hfrF
      have hself := Ix.Kernel.Env.find?_cons_self (.indInfo cvS caps) env
      change envF.find? cvS.name = some _ at hself
      rw [hfrF] at hself; exact nomatch hself
    have hfrE : env.find? ctorsA[j].1.name = none := by
      simpa [envF, Ix.Kernel.Env.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal,
        show cvS.name ≠ ctorsA[j].1.name from hne.symm] using hfrF
    exact ⟨hfrF, hfrE, hne, hrun.2.1, hrun.2.2.1⟩
  -- Shared builder given `tables`
  have buildRecord : ∀ (tables : List (ProjTable md)),
      env₂ = envAfterTables ⟨p.cvT.levelParams, p.nP, p.resSort, p.isProp, p.large,
        [⟨cvS, rawFormerTy, caps, p.nIdx, .zero, ctorSpecs⟩], [], tables⟩ env →
      (∀ tbl ∈ tables,
        (Ix.Kernel.consSumCtors p.nP ctorsA envF).find? (Ix.Kernel.projTableName p.cvT.name) = none ∧
        tbl.structName = p.cvT.name ∧
        tbl.bodies.size = tbl.numFields ∧
        (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
          b.hasFvar = false ∧ b.allLevelParamsDefined tbl.levelParams = true ∧
          b.constsResolve (Ix.Kernel.consSumCtors p.nP ctorsA envF) = true ∧
          b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
        (∀ i, i < tbl.numFields →
          Ix.Kernel.TowerHead (Ix.Kernel.consSumCtors p.nP ctorsA envF) (tbl.entry i) ∧
          TowerO5 (tbl.entry i))) →
      (tables.map fun tbl => (ConstantInfo.projInfo tbl).name).Nodup →
      UniformBlockRecord J env
        ⟨p.cvT.levelParams, p.nP, p.resSort, p.isProp, p.large,
          [⟨cvS, rawFormerTy, caps, p.nIdx, .zero, ctorSpecs⟩], [], tables⟩ env₂ := by
    intro tables henv₂ htbls hndTbl
    let spec : UniformBlockSpec md :=
      ⟨p.cvT.levelParams, p.nP, p.resSort, p.isProp, p.large,
        [⟨cvS, rawFormerTy, caps, p.nIdx, .zero, ctorSpecs⟩], [], tables⟩
    have hflatMap : spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) =
        ctorsA.map (fun c => ConstantInfo.ctorInfo c.1 p.nP c.2) := by
      unfold UniformBlockSpec.flatCtors
      simp only [spec, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      apply List.ext_getElem
      · simp [ctorSpecs]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_mapIdx]
        have hspec := Classical.choose_spec (hctorBuilt i (by simpa [ctorSpecs] using h2))
        simp only [UniformBlockSpec.ctorInfo, hctorSpecs_get i (by simpa [ctorSpecs] using h2),
          hspec.1, hspec.2.1]
    have henvFormers : envAfterFormers spec env = envF := rfl
    have henvCtors : envAfterCtors spec env = Ix.Kernel.consSumCtors p.nP ctorsA envF := by
      unfold envAfterCtors
      rw [henvFormers, hflatMap, consSumCtors_eq_consInfos]
    have henvRecs : envAfterRecs spec env = Ix.Kernel.consSumCtors p.nP ctorsA envF := by
      unfold envAfterRecs; rw [henvCtors]; rfl
    have hmemFlat : ∀ e ∈ spec.flatCtors,
        ∃ (j : Nat) (hj : j < ctorsA.length),
          e.1 = 0 ∧ e.2.2 = Classical.choose (hctorBuilt j hj) := by
      intro e he
      unfold UniformBlockSpec.flatCtors at he
      simp only [spec, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at he
      obtain ⟨j, hj⟩ := List.getElem?_of_mem he
      have hjL : j < ctorSpecs.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
      have hjA : j < ctorsA.length := by omega
      rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hjL] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      subst hj
      exact ⟨j, hjA, rfl, hctorSpecs_get j hjA⟩
    have hblkInfos : blockInfos spec =
        (.indInfo cvS caps :: ctorsA.map (fun c => ConstantInfo.ctorInfo c.1 p.nP c.2)) ++
        tables.map ConstantInfo.projInfo := by
      unfold blockInfos
      simp only [spec, UniformBlockSpec.memberInfo, List.map_cons, List.map_nil, List.append_nil]
      rw [hflatMap]; rfl
    refine
      { k_pos := Nat.zero_lt_one
        names_nodup := ?_
        names_fresh := ?_
        names_notReserved := ?_
        names_noOldTables := ?_
        member_lps := fun mem hmem => by
          obtain rfl := List.mem_singleton.mp hmem; exact hcvS_lps
        members_capsWF := fun mem hmem => by
          obtain rfl := List.mem_singleton.mp hmem; exact hcapsWF
        ctor_lps := fun e he => by
          obtain ⟨j, hj, -, hce⟩ := hmemFlat e he
          rw [hce]; exact (Classical.choose_spec (hctorBuilt j hj)).2.2.1
        formers_check := fun mem hmem => by
          obtain rfl := List.mem_singleton.mp hmem; exact hFormerRun
        ctors_check := fun e he => by
          obtain ⟨j, hj, -, hce⟩ := hmemFlat e he
          rw [henvFormers, hce]
          exact (Classical.choose_spec (hctorBuilt j hj)).2.2.2.1
        ctors_pos := fun e he => by
          obtain ⟨j, hj, h0, hce⟩ := hmemFlat e he
          rw [henvFormers, h0, hce]
          have htele := (Classical.choose_spec (hctorBuilt j hj)).2.2.2.2
          have hposCtx : spec.posCtx = ⟨[p.cvT.name], p.nP, [p.nIdx]⟩ := by
            simp [UniformBlockSpec.posCtx, UniformBlockSpec.memberNames,
              UniformBlockSpec.memberNIdxs, spec, hcvS_name]
          rw [hposCtx]
          refine ⟨htele, ?_⟩
          have hmf := htele.memberFree
          simp only [Bool.and_eq_true, List.all_eq_true]
          exact ⟨fun nf hnf => by simpa [spec, UniformBlockSpec.memberNames, hcvS_name] using hmf.1 nf hnf,
            fun a ha => by simpa [spec, UniformBlockSpec.memberNames, hcvS_name] using hmf.2 a ha⟩
        recs_check := fun _ h => nomatch h
        recs_wf := fun _ h => nomatch h
        recs_rules_ok := fun _ h => nomatch h
        tables_ok := fun tbl htbl => by
          obtain ⟨_, hst, hsz, hbod, hhd⟩ := htbls tbl htbl
          rw [henvRecs]
          exact ⟨by rw [hst]; exact hTfresh_p, hsz, hbod, hhd⟩
        env_eq := henv₂ }
    · -- names_nodup
      rw [hblkInfos, List.map_append, List.nodup_append]
      refine ⟨?_, by simpa [List.map_map, Function.comp_def] using hndTbl, ?_⟩
      · simp only [List.map_cons, List.nodup_cons, List.map_map, Function.comp_def,
          ConstantInfo.name, ConstantInfo.toConstantVal]
        refine ⟨fun hmem => ?_, by simpa [List.map_map, Function.comp_def] using hctors_nodup⟩
        obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hmem
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
        have hjL : j < ctorsA.length := (List.getElem?_eq_some_iff.mp hj).1
        have hce : ctorsA[j] = c := by rw [List.getElem?_eq_getElem hjL] at hj; exact Option.some.inj hj
        subst hce
        exact (hctor_info_facts j hjL).2.2.1 hcn
      · intro k₁ hk₁ k₂ hk₂ heq
        subst heq
        obtain ⟨ciT, hciT, rfl⟩ := List.mem_map.mp hk₂
        obtain ⟨tbl, htbl, rfl⟩ := List.mem_map.mp hciT
        obtain ⟨hfrT, hst, -, -, -⟩ := htbls tbl htbl
        have htname : (ConstantInfo.projInfo tbl).name = Ix.Kernel.projTableName p.cvT.name := by
          simp [ConstantInfo.name, ConstantInfo.toConstantVal, hst]
        rw [htname] at hk₁
        rcases List.mem_cons.mp hk₁ with h1 | h1
        · have h1' : cvS.name = Ix.Kernel.projTableName p.cvT.name := h1.symm
          rw [hcvS_name, hp_cvT] at h1'
          exact Ix.Kernel.Semantics.ne_projTableName_of_shape hTsh p₀.cvT.name h1'
        · obtain ⟨c, hc, hcn⟩ := List.mem_map.mp h1
          obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hc₀
          have hjL : j < ctorsA.length := (List.getElem?_eq_some_iff.mp hj).1
          have hce : ctorsA[j] = c₀ := by rw [List.getElem?_eq_getElem hjL] at hj; exact Option.some.inj hj
          subst hce
          exact Ix.Kernel.Semantics.ne_projTableName_of_shape (hctor_info_facts j hjL).2.2.2.2
            p.cvT.name hcn
    · -- names_fresh
      intro c hc
      rw [hblkInfos] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1
        · show env.find? cvS.name = none; rw [hcvS_name]; exact hTfresh_p
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hc₀
          have hjL : j < ctorsA.length := (List.getElem?_eq_some_iff.mp hj).1
          have hce : ctorsA[j] = c₀ := by rw [List.getElem?_eq_getElem hjL] at hj; exact Option.some.inj hj
          subst hce
          exact (hctor_info_facts j hjL).2.1
      · obtain ⟨tbl, htbl, rfl⟩ := List.mem_map.mp h2
        obtain ⟨hfrT, hst, -, -, -⟩ := htbls tbl htbl
        have hfrF := Ix.Kernel.consSumCtors_find?_none hfrT
        show env.find? (Ix.Kernel.projTableName tbl.structName) = none
        rw [hst]
        have hne : cvS.name ≠ Ix.Kernel.projTableName p.cvT.name := by
          rw [hcvS_name, hp_cvT]; exact Ix.Kernel.Semantics.ne_projTableName_of_shape hTsh p₀.cvT.name
        simpa [envF, Ix.Kernel.Env.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal, hne] using hfrF
    · -- names_notReserved
      intro c hc
      rw [hblkInfos] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact hFormerRun.2.1
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hc₀
          have hjL : j < ctorsA.length := (List.getElem?_eq_some_iff.mp hj).1
          have hce : ctorsA[j] = c₀ := by rw [List.getElem?_eq_getElem hjL] at hj; exact Option.some.inj hj
          subst hce
          exact (hctor_info_facts j hjL).2.2.2.1
      · obtain ⟨tbl, htbl, rfl⟩ := List.mem_map.mp h2
        exact Ix.Kernel.reservedBasisNames_contains_auxKey tbl.structName .projTable
    · -- names_noOldTables
      intro c hc T' cv' caps' hf'
      rw [hblkInfos] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact Ix.Kernel.Semantics.ne_projTableName_of_shape hFormerRun.2.2.1 T'
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hc₀
          have hjL : j < ctorsA.length := (List.getElem?_eq_some_iff.mp hj).1
          have hce : ctorsA[j] = c₀ := by rw [List.getElem?_eq_getElem hjL] at hj; exact Option.some.inj hj
          subst hce
          exact Ix.Kernel.Semantics.ne_projTableName_of_shape (hctor_info_facts j hjL).2.2.2.2 T'
      · obtain ⟨tbl, htbl, rfl⟩ := List.mem_map.mp h2
        obtain ⟨-, hst, -, -, -⟩ := htbls tbl htbl
        intro heq
        have hT'eq : tbl.structName = T' := Ix.Kernel.projTableName_inj heq
        rw [hst] at hT'eq
        rw [← hT'eq, hTfresh_p] at hf'
        exact nomatch hf'
  -- Dispatch the two table branches
  rcases htblCase with ⟨-, tables, rfl, henv₂⟩ | ⟨cA, sorts, tbl, hctorsEq, hsortssEq, hnIdx0,
      hst, htlps, htnP, htc, htnF, htrs, htgd, htoff, hsz, hbod, hfrTbl, henv₂⟩
  · exact ⟨_, buildRecord [] henv₂ (fun _ h => nomatch h) List.nodup_nil⟩
  · have hctorsLen1 : ctorsA.length = 1 := by rw [hctorsEq]; rfl
    have hpCtorsLen1 : p.ctors.length = 1 := by omega
    have hcvSEq : cvS = cvTa := by
      rcases hSt with rfl | ⟨_, _, hne⟩
      · rfl
      · exact absurd (hp_nIdx ▸ hnIdx0) hne
    have hCtor0 : SumCtorRunJ J.toJudgements envF envF p.cvT.name p.cvT.levelParams
        p.nP p.nIdx p.resSort p.isProp p.large (p.ctors[0]'(by omega)).1 cA.2 cvTa cA.1 sorts := by
      have h0 := hallC 0 (p.ctors[0]'(by omega)) cA (List.getElem?_eq_getElem (by omega))
        (by rw [hctorsEq]; rfl)
      obtain ⟨hnF0, sorts', hs', hr'⟩ := h0
      rw [hsortssEq] at hs'
      obtain rfl := Option.some.inj hs'
      rw [← hnF0] at hr'
      exact hr'
    have hspecEq : env₂ = envAfterTables
        ⟨p.cvT.levelParams, p.nP, p.resSort, p.isProp, p.large,
          [⟨cvS, rawFormerTy, caps, p.nIdx, .zero, ctorSpecs⟩], [], [tbl]⟩ env := by
      rw [henv₂]
      unfold envAfterTables envAfterRecs envAfterCtors envAfterFormers UniformBlockSpec.flatCtors
      simp only [List.map_nil, consInfos_nil, List.map_cons, consInfos_cons, List.mapIdx_cons,
        List.mapIdx_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hfm : (ctorSpecs.mapIdx fun j c => (0, j, c)).map
            (fun e => UniformBlockSpec.ctorInfo p.nP e.2.2) =
          [ConstantInfo.ctorInfo cA.1 p.nP cA.2] := by
        apply List.ext_getElem
        · simp [ctorSpecs, hctorsEq]
        · intro i h1 h2
          have hi0 : i = 0 := by simp at h2; omega
          subst hi0
          simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_cons_zero]
          have hsp := Classical.choose_spec (hctorBuilt 0 (by omega))
          have hc0 : ctorsA[0]'(by omega) = cA := by simp [hctorsEq]
          dsimp only [UniformBlockSpec.ctorInfo]
          rw [hctorSpecs_get 0 (by omega), hsp.1, hsp.2.1, hc0]
      rw [hfm, hctorsEq]
      rfl
    refine ⟨_, buildRecord [tbl] hspecEq ?_ (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)⟩
    intro tbl' htbl'
    obtain rfl := List.mem_singleton.mp htbl'
    refine ⟨hfrTbl, hst, by rw [htnF]; exact hsz, fun i b hb => by rw [htlps, htnP]; exact hbod i b hb, ?_⟩
    intro i hi
    have hTnotC : p.cvT.name ≠ cA.1.name := by
      have h0 := (hctor_info_facts 0 (by omega)).2.2.1
      have hc0 : ctorsA[0]'(by omega) = cA := by simp [hctorsEq]
      rw [hc0, hcvS_name] at h0; exact h0.symm
    have hfindC : (Ix.Kernel.consSumCtors p.nP ctorsA envF).find? cA.1.name =
        some (.ctorInfo cA.1 p.nP cA.2) := by
      rw [hctorsEq]
      exact Ix.Kernel.Env.find?_cons_self _ _
    have hfindT : (Ix.Kernel.consSumCtors p.nP ctorsA envF).find? p.cvT.name =
        some (.indInfo cvS caps) := by
      rw [hctorsEq]
      simp only [Ix.Kernel.consSumCtors, Ix.Kernel.Env.find?_cons]
      rw [if_neg (fun h => hTnotC h.symm), ← hcvS_name]
      exact Ix.Kernel.Env.find?_cons_self _ _
    obtain ⟨-, ⟨cbs, es, hstripC, hesLen⟩, fvsP, crest, tfvs', trest', xFvs, idxArgs,
      -, -, -, -, -, -, -, hfs⟩ := hCtor0
    have hesNil : es = [] := List.eq_nil_of_length_eq_zero (hesLen.trans hnIdx0)
    rw [hesNil, List.append_nil] at hstripC
    have hstripT' : cvS.type.stripPis p.nP = some (bsT, .sort p.resSort) := by
      have hnp0 : p₀.nP + p₀.nIdx = p.nP := by rw [← hp_nP, ← hp_nIdx, hnIdx0, Nat.add_zero]
      rw [hcvSEq, hp_resSort, ← hnp0]
      exact hstripT
    have hcA_lps : cA.1.levelParams = p.cvT.levelParams := by
      have hsp := (Classical.choose_spec (hctorBuilt 0 (by omega)))
      have hc0 : ctorsA[0]'(by omega) = cA := by simp [hctorsEq]
      have hlp := hsp.2.2.1
      rw [hsp.1, hc0] at hlp
      exact hlp
    refine ⟨?_, ?_⟩
    · -- TowerHead
      refine ⟨by rw [ProjTable.entry, hst, ← hcvS_name]; exact hFormerRun.2.1,
        by rw [ProjTable.entry, htc]
           have h0 := (hctor_info_facts 0 (by omega)).2.2.2.1
           have hc0 : ctorsA[0]'(by omega) = cA := by simp [hctorsEq]
           rwa [hc0] at h0,
        hi,
        ⟨cvS, caps, by rw [ProjTable.entry, hst]; exact hfindT,
          by rw [ProjTable.entry, htlps]; exact hcvS_lps,
          bsT, by rw [ProjTable.entry, htnP, htrs]; exact hstripT'⟩,
        ⟨cA.1, by rw [ProjTable.entry, htc, htnP, htnF]; exact hfindC,
          by rw [ProjTable.entry, htlps]; exact hcA_lps,
          cbs, by
            rw [ProjTable.entry, htnP, htnF, hst, htlps]
            simpa [Ix.Kernel.structPsAt, Nat.add_comm] using hstripC⟩,
        Or.inl (by rw [ProjTable.entry, htoff]; exact Nat.le_refl 1)⟩
    · -- TowerO5
      unfold TowerO5
      simp only [ProjTable.entry, htrs, htgd]
      exact structProjGuards_o5 (hp_isProp.trans (by rw [hp_resSort])) hfs i (by omega)

/-- Instantiation of `declNativeNoRecRunJ_uniformBlockRecord` at `rulesJW`. -/
theorem declNativeNoRecRunJ_uniformBlockRecord_rulesJW {env env₂ : Env md}
    {p₀ : NativeParts md} (hrecog : NativeRecog p₀)
    (h : DeclNativeNoRecRunJ rulesJ env p₀ env₂) :
    ∃ spec : UniformBlockSpec md, UniformBlockRecord (rulesJW (md := md)) env spec env₂ :=
  declNativeNoRecRunJ_uniformBlockRecord judgeFrames_rulesJ
    (fun _ _ _ => Ix.Kernel.Rules.Red.refl) hrecog h

/-- Instantiation of `declNativeNoRecRunJ_uniformBlockRecord` at `rulesJNDW`. -/
theorem declNativeNoRecRunJ_uniformBlockRecord_rulesJNDW {env env₂ : Env md}
    {p₀ : NativeParts md} (hrecog : NativeRecog p₀)
    (h : DeclNativeNoRecRunJ rulesJND env p₀ env₂) :
    ∃ spec : UniformBlockSpec md, UniformBlockRecord (rulesJNDW (md := md)) env spec env₂ :=
  declNativeNoRecRunJ_uniformBlockRecord
    (fun e => ⟨(judgeFrames_rulesJ e).annot_syntax, (judgeFrames_rulesJ e).annot_wscoped,
      (judgeFrames_rulesJ e).annot_bounded, (judgeFrames_rulesJ e).annot_leaves⟩)
    (fun _ _ _ => Ix.Kernel.Rules.Red.refl) hrecog h

/-- Instantiation of `declNativeNoRecRunJ_uniformBlockRecord` for `NativeAtRunJ` at `rulesJW`. -/
theorem nativeAtRunJ_uniformBlockRecord_rulesJW {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat}
    (h : NativeAtRunJ rulesJ env block nP env₂) :
    ∃ spec : UniformBlockSpec md, UniformBlockRecord (rulesJW (md := md)) env spec env₂ := by
  obtain ⟨_, p₀, hdp, hN⟩ := h
  exact declNativeNoRecRunJ_uniformBlockRecord_rulesJW (nativeRecog_at hdp) hN

/-- Instantiation of `declNativeNoRecRunJ_uniformBlockRecord` for `NativeAtRunJ` at `rulesJNDW`. -/
theorem nativeAtRunJ_uniformBlockRecord_rulesJNDW {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat}
    (h : NativeAtRunJ rulesJND env block nP env₂) :
    ∃ spec : UniformBlockSpec md, UniformBlockRecord (rulesJNDW (md := md)) env spec env₂ := by
  obtain ⟨_, p₀, hdp, hN⟩ := h
  exact declNativeNoRecRunJ_uniformBlockRecord_rulesJNDW (nativeRecog_at hdp) hN

end NativeAsUniformRecord

end Ix.Kernel.Model.Uniform
