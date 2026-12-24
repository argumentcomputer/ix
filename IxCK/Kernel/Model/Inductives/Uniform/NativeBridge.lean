module

public import IxCK.Kernel.Model.FoldU
public import IxCK.Kernel.Model.FoldLate
public import IxCK.Kernel.Model.Inductives.NativeAt
public import IxCK.Kernel.Model.Inductives.Uniform.BlockSound
public import IxCK.Kernel.Model.Inductives.Uniform.PosTeleAcc
import IxCK.Kernel.Model.Inductives.FixChainFacts
import IxCK.Kernel.Model.Inductives.FixAssemblyKit
import IxCK.Kernel.Model.Inductives.SumStageFormer
import IxCK.Kernel.Verify.EnvGuards
import IxCK.Kernel.Verify.Inductives.StructWF
import IxCK.Kernel.Verify.Inductives.FixInv

@[expose] public section

/-!
# Additive Native-Route Bridge to `EnvModelU` and `EnvModelNU`

Purely additive bridge (`IxCK/Kernel/Model/Inductives/Uniform/NativeBridge.lean`)
connecting IxCK / IxVM-A's existing 1-type native inductive route
(`declNativeCoreJ`, `NativeAtRunJ`, `DeclNativeRecLateRunJ`) and the uniform
inductive installer (`UniformBlockChecked`, `UniformRecsChecked`) into a single
unified fold invariant `EnvModelNU V μ env R`:

1. **General `EnvModelU` transport (`denoteMeta_of_modelExt_envExt`,
   `EnvModelU.transportEx`)**: transfers recorded `lfpBlocks`, `LfpStored`,
   `LfpReads`, `LfpCtorReads`, and `LfpOwn` across any `EnvExt` + `ModelExt`
   step, exposing pending exemptions `ex'` for newly added inductives.
2. **Unified fold invariant (`EnvModelNU`)**: combines `EnvModelU V μ env`,
   `ThmValOk u.mp`, `∀ fam, R fam → NativeFamOk u.mp fam`, and
   `EtaFamiliesClosed env`, with drop-in step theorems for:
   - `EnvModelNU.empty`, `.toT`, `.toTU`, `.toN`, `.step`, `.stepReg`
   - `EnvModelNU.declRunJ_ofCons` (value / non-inductive single-cons steps)
   - `EnvModelNU.basisStep` (all 6 pinned basis blocks via `basisStepExtU`)
   - `EnvModelNU.late` (late recursors via `declNativeRecLateJ` + `EnvModelU.ofCons`)
   - `EnvModelNU.modeledBlock` (`UniformBlockChecked rulesJW`)
   - `EnvModelNU.modeledRecs` (`UniformRecsChecked rulesJW`)
3. **1-member `LfpDatum` registration for native blocks (`EnvModelNU.nativeCore`
   and `EnvModelNU.nativeAt`)**: builds the 1-member `LfpDatum` directly from
   `declNativeCoreJ`'s `NativeFamAt` + real-field `ChainFacts` (obtained via
   `fixChainFactsJ` at the 1-cons former model `mp₁`), discharging `LfpClause`,
   `LfpStored`, `LfpReads`, `LfpCtorReads`, and `LfpOwn` (covering both direct
   and alias formers under `AliasFormerGuard`) and registering via
   `EnvModelUEx.addLfpEx`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  IndCaps RecRule ProjEntry ProjTable EnvExt NativeParts InductiveShape RecFieldKind
  EtaFamiliesClosed BinderMeta openPisAtFvars Declaration BasisKind)

universe w

/-! ## Part 1: `EnvExt` + `ModelExt` `denoteMeta` transfer and `EnvModelU.transportEx` -/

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

/-- `ConstsBound` strengthened with `(env₀.find? s).isSome = true` on `.proj s i e`
so `findProj?_eq_of_envExt` applies at projection nodes. -/
def ConstsBoundP (env₀ : Env md) : Expr md → Prop
  | .const n _ => (env₀.find? n).isSome = true
  | .app f a => ConstsBoundP env₀ f ∧ ConstsBoundP env₀ a
  | .lam ty b _ => ConstsBoundP env₀ ty ∧ ConstsBoundP env₀ b
  | .forallE ty b _ => ConstsBoundP env₀ ty ∧ ConstsBoundP env₀ b
  | .letE t v b _ => ConstsBoundP env₀ t ∧ ConstsBoundP env₀ v ∧ ConstsBoundP env₀ b
  | .proj s _ e => (env₀.find? s).isSome = true ∧ ConstsBoundP env₀ e
  | .fvar _ ty => ConstsBoundP env₀ ty
  | _ => True

theorem constsBoundP_of_constsResolve {env₀ : Env md} :
    ∀ e : Expr md, e.constsResolve env₀ = true → ConstsBoundP env₀ e
  | .bvar _, _ => trivial
  | .sort _, _ => trivial
  | .lit _, _ => trivial
  | .const _ _, h => by simpa [Expr.constsResolve, ConstsBoundP] using h
  | .fvar _ ty, h => constsBoundP_of_constsResolve ty (by simpa [Expr.constsResolve] using h)
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsBoundP_of_constsResolve f h.1, constsBoundP_of_constsResolve a h.2⟩
  | .lam t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsBoundP_of_constsResolve t h.1, constsBoundP_of_constsResolve b h.2⟩
  | .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsBoundP_of_constsResolve t h.1, constsBoundP_of_constsResolve b h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsBoundP_of_constsResolve t h.1.1, constsBoundP_of_constsResolve v h.1.2,
      constsBoundP_of_constsResolve b h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨h.1, constsBoundP_of_constsResolve e h.2⟩

theorem ConstsBoundP.instantiate1 {env₀ : Env md} {v : Expr md}
    (hv : ConstsBoundP env₀ v) :
    ∀ (e : Expr md) (d : Nat), ConstsBoundP env₀ e → ConstsBoundP env₀ (e.instantiate1 v d)
  | .bvar i, d, _ => by
    rw [Expr.instantiate1]; split
    · exact hv
    · split <;> trivial
  | .sort _, _, _ => trivial
  | .lit _, _, _ => trivial
  | .const _ _, _, h => h
  | .fvar _ _, _, h => h
  | .app f a, d, h => ⟨ConstsBoundP.instantiate1 hv f d h.1, ConstsBoundP.instantiate1 hv a d h.2⟩
  | .lam t b _, d, h => ⟨ConstsBoundP.instantiate1 hv t d h.1, ConstsBoundP.instantiate1 hv b (d + 1) h.2⟩
  | .forallE t b _, d, h => ⟨ConstsBoundP.instantiate1 hv t d h.1, ConstsBoundP.instantiate1 hv b (d + 1) h.2⟩
  | .letE t v' b _, d, h =>
    ⟨ConstsBoundP.instantiate1 hv t d h.1, ConstsBoundP.instantiate1 hv v' d h.2.1,
      ConstsBoundP.instantiate1 hv b (d + 1) h.2.2⟩
  | .proj _ _ e, d, h => ⟨h.1, ConstsBoundP.instantiate1 hv e d h.2⟩

theorem uInstPisWith_constsBoundP {env₀ : Env md} :
    ∀ {args : List (Expr md)} {e e' : Expr md},
      (∀ a ∈ args, ConstsBoundP env₀ a) → ConstsBoundP env₀ e →
      uInstPisWith args e = some e' → ConstsBoundP env₀ e'
  | [], _, _, _, he, h => by
    simp only [uInstPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, .forallE _ b _, _, ha, he, h =>
    uInstPisWith_constsBoundP (fun x hx => ha x (.tail _ hx))
      (ConstsBoundP.instantiate1 (ha a (.head _)) b 0 he.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h
  | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

theorem uReplaceApps_constsBoundP {env₀ : Env md}
    {f : Key md → List Level → Option (Expr md)}
    (hf : ∀ c us r, f c us = some r → ConstsBoundP env₀ r) (b n : Nat) :
    ∀ {e : Expr md}, ConstsBoundP env₀ e → ConstsBoundP env₀ (uReplaceApps f b n e)
  | .bvar _, _ => trivial
  | .fvar _ _, h => h
  | .sort _, _ => trivial
  | .lit _, _ => trivial
  | .const c us, h => by
    simp only [uReplaceApps]
    cases hu : uAppHole? f b n (.const c us) with
    | none => exact h
    | some r =>
      simp only [uAppHole?, Option.bind_eq_some_iff] at hu
      obtain ⟨⟨c', us'⟩, _, hr⟩ := hu
      exact hf c' us' r hr
  | .app x y, h => by
    simp only [uReplaceApps]
    cases hu : uAppHole? f b n (.app x y) with
    | none => exact ⟨uReplaceApps_constsBoundP hf b n h.1, uReplaceApps_constsBoundP hf b n h.2⟩
    | some r =>
      simp only [uAppHole?, Option.bind_eq_some_iff] at hu
      obtain ⟨⟨c', us'⟩, _, hr⟩ := hu
      exact hf c' us' r hr
  | .lam t body _, h => ⟨uReplaceApps_constsBoundP hf b n h.1, uReplaceApps_constsBoundP hf b n h.2⟩
  | .forallE t body _, h => ⟨uReplaceApps_constsBoundP hf b n h.1, uReplaceApps_constsBoundP hf b n h.2⟩
  | .letE t v body _, h =>
    ⟨uReplaceApps_constsBoundP hf b n h.1, uReplaceApps_constsBoundP hf b n h.2.1,
      uReplaceApps_constsBoundP hf b n h.2.2⟩
  | .proj _ _ x, h => ⟨h.1, uReplaceApps_constsBoundP hf b n h.2⟩

theorem uNestPhs_constsBoundP (env₀ : Env md) (nP : Nat) :
    ∀ a ∈ uNestPhs (md := md) nP, ConstsBoundP env₀ a := by
  intro a ha
  unfold uNestPhs at ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  trivial

theorem uNestCanonCrest_constsBoundP {env₀ : Env md}
    {names : List (Key md)} {us : List Level} {nP : Nat} {e A : Expr md}
    (he : ConstsBoundP env₀ e) (hA : uNestCanonCrest names us nP e = some A) :
    ConstsBoundP env₀ A := by
  unfold uNestCanonCrest at hA
  simp only [Option.map_eq_some_iff] at hA
  obtain ⟨crest, hcr, rfl⟩ := hA
  refine uReplaceApps_constsBoundP (fun c vs r hr => ?_) 0 nP
    (uInstPisWith_constsBoundP (uNestPhs_constsBoundP env₀ nP) he hcr)
  simp only [uNestCanonSub] at hr
  split at hr
  · simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    trivial
  · exact nomatch hr

/-- Every successful `denoteMeta` reading of a `ConstsBoundP env₁` expression transfers
unchanged across any `EnvExt` + `ModelExt`. -/
theorem denoteMeta_of_modelExt_envExt {env₁ env₂ : Env md}
    {mp₁ : EnvModelM V μ env₁} {mp₂ : EnvModelM V μ env₂}
    (hext : EnvExt env₁ env₂) (hmext : ModelExt mp₁ mp₂) (φ : LevelParam → Nat) :
    ∀ (d : Nat) (e : Expr md), ConstsBoundP env₁ e →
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
    intro hcb
    simp only [ConstsBoundP, hf] at hcb; exact nomatch hcb
  | case6 d ty body m ihty ihbody =>
    intro hcb ea h
    obtain ⟨hb1, hb2⟩ := hcb
    have hcbB : ConstsBoundP env₁ (body.instantiate1 (.fvar d ty)) :=
      ConstsBoundP.instantiate1 (v := .fvar d ty) hb1 body 0 hb2
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv h
    rw [denoteMeta, ihty hb1 hta, ihbody hcbB hba]
    rfl
  | case7 d ty body m ihty ihbody =>
    intro hcb ea h
    obtain ⟨hb1, hb2⟩ := hcb
    have hcbB : ConstsBoundP env₁ (body.instantiate1 (.fvar d ty)) :=
      ConstsBoundP.instantiate1 (v := .fvar d ty) hb1 body 0 hb2
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_lam_inv h
    rw [denoteMeta, ihty hb1 hta, ihbody hcbB hba]
    rfl
  | case8 d f a ihf iha =>
    intro hcb ea h
    obtain ⟨hb1, hb2⟩ := hcb
    obtain ⟨fa, aa, hf', ha', rfl⟩ := denoteMeta_app_inv h
    rw [denoteMeta, ihf hb1 hf', iha hb2 ha']
    rfl
  | case9 d ty val body =>
    intro _ ea h; rw [denoteMeta] at h; exact nomatch h
  | case10 d sn i e0 ihe =>
    intro hcb ea h
    obtain ⟨hsn, hbe⟩ := hcb
    rw [denoteMeta] at h ⊢
    cases hde : denoteMeta mp₁.base2.acval env₁ φ d e0 with
    | none => simp [hde] at h
    | some ea0 =>
      rw [hde] at h
      rw [ihe hbe hde]
      rw [findProj?_eq_of_envExt hext mp₂.base2.proj_ok hsn i]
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

/-- Any `EnvExt` preserves `uNestContainer` for every already-recorded LFP block member,
because `uNestContainer` looks up only the member itself and the constructor names in
`caps.ctors`, all of which are already stored in `env₁`. -/
theorem uNestContainer_eq_of_envExt {env₁ env₂ : Env md}
    (u : EnvModelU V μ env₁) (hext : EnvExt env₁ env₂)
    {D : LfpDatum V md} (hD : D ∈ u.lfpBlocks) {c : Nat} (hc : c < D.k) :
    uNestContainer env₂ (D.member c) = uNestContainer env₁ (D.member c) := by
  obtain ⟨cv, caps, hf⟩ := (u.lfp_ok D hD).2.1.2.1 c hc
  obtain ⟨hclen, hctors, _⟩ := (u.lfpCover.own D hD).capsCtors c hc cv caps hf
  have hwid := u.lfpCover.wid D hD
  unfold uNestContainer
  rw [hf, hext.find hf]
  dsimp only
  congr 1
  have hfm : ∀ {α β : Type} {f g : α → Option β} {l : List α},
      (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
    intro α β f g l hfg
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filterMap_cons, hfg a (.head _), ih (fun x hx => hfg x (.tail _ hx))]
  refine hfm fun nm hnm => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnm
  have hjN : j < D.nctors c := by omega
  have hget : caps.ctors[j] = D.ctorName c j := by
    have := hctors j hjN
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  rw [hget]
  obtain ⟨cvC, nP, nF, hfC⟩ := (u.lfp_ok D hD).2.1.2.2 c (hwid.symm ▸ hc) j hjN
  simp only [uCtorLook, hfC, hext.find hfC]

/-- **General `EnvModelU` transport into `EnvModelUEx`**: transports `u : EnvModelU V μ env₁`
across any `EnvExt` + `ModelExt` step to `env₂`, exposing pending exemptions `ex'` for
any freshly added inductives. -/
def EnvModelU.transportEx {env₁ env₂ : Env md} (u : EnvModelU V μ env₁)
    (mp₂ : EnvModelM V μ env₂) (hext : EnvExt env₁ env₂) (hmext : ModelExt u.mp mp₂)
    (ex' : List (Key md))
    (hback : ∀ n cv caps, env₂.find? n = some (.indInfo cv caps) → n ∉ ex' →
      n ≠ Ix.Kernel.quotName → env₁.find? n = some (.indInfo cv caps))
    (hex' : ∀ n ∈ ex', env₁.find? n = none) :
    EnvModelUEx V μ env₂ ex' :=
  u.transport mp₂
    (fun _ _ hf _ => hext.find hf)
    (fun n _ hf _ => (modelExt_find?_isSome_and_acval hmext n (by rw [hf]; rfl)).2)
    (fun _ cv _ hf ψ _ hta =>
      denoteMeta_of_modelExt_envExt hext hmext ψ 0 cv.type
        (constsBoundP_of_constsResolve _
          (u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1) hta)
    (fun _ cv _ _ hf ψ _ hta =>
      denoteMeta_of_modelExt_envExt hext hmext ψ 0 cv.type
        (constsBoundP_of_constsResolve _
          (u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1) hta)
    (fun _ cv _ _ hf _ A hA ψ d _ hta =>
      denoteMeta_of_modelExt_envExt hext hmext ψ d A
        (uNestCanonCrest_constsBoundP
          (constsBoundP_of_constsResolve _
            (u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1) hA) hta)
    (fun _ cv _ hf nP ty hty ψ d _ hta =>
      denoteMeta_of_modelExt_envExt hext hmext ψ d ty
        (uInstPisWith_constsBoundP (uNestPhs_constsBoundP env₁ nP)
          (constsBoundP_of_constsResolve _
            (u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1) hty) hta)
    (fun n cv caps hf hnex hq => ⟨hback n cv caps hf hnex hq, List.not_mem_nil⟩)
    (fun n hn => Or.inr (hex' n hn))
    (fun _ hD _ hc => uNestContainer_eq_of_envExt u hext hD hc)

/-- Exposed single-cons `EnvModelU` transport (identical to `EnvModelU.ofCons`, exposed so
`(u.ofConsNB mp₂ ...).mp` reduces definitionally to `mp₂`). -/
def EnvModelU.ofConsNB {env : Env md} (u : EnvModelU V μ env) {c₀ : ConstantInfo md}
    (mp₂ : EnvModelM V μ ⟨c₀ :: env.consts⟩) (hext : ModelExt u.mp mp₂)
    (hfresh : env.find? c₀.name = none)
    (hntc : ∀ tbl, c₀ ≠ .projInfo tbl)
    (hnind : ∀ cv caps, c₀ ≠ .indInfo cv caps)
    (hnctor : ∀ cv nP nF, c₀ ≠ .ctorInfo cv nP nF) :
    EnvModelU V μ ⟨c₀ :: env.consts⟩ :=
  have hag : ∀ k, (env.find? k).isSome = true → mp₂.base2.acval k = u.mp.base2.acval k :=
    fun k hk => (modelExt_find?_isSome_and_acval hext k hk).2
  have hext3 := basisInstallRun_ext (bs := [c₀]) ⟨Option.isNone_iff_eq_none.mpr hfresh, rfl⟩
    (fun c hc tbl => by rcases List.mem_singleton.mp hc with rfl; exact hntc tbl)
  have hF : FindPreserved env ⟨c₀ :: env.consts⟩ := hext3.1
  have hG : LitGuardsMono env ⟨c₀ :: env.consts⟩ := hext3.2.1
  have hP : ∀ (sn : Key md) (i : Nat), env.findProj? sn i = none →
      (⟨c₀ :: env.consts⟩ : Env md).findProj? sn i = none := hext3.2.2
  have hent : ∀ C : Key md, uCtorEntry C c₀ = none := by
    intro C
    cases c₀ with
    | ctorInfo cv nP nF => exact absurd rfl (hnctor cv nP nF)
    | _ => rfl
  u.transport mp₂
    (fun _ _ hf _ => hF hf)
    (fun n _ hf _ => hag n (by rw [hf]; rfl))
    (fun _ cv _ hf ψ _ hta => by
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun _ cv _ _ hf ψ _ hta => by
      have hcb := constsBound_of_constsResolve _
        ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) 0 cv.type hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP 0 cv.type hcb hta)
    (fun _ cv _ _ hf _ B hB ψ d _ hta => by
      have hcb := uNestCanonCrest_constsBound
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hB
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d B hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d B hcb hta)
    (fun _ cv _ hf nP ty hty ψ d _ hta => by
      have hcb := uInstPisWith_constsBound (uNestPhs_constsBound nP)
        (constsBound_of_constsResolve _
          ((u.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hf)).2.2.1)) hty
      rw [denoteMeta_acval_congr (fun k hk => (hag k hk).symm) d ty hcb] at hta
      exact denoteMeta_envExtend_mono hF hG hP d ty hcb hta)
    (fun _ cv caps hf _ _ => by
      rw [Ix.Kernel.Env.find?_cons] at hf
      split at hf
      · exact absurd (Option.some.inj hf) (hnind cv caps)
      · exact ⟨hf, List.not_mem_nil⟩)
    (fun _ hn => nomatch hn)
    (fun D hD c hc => by
      obtain ⟨cv, caps, hf⟩ := (u.lfp_ok D hD).2.1.2.1 c hc
      exact uNestContainer_cons hfresh (by rw [hf]; rfl) (hent _))

end EnvModelUTransport

/-! ## Part 2: Unified fold invariant `EnvModelNU` and non-native steps -/

section EnvModelNUSection

/-- **Unified fold invariant combining `EnvModelU` and the `NativeFam` registry**:
carries one uniform model `u : EnvModelU V μ env` whose stored theorem values read,
every registered native family `R fam` is well-formed at `u.mp`, and the η families
are closed. Drop-in replacement for `EnvModelN` supporting both native blocks
(including late recursors) and checked uniform mutual/nested inductive blocks. -/
def EnvModelNU (V : Type w) [SetTheory V] (μ : CheckMode) (env : Env md)
    (R : NativeFam md → Prop) : Prop :=
  (∃ u : EnvModelU V μ env, ThmValOk u.mp ∧ ∀ fam, R fam → NativeFamOk u.mp fam) ∧
    EtaFamiliesClosed env

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- The empty environment, with no family registered. -/
theorem EnvModelNU.empty (V : Type w) [SetTheory V] (μ : CheckMode) :
    EnvModelNU (md := md) V μ Env.empty (fun _ => False) :=
  ⟨⟨EnvModelU.empty V μ, ThmValOk.empty _, fun _ h => h.elim⟩, EtaFamiliesClosed.empty⟩

/-- Project `EnvModelNU` to `EnvModelT`. -/
theorem EnvModelNU.toT (V : Type w) [SetTheory V] {env : Env md} {R : NativeFam md → Prop}
    (h : EnvModelNU V μ env R) : EnvModelT V μ env :=
  let ⟨⟨u, hT, _⟩, hE⟩ := h
  ⟨⟨u.mp, hT⟩, hE⟩

/-- Project `EnvModelNU` to `EnvModelTU`. -/
theorem EnvModelNU.toTU (V : Type w) [SetTheory V] {env : Env md} {R : NativeFam md → Prop}
    (h : EnvModelNU V μ env R) : EnvModelTU V μ env :=
  let ⟨⟨u, hT, _⟩, hE⟩ := h
  ⟨⟨u, hT⟩, hE⟩

/-- Project `EnvModelNU` to `EnvModelN`. -/
theorem EnvModelNU.toN (V : Type w) [SetTheory V] {env : Env md} {R : NativeFam md → Prop}
    (h : EnvModelNU V μ env R) : EnvModelN V μ env R :=
  let ⟨⟨u, hT, hR⟩, hE⟩ := h
  ⟨⟨u.mp, hT, hR⟩, hE⟩

/-- Generic `EnvModelU`-extending step keeping the `NativeFam` registry. -/
theorem EnvModelNU.step (V : Type w) [SetTheory V]
    {env env₂ : Env md} {R : NativeFam md → Prop} (h : EnvModelNU V μ env R)
    (hstep : ∀ u : EnvModelU V μ env, ThmValOk u.mp → EtaFamiliesClosed env →
      EtaFamiliesClosed env₂ ∧ ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp) :
    EnvModelNU V μ env₂ R := by
  obtain ⟨⟨u, hT, hR⟩, hE⟩ := h
  obtain ⟨hE₂, u₂, hext⟩ := hstep u hT hE
  exact ⟨⟨u₂, hT.of_ext hext, fun fam hf => (hR fam hf).ext hext⟩, hE₂⟩

/-- Generic `EnvModelU`-extending step registering one native family. -/
theorem EnvModelNU.stepReg (V : Type w) [SetTheory V]
    {env env₂ : Env md} {R : NativeFam md → Prop} {fam : NativeFam md}
    (h : EnvModelNU V μ env R)
    (hstep : ∀ u : EnvModelU V μ env, ThmValOk u.mp → EtaFamiliesClosed env →
      EtaFamiliesClosed env₂ ∧
        ∃ u₂ : EnvModelU V μ env₂, ModelExt u.mp u₂.mp ∧ NativeFamOk u₂.mp fam) :
    EnvModelNU V μ env₂ (fun f => R f ∨ f = fam) := by
  obtain ⟨⟨u, hT, hR⟩, hE⟩ := h
  obtain ⟨hE₂, u₂, hext, hfam⟩ := hstep u hT hE
  refine ⟨⟨u₂, hT.of_ext hext, fun f hf => ?_⟩, hE₂⟩
  rcases hf with hf' | rfl
  · exact (hR f hf').ext hext
  · exact hfam

/-- **Single-cons declaration step** (any declaration adding one fresh non-inductive,
non-constructor, non-projection-table constant, e.g. `defnInfo`, `thmInfo`, `opaqueInfo`,
`axiomInfo`, `recInfo`) preserves `EnvModelNU`. -/
theorem EnvModelNU.declRunJ_ofCons (V : Type w) [SetTheory V]
    {env : Env md} {ci : ConstantInfo md} {d : Declaration md} {R : NativeFam md → Prop}
    (h : EnvModelNU V μ env R)
    (hrun : DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d ⟨ci :: env.consts⟩)
    (hfresh : env.find? ci.name = none)
    (hntc : ∀ tbl, ci ≠ .projInfo tbl)
    (hind : ∀ cv caps, ci ≠ .indInfo cv caps)
    (hctor : ∀ cv nP nF, ci ≠ .ctorInfo cv nP nF) :
    EnvModelNU V μ ⟨ci :: env.consts⟩ R :=
  EnvModelNU.step V h fun u hT hE => by
    obtain ⟨hE₂, mp₂, hext⟩ :=
      declStep_preservesJ rulesJ_thmValue u.mp (judgeSound_rulesJ_of u.mp)
        (axiomBits_rulesJ env) hE
        (fun hI => by
          rcases hI with ⟨p₀, hdp, hN⟩ | hM | ⟨p₀, hdp, hN⟩ | hT'
          · exact nativeStep_rulesJ u.mp hT hE hdp hN
          · exact modeledStep_rulesJ u.mp hE hM
          · exact nativeNoRecStep_rulesJ u.mp hT hE hdp hN
          · exact twinStep_rulesJ u.mp hE hT') hrun
    exact ⟨hE₂, u.ofConsNB mp₂ hext hfresh hntc hind hctor, hext⟩

/-- **Pinned basis step** (`Empty`, `False`, `PUnit`, `Nat`, `Eq`, `Quot`) preserves `EnvModelNU`. -/
theorem EnvModelNU.basisStep (V : Type w) [SetTheory V]
    {env env₂ : Env md} {kind : BasisKind} {R : NativeFam md → Prop}
    (h : EnvModelNU V μ env R) (hrun : DeclBasisRun env kind env₂) :
    EnvModelNU V μ env₂ R :=
  EnvModelNU.step V h fun u _ hE => by
    obtain ⟨u₂, hext⟩ := basisStepExtU u hrun
    exact ⟨basisInstallRun_etaClosed kind.declsA hrun.2 (basisIndOk_declsA kind) hE, u₂, hext⟩

/-- **Late recursor step** (`DeclNativeRecLateRunJ`) preserves `EnvModelNU`:
exact drop-in replacement for `EnvModelN.late` via `declNativeRecLateJ` + `EnvModelU.ofConsNB`. -/
theorem EnvModelNU.late (V : Type w) [SetTheory V]
    {env env₂ : Env md} {R : NativeFam md → Prop} {fam : NativeFam md} {cvR : ConstantVal md}
    {mI rP : Nat} {rules : List (RecRule md)} (h : EnvModelNU V μ env R) (hR : R fam)
    (hrun : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    EnvModelNU V μ env₂ R := by
  obtain ⟨⟨u, hT, hReg⟩, hE⟩ := h
  obtain ⟨mp₂, hext⟩ := declNativeRecLateJ V judgeFrames_rulesJ
    (fun m => judgeSound_rulesJ_of m) (fun m φ => sortClaim_rulesJ_of m φ) u.mp hE (hReg fam hR)
    hrun
  have hE₂ : EtaFamiliesClosed env₂ := declNativeRecLateRunJ_etaClosed hE hrun
  obtain ⟨elim, large, pR, cvRa, rhss, _, _, _, _, _, _, _, _, hRec, rfl⟩ := hrun
  have hfresh : env.find? cvRa.name = none := by
    obtain ⟨hRn, -, hRf, -⟩ := hRec.recursor
    rw [hRn]; exact hRf
  let u₂ := u.ofConsNB mp₂ hext hfresh
    (fun _ heq => nomatch heq) (fun _ _ heq => nomatch heq) (fun _ _ _ heq => nomatch heq)
  exact ⟨⟨u₂, hT.of_ext hext, fun f hf => (hReg f hf).ext hext⟩, hE₂⟩

/-- **Checked uniform inductive block step** (`UniformBlockChecked rulesJW`) preserves `EnvModelNU`. -/
theorem EnvModelNU.modeledBlock (V : Type w) [SetTheory V]
    {env env₂ : Env md} {spec : UniformBlockSpec md} {R : NativeFam md → Prop}
    (h : EnvModelNU V μ env R)
    (hchk : UniformBlockChecked (rulesJW (md := md)) env spec env₂) :
    EnvModelNU V μ env₂ R :=
  EnvModelNU.step V h fun u hT hE => declUniformBlockChecked_rulesJW u hT hE hchk

/-- **Standalone checked uniform recursor family step** (`UniformRecsChecked rulesJW`)
preserves `EnvModelNU`. -/
theorem EnvModelNU.modeledRecs (V : Type w) [SetTheory V]
    {env env₂ : Env md} {spec : UniformBlockSpec md} {R : NativeFam md → Prop}
    (h : EnvModelNU V μ env R)
    (hchk : UniformRecsChecked (rulesJW (md := md)) env spec env₂) :
    EnvModelNU V μ env₂ R :=
  EnvModelNU.step V h fun u _ hE => declUniformRecsChecked_rulesJW u hE hchk

end EnvModelNUSection

/-! ## Part 3: Alias-former guard, `piSet` inversion, and `ExprShiftRel` -/

section AliasAndShiftKit

/-- Guard for alias formers (`cvS ≠ cvTa`): `cvS.type` cannot end in `.bvar`, and if
`cvS.type` is syntactically a Π-telescope ending in `.sort s₀`, then its binder count is
`nP + nIdx`, `s₀` evaluates identically to `resSort`, and `cvS.type` reads identically to
`cvTa.type` under `denoteMeta`. For non-alias formers (`cvS = cvTa`), `Or.inl rfl`. -/
def AliasFormerGuard (nP nIdx : Nat) (resSort : Level) (cvS cvTa : ConstantVal md) : Prop :=
  cvS = cvTa ∨
    ((∀ j, cvS.type.piBinders.2 ≠ .bvar j) ∧
     (∀ s₀, cvS.type.piBinders.2 = .sort s₀ →
       cvS.type.piBinders.1.length = nP + nIdx ∧
       (∀ φ : LevelParam → Nat, Level.eval φ s₀ = Level.eval φ resSort) ∧
       ∀ (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : Env md) (ψ : LevelParam → Nat),
         denoteMeta acval env ψ 0 cvS.type = denoteMeta acval env ψ 0 cvTa.type))

private def isHeadNonPiSortVarNB : Expr md → Bool
  | .forallE _ _ _ | .sort _ | .bvar _ | .fvar _ _ => false
  | _ => true

private theorem piBinders_eq_stripPis_nb :
    ∀ (e : Expr md), e.stripPis e.piBinders.1.length = some e.piBinders
  | .forallE t b m => by
    simp only [Expr.piBinders, List.length_cons, Expr.stripPis]
    rw [piBinders_eq_stripPis_nb b]; rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem piBinders_snd_not_forallE_nb :
    ∀ (e : Expr md) (t b : Expr md) (m : BinderMeta), e.piBinders.2 ≠ .forallE t b m
  | .forallE _ body _, t, b, m => by
    simpa [Expr.piBinders] using piBinders_snd_not_forallE_nb body t b m
  | .bvar _, _, _, _ | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _
  | .app _ _, _, _, _ | .lam _ _ _, _, _, _ | .letE _ _ _ _, _, _, _ | .lit _, _, _, _
  | .proj _ _ _, _, _, _ => by simp [Expr.piBinders]

private theorem piBinders_snd_not_fvar_nb :
    ∀ {e : Expr md}, e.hasFvar = false → ∀ i ty, e.piBinders.2 ≠ .fvar i ty
  | .forallE _ body _, hfv, i, ty => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simpa [Expr.piBinders] using piBinders_snd_not_fvar_nb hfv.2 i ty
  | .fvar _ _, hfv, _, _ => by simp [Expr.hasFvar] at hfv
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .app _ _, _, _, _
  | .lam _ _ _, _, _, _ | .letE _ _ _ _, _, _, _ | .lit _, _, _, _ | .proj _ _ _, _, _, _ => by
    simp [Expr.piBinders]

private theorem piBinders_snd_instLP_nb (lps : List LevelParam) (us : List Level) :
    ∀ (e : Expr md), isHeadNonPiSortVarNB e.piBinders.2 = true →
      isHeadNonPiSortVarNB (e.instantiateLevelParams lps us).piBinders.2 = true
  | .forallE _ body _, h => by
    simp only [Expr.instantiateLevelParams, Expr.piBinders] at h ⊢
    exact piBinders_snd_instLP_nb lps us body h
  | .const _ _, _ | .app _ _, _ | .lam _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl
  | .bvar _, h | .fvar _ _, h | .sort _, h => by simp [Expr.piBinders, isHeadNonPiSortVarNB] at h

private theorem piBinders_snd_inst1_nb (a : Expr md) :
    ∀ (e : Expr md) (k : Nat), isHeadNonPiSortVarNB e.piBinders.2 = true →
      isHeadNonPiSortVarNB (e.instantiate1 a k).piBinders.2 = true
  | .forallE _ body _, k, h => by
    simp only [Expr.instantiate1, Expr.piBinders] at h ⊢
    exact piBinders_snd_inst1_nb a body (k + 1) h
  | .const _ _, _, _ | .app _ _, _, _ | .lam _ _ _, _, _
  | .letE _ _ _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => rfl
  | .bvar _, _, h | .fvar _ _, _, h | .sort _, _, h => by
    simp [Expr.piBinders, isHeadNonPiSortVarNB] at h

private theorem piBinders_snd_uInstPisWith_nb :
    ∀ {args : List (Expr md)} {e inst : Expr md},
      uInstPisWith args e = some inst →
      isHeadNonPiSortVarNB e.piBinders.2 = true →
      isHeadNonPiSortVarNB inst.piBinders.2 = true
  | [], _, _, hi, h => by cases hi; exact h
  | a :: _, .forallE _ body _, _, hi, h =>
    piBinders_snd_uInstPisWith_nb (e := body.instantiate1 a) hi
      (piBinders_snd_inst1_nb a body 0 (by simpa [Expr.piBinders] using h))
  | _ :: _, .bvar _, _, hi, _ | _ :: _, .fvar _ _, _, hi, _ | _ :: _, .sort _, _, hi, _
  | _ :: _, .const _ _, _, hi, _ | _ :: _, .app _ _, _, hi, _ | _ :: _, .lam _ _ _, _, hi, _
  | _ :: _, .letE _ _ _ _, _, hi, _ | _ :: _, .lit _, _, hi, _ | _ :: _, .proj _ _ _, _, hi, _ => by
    simp [uInstPisWith] at hi

private theorem stripPis_sort_impossible_nb :
    ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {s : Level},
      isHeadNonPiSortVarNB e.piBinders.2 = true →
      e.stripPis n = some (bs, .sort s) → False
  | 0, e, _, _, h, hst => by
    cases e <;> simp [Expr.stripPis, Expr.piBinders, isHeadNonPiSortVarNB] at h hst
  | n + 1, .forallE _ body _, _, _, h, hst => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨_, _⟩, hb, heq⟩ := hst
    cases heq
    exact stripPis_sort_impossible_nb (by simpa [Expr.piBinders] using h) hb
  | _ + 1, .bvar _, _, _, _, hst | _ + 1, .fvar _ _, _, _, _, hst
  | _ + 1, .sort _, _, _, _, hst | _ + 1, .const _ _, _, _, _, hst
  | _ + 1, .app _ _, _, _, _, hst | _ + 1, .lam _ _ _, _, _, _, hst
  | _ + 1, .letE _ _ _ _, _, _, _, hst | _ + 1, .lit _, _, _, _, hst
  | _ + 1, .proj _ _ _, _, _, _, hst => by simp [Expr.stripPis] at hst

private theorem formerSort_of_aliasGuard {V : Type w} [SetTheory V]
    {D : LfpDatum V md} {c nP nI₀ : Nat} {cvS cvTa : ConstantVal md} {caps : IndCaps md}
    {bsT : List (Expr md × BinderMeta)} {resSort : Level}
    (hfv : cvS.type.hasFvar = false)
    (hnP : caps.nparams = nP)
    (hstripT : cvTa.type.stripPis (nP + nI₀) = some (bsT, .sort resSort))
    (hw : ∀ ψ, Level.eval ψ resSort = D.w ψ)
    (hid : ∀ ψ, (D.ids c ψ).length = nI₀)
    (halias : AliasFormerGuard nP nI₀ resSort cvS cvTa) :
    ∀ (lps : List LevelParam) (us : List Level) (pArgs : List (Expr md)) (instTy : Expr md)
      (nI : Nat) (ibs : List (Expr md × BinderMeta)) (sC : Level),
      lps = cvS.levelParams → us.length = lps.length → pArgs.length = caps.nparams →
      uInstPisWith pArgs (cvS.type.instantiateLevelParams lps us) = some instTy →
      instTy.stripPis nI = some (ibs, .sort sC) →
      (∃ bs₀ s₀, cvS.type.stripPis (caps.nparams + nI) = some (bs₀, .sort s₀)) ∧
      ∀ φ : LevelParam → Nat,
        Level.eval φ sC = D.w (Level.substFn φ lps us) ∧
        nI = (D.ids c (Level.substFn φ lps us)).length := by
  rcases halias with rfl | ⟨hnotBvar, hsortGuard⟩
  · exact formerSort_of_stripPis hnP hstripT hw hid
  · cases hpb : cvS.type.piBinders.2 with
    | sort s₀ =>
      obtain ⟨hlenEq, hsEq, _⟩ := hsortGuard s₀ hpb
      have hst0 : cvS.type.stripPis (nP + nI₀) = some (cvS.type.piBinders.1, .sort s₀) := by
        have h1 := piBinders_eq_stripPis_nb cvS.type
        rw [show cvS.type.piBinders = (cvS.type.piBinders.1, .sort s₀) from Prod.ext rfl hpb,
          hlenEq] at h1
        exact h1
      exact formerSort_of_stripPis hnP hst0 (fun ψ => (hsEq ψ).trans (hw ψ)) hid
    | bvar j => exact absurd hpb (hnotBvar j)
    | fvar i ty => exact absurd hpb (piBinders_snd_not_fvar_nb hfv i ty)
    | forallE t b m => exact absurd hpb (piBinders_snd_not_forallE_nb cvS.type t b m)
    | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      intro lps us pArgs instTy nI ibs sC _ _ _ hinst hstripI
      have hhead : isHeadNonPiSortVarNB cvS.type.piBinders.2 = true := by rw [hpb]; rfl
      have hheadInst := piBinders_snd_uInstPisWith_nb hinst
        (piBinders_snd_instLP_nb lps us cvS.type hhead)
      exact False.elim (stripPis_sort_impossible_nb hheadInst hstripI)

/-! ### `denoteMeta` through `uInstPisWith` and ZFC `piSet` inversion -/

private inductive ExprEqFvarTyNB : Expr md → Expr md → Prop where
  | bvar (i : Nat) : ExprEqFvarTyNB (.bvar i) (.bvar i)
  | fvar (i : Nat) (ty₁ ty₂ : Expr md) : ExprEqFvarTyNB (.fvar i ty₁) (.fvar i ty₂)
  | sort (u : Level) : ExprEqFvarTyNB (.sort u) (.sort u)
  | const (n : Key md) (us : List Level) : ExprEqFvarTyNB (.const n us) (.const n us)
  | lit (l : Ix.Kernel.Literal) : ExprEqFvarTyNB (.lit l) (.lit l)
  | app {f₁ f₂ a₁ a₂ : Expr md} :
      ExprEqFvarTyNB f₁ f₂ → ExprEqFvarTyNB a₁ a₂ → ExprEqFvarTyNB (.app f₁ a₁) (.app f₂ a₂)
  | lam {t₁ t₂ b₁ b₂ : Expr md} (m : BinderMeta) :
      ExprEqFvarTyNB t₁ t₂ → ExprEqFvarTyNB b₁ b₂ → ExprEqFvarTyNB (.lam t₁ b₁ m) (.lam t₂ b₂ m)
  | forallE {t₁ t₂ b₁ b₂ : Expr md} (m : BinderMeta) :
      ExprEqFvarTyNB t₁ t₂ → ExprEqFvarTyNB b₁ b₂ →
      ExprEqFvarTyNB (.forallE t₁ b₁ m) (.forallE t₂ b₂ m)
  | letE {t₁ t₂ v₁ v₂ b₁ b₂ : Expr md} (lm : Ix.Kernel.LetMeta) :
      ExprEqFvarTyNB t₁ t₂ → ExprEqFvarTyNB v₁ v₂ → ExprEqFvarTyNB b₁ b₂ →
      ExprEqFvarTyNB (.letE t₁ v₁ b₁ lm) (.letE t₂ v₂ b₂ lm)
  | proj (s : Key md) (i : Nat) {e₁ e₂ : Expr md} :
      ExprEqFvarTyNB e₁ e₂ → ExprEqFvarTyNB (.proj s i e₁) (.proj s i e₂)

private theorem ExprEqFvarTyNB.refl : ∀ (e : Expr md), ExprEqFvarTyNB e e
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (.refl f) (.refl a)
  | .lam t b m => .lam m (.refl t) (.refl b)
  | .forallE t b m => .forallE m (.refl t) (.refl b)
  | .letE t v b lm => .letE lm (.refl t) (.refl v) (.refl b)
  | .proj s i e => .proj s i (.refl e)

private theorem ExprEqFvarTyNB.instantiate1 {e₁ e₂ v₁ v₂ : Expr md}
    (he : ExprEqFvarTyNB e₁ e₂) (hv : ExprEqFvarTyNB v₁ v₂) :
    ∀ k : Nat, ExprEqFvarTyNB (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k) := by
  induction he with
  | bvar i =>
    intro k; simp only [Expr.instantiate1]; split
    · exact hv
    · split <;> exact .bvar _
  | fvar i _ _ => intro _; exact .fvar i _ _
  | sort u => intro _; exact .sort u
  | const n us => intro _; exact .const n us
  | lit l => intro _; exact .lit l
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | lam m _ _ iht ihb => intro k; exact .lam m (iht k) (ihb (k + 1))
  | forallE m _ _ iht ihb => intro k; exact .forallE m (iht k) (ihb (k + 1))
  | letE lm _ _ _ iht ihv ihb => intro k; exact .letE lm (iht k) (ihv k) (ihb (k + 1))
  | proj s i _ ihe => intro k; exact .proj s i (ihe k)

private theorem denoteMeta_eq_of_exprEqFvarTyNB {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} :
    ∀ (d : Nat) {e₁ e₂ : Expr md}, ExprEqFvarTyNB e₁ e₂ →
      denoteMeta acval env ψ d e₁ = denoteMeta acval env ψ d e₂
  | _, _, _, .bvar _ => rfl
  | _, _, _, .fvar _ _ _ => by rw [denoteMeta, denoteMeta]
  | _, _, _, .sort _ => rfl
  | _, _, _, .const _ _ => rfl
  | _, _, _, .lit _ => rfl
  | _, _, _, .letE _ _ _ _ => by rw [denoteMeta, denoteMeta]
  | d, _, _, .app hf ha => by
    rw [denoteMeta, denoteMeta, denoteMeta_eq_of_exprEqFvarTyNB d hf,
      denoteMeta_eq_of_exprEqFvarTyNB d ha]
  | d, _, _, .lam _ ht hb => by
    rw [denoteMeta, denoteMeta, denoteMeta_eq_of_exprEqFvarTyNB d ht,
      denoteMeta_eq_of_exprEqFvarTyNB (d + 1) (hb.instantiate1 (.fvar d _ _) 0)]
  | d, _, _, .forallE _ ht hb => by
    rw [denoteMeta, denoteMeta, denoteMeta_eq_of_exprEqFvarTyNB d ht,
      denoteMeta_eq_of_exprEqFvarTyNB (d + 1) (hb.instantiate1 (.fvar d _ _) 0)]
  | d, _, _, .proj _ _ he => by
    rw [denoteMeta, denoteMeta, denoteMeta_eq_of_exprEqFvarTyNB d he]
termination_by _ e₁ _ _ => e₁.sizeB
decreasing_by
  all_goals first
  | (simp [Expr.sizeB]; omega)
  | (rw [Expr.sizeB_instantiate1 _ rfl]; simp [Expr.sizeB]; omega)
  | (simp [Expr.sizeB])

private theorem denoteMeta_uInstPisWith_phs_exists_nb
    {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} :
    ∀ (k d : Nat) {e e0 : Expr md} {ta : AnnotTerm},
      denoteMeta acval env ψ d e = some ta →
      uInstPisWith ((List.range k).map fun j => .fvar (d + j) (.sort .zero)) e = some e0 →
      ∃ (pds : List (Nat × Nat × AnnotTerm)) (bodyM : AnnotTerm),
        pds.length = k ∧ ta = mkPisAV pds bodyM ∧
        denoteMeta acval env ψ (d + k) e0 = some bodyM
  | 0, d, _, _, ta, hden, hinst => by
    simp only [List.range_zero, List.map_nil, uInstPisWith, Option.some.injEq] at hinst
    subst hinst
    exact ⟨[], ta, rfl, rfl, by simpa using hden⟩
  | k + 1, d, .forallE dom body mb, e0, ta, hden, hinst => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hinst
    simp only [uInstPisWith, Function.comp_def, Nat.add_zero] at hinst
    obtain ⟨taDom, ba, _, hb, rfl⟩ := denoteMeta_forallE_inv hden
    have hb' : denoteMeta acval env ψ (d + 1) (body.instantiate1 (.fvar d (.sort .zero))) = some ba := by
      rw [denoteMeta_eq_of_exprEqFvarTyNB (d + 1)
        ((ExprEqFvarTyNB.refl body).instantiate1 (ExprEqFvarTyNB.fvar _ _ _) 0), hb]
    have hmapEq : (List.range k).map (fun x => Expr.fvar (md := md) (d + x.succ) (.sort .zero)) =
        (List.range k).map (fun j => Expr.fvar (md := md) (d + 1 + j) (.sort .zero)) :=
      List.map_congr_left fun j _ => by congr 1; omega
    rw [hmapEq] at hinst
    obtain ⟨pds', bodyM, hlen', rfl, hden'⟩ :=
      denoteMeta_uInstPisWith_phs_exists_nb k (d + 1) hb' hinst
    exact ⟨(0, pwBit ψ mb.pw, taDom) :: pds', bodyM,
      by simp [hlen'], rfl, by rwa [show d + 1 + k = d + (k + 1) by omega] at hden'⟩
  | _ + 1, _, .bvar _, _, _, _, hinst | _ + 1, _, .fvar _ _, _, _, _, hinst
  | _ + 1, _, .sort _, _, _, _, hinst | _ + 1, _, .const _ _, _, _, _, hinst
  | _ + 1, _, .app _ _, _, _, _, hinst | _ + 1, _, .lam _ _ _, _, _, _, hinst
  | _ + 1, _, .letE _ _ _ _, _, _, _, hinst | _ + 1, _, .lit _, _, _, _, hinst
  | _ + 1, _, .proj _ _ _, _, _, _, hinst => by
    rw [List.range_succ_eq_map, List.map_cons] at hinst; cases hinst

section PiSetInvNB

variable {V : Type w} [SetTheory V]

open Classical in
private theorem piSet_nonempty_of_mkPisAV_sort_nb :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {u : Nat} {ρ : Nat → V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      ∃ f : V, f ∈ˢ interp V ρ (mkPisAV ab (.sort u))
  | [], u, _, _ => ⟨empty, empty_mem_univ u⟩
  | d :: ab, u, ρ, hpos => by
    have hd : d.2.1 ≠ 0 := hpos d (.head _)
    have hrest : ∀ a : V, a ∈ˢ interp V ρ d.2.2 →
        ∃ y, y ∈ˢ interp V (cons a ρ) (mkPisAV ab (.sort u)) :=
      fun _ _ => piSet_nonempty_of_mkPisAV_sort_nb (fun d' hd' => hpos d' (.tail _ hd'))
    refine ⟨graph (fun a => if h : a ∈ˢ interp V ρ d.2.2 then Classical.choose (hrest a h) else empty)
      (interp V ρ d.2.2), ?_⟩
    show _ ∈ˢ piR d.2.1 (interp V ρ d.2.2) (fun a => interp V (cons a ρ) (mkPisAV ab (.sort u)))
    simp only [piR, hd, ↓reduceIte]
    refine graph_mem_piSet fun a ha => ?_
    simp only [dif_pos ha]
    exact Classical.choose_spec (hrest a ha)

open Classical in
private theorem piR_eq_piSet_inv_nb {v₁ : Nat} {A₁ A₂ : V} {B₁ B₂ : V → V}
    (heq : piR v₁ A₁ B₁ = piSet A₂ B₂)
    (hne : ∃ f₀ : V, f₀ ∈ˢ piSet A₂ B₂) :
    v₁ ≠ 0 ∧ A₁ = A₂ ∧ ∀ a, a ∈ˢ A₁ → B₁ a = B₂ a := by
  obtain ⟨f₀, hf₀⟩ := hne
  have hv₁ : v₁ ≠ 0 := by
    intro h0; subst h0
    rw [piR_zero] at heq
    have hmem : f₀ ∈ˢ truthVal (∀ x, x ∈ˢ A₁ → ∃ y, y ∈ˢ B₁ x) := heq ▸ hf₀
    exact ne_pt_of_mem_piSet hf₀ (mem_truthVal.mp hmem).2
  simp only [piR, hv₁, ↓reduceIte] at heq
  have hf₀1 : f₀ ∈ˢ piSet A₁ B₁ := heq ▸ hf₀
  have hA : A₁ = A₂ := by
    apply SetTheory.ext; intro a; constructor
    · intro ha
      obtain ⟨_, hy, _⟩ := (mem_piSet.mp hf₀1).2 a ha
      obtain ⟨a', ha', _, _, hp⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hf₀).1 _ hy)
      obtain ⟨rfl, _⟩ := kpair_inj hp; exact ha'
    · intro ha
      obtain ⟨_, hy, _⟩ := (mem_piSet.mp hf₀).2 a ha
      obtain ⟨a', ha', _, _, hp⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hf₀1).1 _ hy)
      obtain ⟨rfl, _⟩ := kpair_inj hp; exact ha'
  subst hA
  refine ⟨hv₁, rfl, fun a ha => ?_⟩
  apply SetTheory.ext; intro y; constructor
  · intro hy
    let g : V := graph (fun x => if x = a then y else SetTheory.app f₀ x) A₁
    have hg1 : g ∈ˢ piSet A₁ B₁ := graph_mem_piSet fun x hx => by
      split
      · next hxa => subst hxa; exact hy
      · exact app_mem_of_mem_piSet hf₀1 hx
    have hg2 : g ∈ˢ piSet A₁ B₂ := heq ▸ hg1
    have hga : SetTheory.app g a = y := by rw [app_graph ha]; simp
    rw [← hga]; exact app_mem_of_mem_piSet hg2 ha
  · intro hy
    let g : V := graph (fun x => if x = a then y else SetTheory.app f₀ x) A₁
    have hg2 : g ∈ˢ piSet A₁ B₂ := graph_mem_piSet fun x hx => by
      split
      · next hxa => subst hxa; exact hy
      · exact app_mem_of_mem_piSet hf₀ hx
    have hg1 : g ∈ˢ piSet A₁ B₁ := heq.symm ▸ hg2
    have hga : SetTheory.app g a = y := by rw [app_graph ha]; simp
    rw [← hga]; exact app_mem_of_mem_piSet hg1 ha

private theorem mkPisAV_eq_mkPisAV_sort_inv_nb :
    ∀ {pds₁ pds₂ rest₂ : List (Nat × Nat × AnnotTerm)} {body₁ : AnnotTerm} {u : Nat} {ρ : Nat → V},
      pds₁.length = pds₂.length →
      (∀ d ∈ pds₂ ++ rest₂, d.2.1 ≠ 0) →
      interp V ρ (mkPisAV pds₁ body₁) = interp V ρ (mkPisAV (pds₂ ++ rest₂) (.sort u)) →
      ∀ as : List V, SpineFit ρ (pds₂.map (·.2.2)) as →
        interp V (consList as ρ) body₁ = interp V (consList as ρ) (mkPisAV rest₂ (.sort u))
  | [], [], _, _, _, _, _, _, heq, [], _ => by simpa [mkPisAV, consList] using heq
  | [], [], _, _, _, _, _, _, _, _ :: _, hsp => hsp.elim
  | _ :: _, [], _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | d₁ :: pds₁, d₂ :: pds₂, rest₂, body₁, u, ρ, hlen, hpos, heq, as, hsp => by
    cases as with
    | nil => exact hsp.elim
    | cons a as =>
      have hd₂ : d₂.2.1 ≠ 0 := hpos d₂ (.head _)
      have hposRest : ∀ d ∈ pds₂ ++ rest₂, d.2.1 ≠ 0 := fun d hd => hpos d (.tail _ hd)
      have heq' : piR d₁.2.1 (interp V ρ d₁.2.2) (fun x => interp V (cons x ρ) (mkPisAV pds₁ body₁)) =
          piSet (interp V ρ d₂.2.2) (fun x => interp V (cons x ρ) (mkPisAV (pds₂ ++ rest₂) (.sort u))) := by
        simpa [mkPisAV, interp_pi, piR, hd₂] using heq
      have hne : ∃ f₀ : V, f₀ ∈ˢ piSet (interp V ρ d₂.2.2)
          (fun x => interp V (cons x ρ) (mkPisAV (pds₂ ++ rest₂) (.sort u))) := by
        simpa [mkPisAV, interp_pi, piR, hd₂] using
          piSet_nonempty_of_mkPisAV_sort_nb (V := V) (ab := d₂ :: (pds₂ ++ rest₂)) (u := u) (ρ := ρ) hpos
      obtain ⟨_, hdomEq, hbodyEq⟩ := piR_eq_piSet_inv_nb heq' hne
      have ha1 : a ∈ˢ interp V ρ d₁.2.2 := hdomEq.symm ▸ hsp.1
      exact mkPisAV_eq_mkPisAV_sort_inv_nb (by simpa using hlen) hposRest (hbodyEq a ha1) as hsp.2

private theorem holeFam_mem_mkPisAV_sort :
    ∀ {idsDs : List (Nat × Nat × AnnotTerm)} {u : Nat} {ρ : Nat → V} {g : List V → V},
      (∀ d ∈ idsDs, d.2.1 ≠ 0) →
      (∀ vs : List V, SpineFit ρ (idsDs.map (·.2.2)) vs → g vs ∈ˢ (univ u : V)) →
      holeFam ρ (idsDs.map (·.2.2)) g ∈ˢ interp V ρ (mkPisAV idsDs (.sort u))
  | [], _, _, _, _, hg => by
    simpa [holeFam, mkPisAV] using hg [] trivial
  | d :: idsDs, u, ρ, g, hpos, hg => by
    have hd : d.2.1 ≠ 0 := hpos d (.head _)
    show lamR 1 (interp V ρ d.2.2) _ ∈ˢ piR d.2.1 (interp V ρ d.2.2) _
    rw [lamR_pos (by decide), piR_pos hd]
    refine graph_mem_piSet fun a ha => ?_
    exact holeFam_mem_mkPisAV_sort (fun d' hd' => hpos d' (.tail _ hd'))
      (fun vs hvs => hg (a :: vs) ⟨ha, hvs⟩)

end PiSetInvNB

/-! ### `ExprShiftRel`: canonical crest replacement and lifted `denoteMeta` -/

/-- Structural equivalence between an expression opened at depth `nP` (`fvar 0 .. nP-1` for
parameters, `fvar (nP + i)` for fields/binders) and the corresponding expression opened at
depth `nP + 1` (with `fvar nP` reserved for the member hole and `fvar (nP + 1 + i)` for
fields/binders), ignoring `.fvar` type annotations. -/
private inductive ExprShiftRel (nP : Nat) : Expr md → Expr md → Prop
  | bvar (k : Nat) : ExprShiftRel nP (.bvar k) (.bvar k)
  | fvar (k : Nat) (ty₁ ty₂ : Expr md) :
      ExprShiftRel nP (.fvar k ty₁) (.fvar (if k < nP then k else k + 1) ty₂)
  | sort (u : Level) : ExprShiftRel nP (.sort u) (.sort u)
  | const (n : Key md) (us : List Level) : ExprShiftRel nP (.const n us) (.const n us)
  | lit (l : Ix.Kernel.Literal) : ExprShiftRel nP (.lit l) (.lit l)
  | app {f₁ f₂ a₁ a₂ : Expr md} :
      ExprShiftRel nP f₁ f₂ → ExprShiftRel nP a₁ a₂ →
      ExprShiftRel nP (.app f₁ a₁) (.app f₂ a₂)
  | lam {t₁ t₂ b₁ b₂ : Expr md} (m : BinderMeta) :
      ExprShiftRel nP t₁ t₂ → ExprShiftRel nP b₁ b₂ →
      ExprShiftRel nP (.lam t₁ b₁ m) (.lam t₂ b₂ m)
  | forallE {t₁ t₂ b₁ b₂ : Expr md} (m : BinderMeta) :
      ExprShiftRel nP t₁ t₂ → ExprShiftRel nP b₁ b₂ →
      ExprShiftRel nP (.forallE t₁ b₁ m) (.forallE t₂ b₂ m)
  | letE {t₁ t₂ v₁ v₂ b₁ b₂ : Expr md} (lm : Ix.Kernel.LetMeta) :
      ExprShiftRel nP t₁ t₂ → ExprShiftRel nP v₁ v₂ → ExprShiftRel nP b₁ b₂ →
      ExprShiftRel nP (.letE t₁ v₁ b₁ lm) (.letE t₂ v₂ b₂ lm)
  | proj (s : Key md) (i : Nat) {e₁ e₂ : Expr md} :
      ExprShiftRel nP e₁ e₂ → ExprShiftRel nP (.proj s i e₁) (.proj s i e₂)

private theorem exprShiftRel_of_not_hasFvar (nP : Nat) :
    ∀ {e : Expr md}, e.hasFvar = false → ExprShiftRel nP e e
  | .bvar k, _ => .bvar k
  | .fvar _ _, h => by simp [Expr.hasFvar] at h
  | .sort u, _ => .sort u
  | .const n us, _ => .const n us
  | .lit l, _ => .lit l
  | .app f a, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .app (exprShiftRel_of_not_hasFvar nP h.1) (exprShiftRel_of_not_hasFvar nP h.2)
  | .lam t b m, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .lam m (exprShiftRel_of_not_hasFvar nP h.1) (exprShiftRel_of_not_hasFvar nP h.2)
  | .forallE t b m, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .forallE m (exprShiftRel_of_not_hasFvar nP h.1) (exprShiftRel_of_not_hasFvar nP h.2)
  | .letE t v b lm, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact .letE lm (exprShiftRel_of_not_hasFvar nP h.1.1)
      (exprShiftRel_of_not_hasFvar nP h.1.2) (exprShiftRel_of_not_hasFvar nP h.2)
  | .proj s i e, h => .proj s i (exprShiftRel_of_not_hasFvar nP h)

private theorem ExprShiftRel.instantiate1 {nP : Nat} {e₁ e₂ v₁ v₂ : Expr md}
    (he : ExprShiftRel nP e₁ e₂) (hv : ExprShiftRel nP v₁ v₂) :
    ∀ k : Nat, ExprShiftRel nP (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k) := by
  induction he with
  | bvar i =>
    intro k
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar _
  | fvar i _ _ => intro _; exact .fvar i _ _
  | sort u => intro _; exact .sort u
  | const n us => intro _; exact .const n us
  | lit l => intro _; exact .lit l
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | lam m _ _ iht ihb => intro k; exact .lam m (iht k) (ihb (k + 1))
  | forallE m _ _ iht ihb => intro k; exact .forallE m (iht k) (ihb (k + 1))
  | letE lm _ _ _ iht ihv ihb => intro k; exact .letE lm (iht k) (ihv k) (ihb (k + 1))
  | proj s i _ ihe => intro k; exact .proj s i (ihe k)

private theorem uInstPisWith_phs_of_openPisAtFvars (nP : Nat) :
    ∀ (k d : Nat) {e₁ e₂ : Expr md} {fvs : List (Expr md)} {o : Expr md},
      d + k ≤ nP →
      ExprShiftRel nP e₁ e₂ →
      openPisAtFvars k e₁ d = some (fvs, o) →
      ∃ o', uInstPisWith ((List.range k).map fun j => .fvar (d + j) (.sort .zero)) e₂ = some o' ∧
        ExprShiftRel nP o o'
  | 0, d, _, e₂, _, _, _, hr, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨_, rfl⟩ := hop
    exact ⟨e₂, rfl, hr⟩
  | k + 1, d, e₁, e₂, fvs, o, hle, hr, hop => by
    cases hr with
    | @forallE t₁ t₂ b₁ b₂ m ht hb =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨_, rfl⟩ := hop
        have hfv : ExprShiftRel nP (.fvar d t₁) (.fvar d (.sort .zero)) := by
          have := ExprShiftRel.fvar (md := md) (nP := nP) d t₁ (.sort .zero)
          rwa [if_pos (by omega)] at this
        have hstep := uInstPisWith_phs_of_openPisAtFvars nP k (d + 1) (by omega)
          (hb.instantiate1 hfv 0) hop'
        obtain ⟨o₂, hu₂, hr₂⟩ := hstep
        refine ⟨o₂, ?_, hr₂⟩
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [uInstPisWith, Function.comp_def, Nat.add_zero]
        have hmap : (List.range k).map (fun x => Expr.fvar (md := md) (d + x.succ) (.sort .zero)) =
            (List.range k).map (fun j => Expr.fvar (md := md) (d + 1 + j) (.sort .zero)) :=
          List.map_congr_left fun j _ => by congr 1; omega
        rw [hmap]
        exact hu₂
      · exact nomatch hop
    | bvar _ | fvar _ _ _ | sort _ | const _ _ | lit _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | proj _ _ _ => simp [openPisAtFvars] at hop

private theorem uPhApp?_instantiate1_ge {b d : Nat} {ty : Expr md} (hd : b + n ≤ d) :
    ∀ {e : Expr md} (k : Nat),
      uPhApp? b (e.instantiate1 (.fvar d ty) k) n = uPhApp? b e n := by
  induction n with
  | zero =>
    intro e k
    cases e with
    | bvar i =>
      simp only [Expr.instantiate1, uPhApp?]
      split
      · rfl
      · split <;> rfl
    | _ => simp [Expr.instantiate1, uPhApp?]
  | succ n ih =>
    intro e k
    cases e with
    | bvar i =>
      simp only [Expr.instantiate1, uPhApp?]
      split
      · rfl
      · split <;> rfl
    | app f a =>
      simp only [Expr.instantiate1]
      cases a with
      | bvar i =>
        simp only [Expr.instantiate1]
        split
        · simp only [uPhApp?]
          rw [if_neg (by omega)]
        · split <;> rfl
      | fvar j _ =>
        simp only [Expr.instantiate1, uPhApp?]
        split
        · exact ih (by omega) k
        · rfl
      | _ => simp [Expr.instantiate1, uPhApp?]
    | _ => simp [Expr.instantiate1, uPhApp?]

private theorem uReplaceApps_instantiate1_ge {f : Key md → List Level → Option (Expr md)}
    {b n d : Nat} {ty : Expr md}
    (hf : ∀ c us r, f c us = some r → ∀ v k, r.instantiate1 v k = r)
    (hd : b + n ≤ d) :
    ∀ (e : Expr md) (k : Nat),
      uReplaceApps f b n (e.instantiate1 (.fvar d ty) k) =
        (uReplaceApps f b n e).instantiate1 (.fvar d ty) k
  | .bvar i, k => by
    simp only [Expr.instantiate1, uReplaceApps]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ => rfl
  | .lit _, _ => rfl
  | .const c us, k => by
    simp only [Expr.instantiate1, uReplaceApps]
    cases h : uAppHole? f b n (.const c us) with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := h
      exact (hf c' us' r hfr (.fvar d ty) k).symm
  | .app a x, k => by
    simp only [Expr.instantiate1, uReplaceApps]
    have hph : uAppHole? f b n (.app (a.instantiate1 (.fvar d ty) k) (x.instantiate1 (.fvar d ty) k)) =
        uAppHole? f b n (.app a x) := by
      unfold uAppHole?
      exact congrArg (fun o => o.bind fun p => f p.1 p.2)
        (uPhApp?_instantiate1_ge (e := .app a x) hd k)
    rw [hph]
    cases h : uAppHole? f b n (.app a x) with
    | none =>
      simp only [Option.getD_none, Expr.instantiate1]
      rw [uReplaceApps_instantiate1_ge hf hd a k, uReplaceApps_instantiate1_ge hf hd x k]
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := h
      exact (hf c' us' r hfr (.fvar d ty) k).symm
  | .lam t body m, k => by
    simp only [Expr.instantiate1, uReplaceApps]
    rw [uReplaceApps_instantiate1_ge hf hd t k, uReplaceApps_instantiate1_ge hf hd body (k + 1)]
  | .forallE t body m, k => by
    simp only [Expr.instantiate1, uReplaceApps]
    rw [uReplaceApps_instantiate1_ge hf hd t k, uReplaceApps_instantiate1_ge hf hd body (k + 1)]
  | .letE t v body lm, k => by
    simp only [Expr.instantiate1, uReplaceApps]
    rw [uReplaceApps_instantiate1_ge hf hd t k, uReplaceApps_instantiate1_ge hf hd v k,
      uReplaceApps_instantiate1_ge hf hd body (k + 1)]
  | .proj s i x, k => by
    simp only [Expr.instantiate1, uReplaceApps]
    rw [uReplaceApps_instantiate1_ge hf hd x k]

private theorem uNestCanonSub_closed {names : List (Key md)} {us : List Level} {n : Nat} :
    ∀ c vs r, uNestCanonSub names us n c vs = some r →
      ∀ v k, r.instantiate1 v k = r := by
  intro c vs r hr v k
  simp only [uNestCanonSub] at hr
  split at hr
  · simp only [Option.map_eq_some_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · exact nomatch hr

private theorem uNestOcc_instantiate1_zero (names : List (Key md)) {d : Nat} {ty : Expr md} :
    ∀ (e : Expr md) (k : Nat),
      uNestOcc names 0 0 (e.instantiate1 (.fvar d ty) k) = uNestOcc names 0 0 e
  | .bvar i, k => by
    simp only [Expr.instantiate1, uNestOcc]
    split
    · simp [uNestOcc]
    · split <;> rfl
  | .fvar _ _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .app f a, k => by
    simp only [Expr.instantiate1, uNestOcc, uNestOcc_instantiate1_zero names f k,
      uNestOcc_instantiate1_zero names a k]
  | .lam t b _, k => by
    simp only [Expr.instantiate1, uNestOcc, uNestOcc_instantiate1_zero names t k,
      uNestOcc_instantiate1_zero names b (k + 1)]
  | .forallE t b _, k => by
    simp only [Expr.instantiate1, uNestOcc, uNestOcc_instantiate1_zero names t k,
      uNestOcc_instantiate1_zero names b (k + 1)]
  | .letE t v b _, k => by
    simp only [Expr.instantiate1, uNestOcc, uNestOcc_instantiate1_zero names t k,
      uNestOcc_instantiate1_zero names v k, uNestOcc_instantiate1_zero names b (k + 1)]
  | .proj _ _ e, k => by
    simp only [Expr.instantiate1, uNestOcc, uNestOcc_instantiate1_zero names e k]

private theorem uPhApp?_none_of_not_mentions {env₀ : Env md} {T : Key md} {nP : Nat}
    (hTfresh : env₀.find? T = none) :
    ∀ (k : Nat) {e₁ e₂ : Expr md}, ExprShiftRel nP e₁ e₂ → e₁.constsResolveShallow env₀ = true →
      ∀ c us, uPhApp? 0 e₂ k = some (c, us) → c ≠ T
  | 0, _, _, hr, hres, c, us, hph => by
    cases hr with
    | const n vs =>
      simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at hph
      obtain ⟨rfl, _⟩ := hph
      intro heq; subst heq
      simp [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, hTfresh] at hres
    | _ => simp [uPhApp?] at hph
  | k + 1, _, _, hr, hres, c, us, hph => by
    cases hr with
    | app hf ha =>
      cases ha with
      | fvar j _ _ =>
        simp only [uPhApp?] at hph
        by_cases hjeq : (if j < nP then j else j + 1) = 0 + k
        · rw [if_pos hjeq] at hph
          simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
            Bool.and_eq_true] at hres
          exact uPhApp?_none_of_not_mentions hTfresh k hf hres.1 c us hph
        · rw [if_neg hjeq] at hph; exact nomatch hph
      | _ => simp [uPhApp?] at hph
    | _ => simp [uPhApp?] at hph

private theorem uReplaceApps_id_and_occ_false {env₀ : Env md} {T : Key md} {us : List Level}
    {nP : Nat} (hTfresh : env₀.find? T = none) :
    ∀ {e₁ e₂ : Expr md}, ExprShiftRel nP e₁ e₂ → e₁.constsResolveShallow env₀ = true →
      uReplaceApps (uNestCanonSub [T] us nP) 0 nP e₂ = e₂ ∧
      uNestOcc [T] 0 0 e₂ = false := by
  intro e₁ e₂ hr
  induction hr with
  | bvar _ => intro _; exact ⟨rfl, rfl⟩
  | fvar _ _ _ => intro _; exact ⟨rfl, by simp [uNestOcc]⟩
  | sort _ => intro _; exact ⟨rfl, rfl⟩
  | lit _ => intro _; exact ⟨rfl, rfl⟩
  | const n vs =>
    intro hres
    have hne : n ≠ T := by
      intro heq; subst heq
      simp [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve, hTfresh] at hres
    have hsub : uAppHole? (uNestCanonSub [T] us nP) 0 nP (.const n vs) = none := by
      unfold uAppHole?
      cases hph : uPhApp? 0 (Expr.const n vs) nP with
      | none => rfl
      | some p =>
        obtain ⟨c, vs'⟩ := p
        have hc : c = n := by
          cases nP with
          | zero => simp [uPhApp?] at hph; exact hph.1.symm
          | succ _ => simp [uPhApp?] at hph
        subst hc
        simp only [Option.bind_some, uNestCanonSub]
        split
        · simp [hne.symm]
        · rfl
    exact ⟨by simp [uReplaceApps, hsub], by simp [uNestOcc, hne]⟩
  | @app f₁ f₂ a₁ a₂ hf ha ihf iha =>
    intro hres
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    obtain ⟨h1, ho1⟩ := ihf hres.1
    obtain ⟨h2, ho2⟩ := iha hres.2
    have hsub : uAppHole? (uNestCanonSub [T] us nP) 0 nP (.app f₂ a₂) = none := by
      unfold uAppHole?
      cases hph : uPhApp? 0 (Expr.app f₂ a₂) nP with
      | none => rfl
      | some p =>
        obtain ⟨c, vs'⟩ := p
        have hne := uPhApp?_none_of_not_mentions hTfresh nP (.app hf ha)
          (by simp [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
                hres.1, hres.2]) c vs' hph
        simp only [Option.bind_some, uNestCanonSub]
        split
        · simp [hne.symm]
        · rfl
    exact ⟨by simp [uReplaceApps, hsub, h1, h2], by simp [uNestOcc, ho1, ho2]⟩
  | lam _ _ _ iht ihb =>
    intro hres
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    obtain ⟨h1, ho1⟩ := iht hres.1; obtain ⟨h2, ho2⟩ := ihb hres.2
    exact ⟨by simp [uReplaceApps, h1, h2], by simp [uNestOcc, ho1, ho2]⟩
  | forallE _ _ _ iht ihb =>
    intro hres
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    obtain ⟨h1, ho1⟩ := iht hres.1; obtain ⟨h2, ho2⟩ := ihb hres.2
    exact ⟨by simp [uReplaceApps, h1, h2], by simp [uNestOcc, ho1, ho2]⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro hres
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    obtain ⟨h1, ho1⟩ := iht hres.1.1; obtain ⟨h2, ho2⟩ := ihv hres.1.2; obtain ⟨h3, ho3⟩ := ihb hres.2
    exact ⟨by simp [uReplaceApps, h1, h2, h3], by simp [uNestOcc, ho1, ho2, ho3]⟩
  | proj s i _ ihe =>
    intro hres
    simp only [Expr.constsResolveShallow, Expr.eraseFvarTypes, Expr.constsResolve,
      Bool.and_eq_true] at hres
    have hne : s ≠ T := by
      intro heq; subst heq; simp [hTfresh] at hres
    obtain ⟨h1, ho1⟩ := ihe hres.2
    exact ⟨by simp [uReplaceApps, h1], by simp [uNestOcc, hne, ho1]⟩

private theorem liftN_natLitAV (zAV sAV : AnnotTerm) (n k : Nat)
    (hz : zAV.liftN 1 k = zAV) (hs : sAV.liftN 1 k = sAV) :
    (natLitAV zAV sAV n).liftN 1 k = natLitAV zAV sAV n := by
  induction n with
  | zero => exact hz
  | succ n ih => simp only [natLitAV, AnnotTerm.liftN, hs, ih]

private theorem liftN_charListAV (nilA consA ofNatA zAV sAV : AnnotTerm) (cs : List Char) (k : Nat)
    (h1 : nilA.liftN 1 k = nilA) (h2 : consA.liftN 1 k = consA)
    (h3 : ofNatA.liftN 1 k = ofNatA) (h4 : zAV.liftN 1 k = zAV) (h5 : sAV.liftN 1 k = sAV) :
    (charListAV nilA consA ofNatA zAV sAV cs).liftN 1 k =
      charListAV nilA consA ofNatA zAV sAV cs := by
  induction cs with
  | nil => exact h1
  | cons c cs ih =>
    simp only [charListAV, AnnotTerm.liftN, h2, h3, liftN_natLitAV zAV sAV _ k h4 h5, ih]

/-- Every free variable occurring in `e` has index strictly below `d`. -/
private def FVarsLt (d : Nat) : Expr md → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar k _ => k < d
  | .app f a => FVarsLt d f ∧ FVarsLt d a
  | .lam t b _ | .forallE t b _ => FVarsLt d t ∧ FVarsLt d b
  | .letE t v b _ => FVarsLt d t ∧ FVarsLt d v ∧ FVarsLt d b
  | .proj _ _ e => FVarsLt d e

private theorem fvarsLt_of_not_hasFvar (d : Nat) :
    ∀ {e : Expr md}, e.hasFvar = false → FVarsLt d e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | app f a ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ e ihe => intro h; exact ihe h

private theorem FVarsLt.mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    ∀ {e : Expr md}, FVarsLt d₁ e → FVarsLt d₂ e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | fvar _ _ => intro h; exact Nat.lt_of_lt_of_le h hle
  | app _ _ ihf iha => intro h; exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb => intro h; exact ⟨iht h.1, ihb h.2⟩
  | forallE _ _ _ iht ihb => intro h; exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb => intro h; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ihe => intro h; exact ihe h

private theorem FVarsLt.instantiate1 {d : Nat} {e v : Expr md}
    (he : FVarsLt d e) (hv : FVarsLt d v) (k : Nat) :
    FVarsLt d (e.instantiate1 v k) := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.instantiate1]; split
    · exact hv
    · split <;> trivial
  | sort _ | const _ _ | lit _ => trivial
  | fvar _ _ => exact he
  | app _ _ ihf iha => exact ⟨ihf he.1 k, iha he.2 k⟩
  | lam _ _ _ iht ihb => exact ⟨iht he.1 k, ihb he.2 (k + 1)⟩
  | forallE _ _ _ iht ihb => exact ⟨iht he.1 k, ihb he.2 (k + 1)⟩
  | letE _ _ _ _ iht ihv ihb => exact ⟨iht he.1 k, ihv he.2.1 k, ihb he.2.2 (k + 1)⟩
  | proj _ _ _ ihe => exact ihe he k

private theorem fvarsLt_openPisAtFvars :
    ∀ (k d : Nat) {e : Expr md} {fvs : List (Expr md)} {o : Expr md},
      FVarsLt d e → openPisAtFvars k e d = some (fvs, o) → FVarsLt (d + k) o := by
  intro k
  induction k with
  | zero =>
    intro d e fvs o he hop
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨_, rfl⟩ := hop; exact he
  | succ k ih =>
    intro d e fvs o he hop
    cases e with
    | forallE t b m =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨_, rfl⟩ := hop
        have h1 := ih (d + 1)
          ((he.2.mono (Nat.le_succ d)).instantiate1 (v := .fvar d t) (Nat.lt_succ_self d) 0) hop'
        rwa [show d + 1 + k = d + (k + 1) by omega] at h1
      · exact nomatch hop
    | _ => simp [openPisAtFvars] at hop

private theorem FVarsLt.getAppArgs {d : Nat} :
    ∀ {e : Expr md}, FVarsLt d e → ∀ a ∈ e.getAppArgs, FVarsLt d a
  | .app f a, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h.1.getAppArgs x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

/-- Core `denoteMeta` lifting lemma along `ExprShiftRel nP`: if `e₁` and `e₂` match under
`ExprShiftRel nP`, `nP ≤ d`, and `FVarsLt d e₁`, then `denoteMeta` at depth `d + 1` on `e₂`
is `ea.liftN 1 (d - nP)`. -/
private theorem denoteMeta_of_exprShiftRel {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat}
    (hacl : ∀ n φ k, (acval n φ).liftN 1 k = acval n φ) (nP : Nat) :
    ∀ {e₁ e₂ : Expr md}, ExprShiftRel nP e₁ e₂ →
      ∀ {d : Nat} {ea : AnnotTerm}, nP ≤ d → FVarsLt d e₁ →
        denoteMeta acval env ψ d e₁ = some ea →
        denoteMeta acval env ψ (d + 1) e₂ = some (ea.liftN 1 (d - nP))
  | _, _, .bvar _, _, _, _, _, h => by simp [denoteMeta] at h
  | _, _, .fvar k _ _, d, ea, hle, hlt, h => by
    have hkd : k < d := hlt
    rw [denoteMeta] at h ⊢
    obtain rfl := Option.some.inj h
    by_cases hkn : k < nP
    · rw [if_pos hkn]
      simp only [AnnotTerm.liftN, show ¬ (d - 1 - k < d - nP) by omega, ↓reduceIte]
      congr 2; omega
    · rw [if_neg hkn]
      simp only [AnnotTerm.liftN, show d - 1 - k < d - nP by omega, ↓reduceIte]
      congr 2; omega
  | _, _, .sort u, d, ea, _, _, h => by
    rw [denoteMeta] at h ⊢
    obtain rfl := Option.some.inj h; rfl
  | _, _, .const n us, d, ea, _, _, h => by
    rw [denoteMeta] at h ⊢
    cases hf : env.find? n with
    | none => rw [hf] at h; exact nomatch h
    | some ci =>
      rw [hf] at h
      dsimp only at h ⊢
      by_cases hlen : us.length = ci.toConstantVal.levelParams.length
      · rw [if_pos hlen] at h ⊢
        obtain rfl := Option.some.inj h
        rw [hacl n _ (d - nP)]
      · rw [if_neg hlen] at h; exact nomatch h
  | _, _, .lit l, d, ea, _, _, h => by
    cases l with
    | natVal n =>
      rw [denoteMeta] at h ⊢
      by_cases hsup : Ix.Kernel.natLitSupported env = true
      · rw [if_pos hsup] at h ⊢
        obtain rfl := Option.some.inj h
        rw [liftN_natLitAV _ _ n (d - nP) (hacl _ _ _) (hacl _ _ _)]
      · rw [if_neg hsup] at h; exact nomatch h
    | strVal s =>
      rw [denoteMeta] at h ⊢
      by_cases hsup : Ix.Kernel.strLitSupported env = true
      · rw [if_pos hsup] at h ⊢
        obtain rfl := Option.some.inj h
        refine congrArg some ?_
        rw [AnnotTerm.liftN, hacl]
        congr 1
        refine (liftN_charListAV _ _ _ _ _ s.toList (d - nP) ?_ ?_ (hacl _ _ _) (hacl _ _ _) (hacl _ _ _)).symm
        · rw [AnnotTerm.liftN, hacl, hacl]
        · rw [AnnotTerm.liftN, hacl, hacl]
      · rw [if_neg hsup] at h; exact nomatch h
  | _, _, .app hf ha, d, ea, hle, hlt, h => by
    obtain ⟨fa, aa, hf', ha', rfl⟩ := denoteMeta_app_inv h
    rw [denoteMeta, denoteMeta_of_exprShiftRel hacl nP hf hle hlt.1 hf',
      denoteMeta_of_exprShiftRel hacl nP ha hle hlt.2 ha']
    rfl
  | _, _, @ExprShiftRel.lam _ _ t₁ t₂ b₁ b₂ m ht hb, d, ea, hle, hlt, h => by
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_lam_inv h
    have hfv : ExprShiftRel nP (.fvar d t₁) (.fvar (d + 1) t₂) := by
      have := ExprShiftRel.fvar (md := md) (nP := nP) d t₁ t₂
      rwa [if_neg (by omega)] at this
    have hltB : FVarsLt (d + 1) (b₁.instantiate1 (.fvar d t₁)) :=
      (hlt.2.mono (Nat.le_succ d)).instantiate1 (v := .fvar d t₁) (Nat.lt_succ_self d) 0
    have hba' := denoteMeta_of_exprShiftRel hacl nP (hb.instantiate1 hfv 0) (by omega) hltB hba
    rw [show d + 1 - nP = d - nP + 1 by omega] at hba'
    rw [denoteMeta, denoteMeta_of_exprShiftRel hacl nP ht hle hlt.1 hta, hba']
    rfl
  | _, _, @ExprShiftRel.forallE _ _ t₁ t₂ b₁ b₂ m ht hb, d, ea, hle, hlt, h => by
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv h
    have hfv : ExprShiftRel nP (.fvar d t₁) (.fvar (d + 1) t₂) := by
      have := ExprShiftRel.fvar (md := md) (nP := nP) d t₁ t₂
      rwa [if_neg (by omega)] at this
    have hltB : FVarsLt (d + 1) (b₁.instantiate1 (.fvar d t₁)) :=
      (hlt.2.mono (Nat.le_succ d)).instantiate1 (v := .fvar d t₁) (Nat.lt_succ_self d) 0
    have hba' := denoteMeta_of_exprShiftRel hacl nP (hb.instantiate1 hfv 0) (by omega) hltB hba
    rw [show d + 1 - nP = d - nP + 1 by omega] at hba'
    rw [denoteMeta, denoteMeta_of_exprShiftRel hacl nP ht hle hlt.1 hta, hba']
    rfl
  | _, _, .letE _ _ _ _, _, _, _, _, h => by rw [denoteMeta] at h; exact nomatch h
  | _, _, @ExprShiftRel.proj _ _ s i e₁' e₂' he, d, ea, hle, hlt, h => by
    rw [denoteMeta] at h ⊢
    cases hde : denoteMeta acval env ψ d e₁' with
    | none => rw [hde] at h; exact nomatch h
    | some ea0 =>
      rw [hde] at h
      rw [denoteMeta_of_exprShiftRel hacl nP he hle hlt hde]
      simp only [bind, Option.bind] at h ⊢
      cases hfp : env.findProj? s i with
      | none =>
        rw [hfp] at h
        dsimp only at h ⊢
        rcases i with _ | _ | i
        · obtain rfl := Option.some.inj h; rfl
        · obtain rfl := Option.some.inj h; rfl
        · exact nomatch h
      | some entry =>
        rw [hfp] at h
        dsimp only at h ⊢
        unfold projNodeAV? at h ⊢
        by_cases hle' : entry.off ≤ 1
        · rw [if_pos hle'] at h ⊢
          obtain rfl := Option.some.inj h
          simp [projAV_liftN]
        · rw [if_neg hle'] at h ⊢
          cases hfc : env.find? (Ix.Kernel.projChainKey s i) with
          | none => rw [hfc] at h; exact nomatch h
          | some ci =>
            rw [hfc] at h
            obtain rfl := Option.some.inj h
            simp [AnnotTerm.liftN, hacl]
termination_by e₁ _ _ _ _ _ _ => e₁.sizeB
decreasing_by
  all_goals first
  | (simp [Expr.sizeB]; omega)
  | (rw [Expr.sizeB_instantiate1 _ rfl]; simp [Expr.sizeB]; omega)
  | (simp [Expr.sizeB])

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, ListRel R as bs → as.length = bs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg Nat.succ h.length_eq

private theorem ListRel.append {α β : Type} {R : α → β → Prop} :
    ∀ {as₁ as₂ : List α} {bs₁ bs₂ : List β},
      ListRel R as₁ bs₁ → ListRel R as₂ bs₂ → ListRel R (as₁ ++ as₂) (bs₁ ++ bs₂)
  | [], _, [], _, .nil, h₂ => h₂
  | _ :: _, _, _ :: _, _, .cons h h₁, h₂ => .cons h (h₁.append h₂)

private theorem ListRel.append_inv {α β : Type} {R : α → β → Prop} :
    ∀ {as₁ as₂ : List α} {bs₁ bs₂ : List β},
      as₁.length = bs₁.length → ListRel R (as₁ ++ as₂) (bs₁ ++ bs₂) →
      ListRel R as₁ bs₁ ∧ ListRel R as₂ bs₂
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | _ :: _, _, _ :: _, _, hlen, .cons ha htl =>
    let ⟨h1, h2⟩ := htl.append_inv (Nat.succ.inj hlen)
    ⟨.cons ha h1, h2⟩
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen

private theorem expr_mkAppN_append (f : Expr md) (as bs : List (Expr md)) :
    Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

private theorem expr_mkAppN_singleton (f a : Expr md) :
    Expr.mkAppN f [a] = .app f a := rfl

private theorem uPhApp?_mkAppN_params {T : Key md} {us : List Level} {nP : Nat} :
    ∀ (k : Nat) {fvs : List (Expr md)} {args₂ : List (Expr md)},
      k ≤ nP →
      fvs.length = k →
      (∀ j x, fvs[j]? = some x → ∃ ty, x = Expr.fvar j ty) →
      ListRel (ExprShiftRel nP) fvs args₂ →
      uPhApp? 0 (Expr.mkAppN (.const T us) args₂) k = some (T, us)
  | 0, [], [], _, _, _, .nil => rfl
  | 0, _ :: _, _, _, hlen, _, _ => by simp at hlen
  | 0, [], _ :: _, _, _, _, hr => by cases hr
  | k + 1, fvs, args₂, hle, hlen, hidx, hr => by
    rcases List.eq_nil_or_concat fvs with rfl | ⟨fvs', x, rfl⟩
    · simp at hlen
    rcases List.eq_nil_or_concat args₂ with rfl | ⟨args₂', y, rfl⟩
    · have := hr.length_eq; simp at this
    rw [List.concat_eq_append] at hlen hidx ⊢
    rw [List.concat_eq_append, List.concat_eq_append] at hr
    have hlen' : fvs'.length = k := by simpa using hlen
    have hlen2' : args₂'.length = k := by
      have := hr.length_eq; simp [hlen'] at this; exact this.symm
    have hrApp := hr.append_inv (by rw [hlen', hlen2'])
    obtain ⟨ty, rfl⟩ := hidx k x (by
      rw [List.getElem?_append_right (by omega), hlen', Nat.sub_self]; rfl)
    have hry : ExprShiftRel nP (.fvar k ty) y := by
      cases hrApp.2 with | cons hy _ => exact hy
    cases hry with
    | fvar _ _ ty₂ =>
      rw [if_pos (by omega)]
      rw [expr_mkAppN_append, expr_mkAppN_singleton]
      simp only [uPhApp?, Nat.zero_add, ↓reduceIte]
      exact uPhApp?_mkAppN_params k (by omega) hlen'
        (fun j x' hj => hidx j x' (by
          rw [List.getElem?_append_left (by
            have := (List.getElem?_eq_some_iff.mp hj).1; omega)]; exact hj))
        hrApp.1

private theorem exprShiftRel_getApp {nP : Nat} :
    ∀ {e₁ e₂ : Expr md}, ExprShiftRel nP e₁ e₂ →
      ExprShiftRel nP e₁.getAppFn e₂.getAppFn ∧
      ListRel (ExprShiftRel nP) e₁.getAppArgs e₂.getAppArgs := by
  intro e₁ e₂ hr
  induction hr with
  | app hf ha ihf _ =>
    simp only [Expr.getAppFn, Expr.getAppArgs]
    exact ⟨ihf.1, ihf.2.append (.cons ha .nil)⟩
  | bvar k => exact ⟨.bvar k, .nil⟩
  | fvar k _ _ => exact ⟨.fvar k _ _, .nil⟩
  | sort u => exact ⟨.sort u, .nil⟩
  | const n us => exact ⟨.const n us, .nil⟩
  | lit l => exact ⟨.lit l, .nil⟩
  | lam m ht hb => exact ⟨.lam m ht hb, .nil⟩
  | forallE m ht hb => exact ⟨.forallE m ht hb, .nil⟩
  | letE lm ht hv hb => exact ⟨.letE lm ht hv hb, .nil⟩
  | proj s i he => exact ⟨.proj s i he, .nil⟩

private theorem uReplaceApps_mkAppN_recApp {env₀ : Env md} {T : Key md} {us : List Level}
    {nP : Nat} (hTfresh : env₀.find? T = none)
    {e₁ e₂ : Expr md} {fvsP : List (Expr md)}
    (hr : ExprShiftRel nP e₁ e₂)
    (hfn : e₁.getAppFn = .const T us)
    (hpf : e₁.getAppArgs.take nP = fvsP)
    (hlenP : fvsP.length = nP)
    (hidxP : ∀ j x, fvsP[j]? = some x → ∃ ty, x = Expr.fvar j ty)
    (hresIdx : ∀ a ∈ e₁.getAppArgs.drop nP, a.constsResolveShallow env₀ = true) :
    ∃ idxArgs₂ : List (Expr md),
      ListRel (ExprShiftRel nP) (e₁.getAppArgs.drop nP) idxArgs₂ ∧
      uReplaceApps (uNestCanonSub [T] us nP) 0 nP e₂ =
        Expr.mkAppN (.fvar nP (.sort .zero)) idxArgs₂ ∧
      uNestOcc [T] 0 0 (uReplaceApps (uNestCanonSub [T] us nP) 0 nP e₂) = false := by
  obtain ⟨hrFn, hrArgs⟩ := exprShiftRel_getApp hr
  rw [hfn] at hrFn
  have hfn₂ : e₂.getAppFn = .const T us := by
    generalize h : e₂.getAppFn = g at hrFn
    cases hrFn; rfl
  have hlenGe : nP ≤ e₁.getAppArgs.length := by
    have := congrArg List.length hpf; rw [List.length_take, hlenP] at this; omega
  have hlenEq : e₁.getAppArgs.length = e₂.getAppArgs.length := hrArgs.length_eq
  have hsplit₁ : e₁.getAppArgs = fvsP ++ e₁.getAppArgs.drop nP := by
    rw [← hpf, List.take_append_drop]
  have hsplit₂ : e₂.getAppArgs = e₂.getAppArgs.take nP ++ e₂.getAppArgs.drop nP :=
    (List.take_append_drop nP e₂.getAppArgs).symm
  rw [hsplit₁, hsplit₂] at hrArgs
  have hrParts := hrArgs.append_inv (by rw [hlenP, List.length_take, ← hlenEq]; omega)
  have he₂ : e₂ = Expr.mkAppN (Expr.mkAppN (.const T us) (e₂.getAppArgs.take nP))
      (e₂.getAppArgs.drop nP) := by
    rw [← expr_mkAppN_append, ← hsplit₂, ← hfn₂, Expr.mkAppN_getApp]
  have hhead : uReplaceApps (uNestCanonSub [T] us nP) 0 nP
      (Expr.mkAppN (.const T us) (e₂.getAppArgs.take nP)) = .fvar nP (.sort .zero) := by
    have hph := uPhApp?_mkAppN_params (T := T) (us := us) nP (Nat.le_refl nP) hlenP hidxP hrParts.1
    have hhole : uAppHole? (uNestCanonSub [T] us nP) 0 nP
        (Expr.mkAppN (.const T us) (e₂.getAppArgs.take nP)) = some (.fvar nP (.sort .zero)) := by
      simp [uAppHole?, hph, uNestCanonSub]
    rcases List.eq_nil_or_concat (e₂.getAppArgs.take nP) with hnil | ⟨ps', last, hcat⟩
    · rw [hnil] at hhole ⊢
      simp only [Expr.mkAppN] at hhole ⊢
      simp [uReplaceApps, hhole]
    · rw [hcat, List.concat_eq_append, expr_mkAppN_append, expr_mkAppN_singleton] at hhole ⊢
      simp [uReplaceApps, hhole]
  have hgoR : ∀ (k : Nat) (as₁ as₂ : List (Expr md)), as₁.length = k →
      ListRel (ExprShiftRel nP) as₁ as₂ →
      (∀ a ∈ as₁, a.constsResolveShallow env₀ = true) →
      uReplaceApps (uNestCanonSub [T] us nP) 0 nP
        (Expr.mkAppN (Expr.mkAppN (.const T us) (e₂.getAppArgs.take nP)) as₂) =
        Expr.mkAppN (.fvar nP (.sort .zero)) as₂ ∧
      uNestOcc [T] 0 0 (Expr.mkAppN (.fvar nP (.sort .zero)) as₂) = false := by
    intro k
    induction k with
    | zero =>
      intro as₁ as₂ hlen hfa _
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      cases hfa
      exact ⟨hhead, by simp [Expr.mkAppN, uNestOcc]⟩
    | succ k ih =>
      intro as₁ as₂ hlen hfa hres
      rcases List.eq_nil_or_concat as₁ with rfl | ⟨as₁', a₁, rfl⟩
      · simp at hlen
      rcases List.eq_nil_or_concat as₂ with rfl | ⟨as₂', a₂, rfl⟩
      · have := hfa.length_eq; simp at this
      rw [List.concat_eq_append] at hlen hres ⊢
      rw [List.concat_eq_append, List.concat_eq_append] at hfa
      have hl1 : as₁'.length = k := by simpa using hlen
      have hl2 : as₂'.length = k := by have := hfa.length_eq; simp [hl1] at this; exact this.symm
      have hsp := hfa.append_inv (by rw [hl1, hl2])
      have ha : ExprShiftRel nP a₁ a₂ := by cases hsp.2 with | cons h _ => exact h
      have hresA : a₁.constsResolveShallow env₀ = true := hres a₁ (by simp)
      obtain ⟨hrA, hoA⟩ := uReplaceApps_id_and_occ_false (us := us) hTfresh ha hresA
      obtain ⟨hprev, hoprev⟩ := ih as₁' as₂' hl1 hsp.1 (fun x hx => hres x (List.mem_append_left _ hx))
      have hneHole : uPhApp? 0 (.app (Expr.mkAppN (Expr.mkAppN (.const T us)
          (e₂.getAppArgs.take nP)) as₂') a₂) nP = none := by
        have hargLen : ∀ (m : Nat) (x : Expr md) (c : Key md) (vs : List Level),
            uPhApp? 0 x m = some (c, vs) → x.getAppArgs.length = m := by
          intro m
          induction m with
          | zero => intro x c vs hx; cases x <;> simp [uPhApp?] at hx; rfl
          | succ m ihm =>
            intro x c vs hx
            cases x with
            | app f a =>
              cases a with
              | fvar j _ =>
                simp only [uPhApp?] at hx
                split at hx
                · simp only [Expr.getAppArgs, List.length_append, List.length_singleton, ihm f c vs hx]
                · exact nomatch hx
              | _ => simp [uPhApp?] at hx
            | _ => simp [uPhApp?] at hx
        cases hq : uPhApp? 0 (.app (Expr.mkAppN (Expr.mkAppN (.const T us)
            (e₂.getAppArgs.take nP)) as₂') a₂) nP with
        | none => rfl
        | some p =>
          have hlenQ := hargLen nP _ p.1 p.2 hq
          simp only [Expr.getAppArgs, List.length_append, List.length_singleton] at hlenQ
          rw [Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at hlenQ
          simp only [Expr.getAppArgs, List.nil_append, List.length_append,
            List.length_take, ← hlenEq] at hlenQ
          omega
      rw [expr_mkAppN_append, expr_mkAppN_singleton, expr_mkAppN_append, expr_mkAppN_singleton]
      refine ⟨?_, ?_⟩
      · simp only [uReplaceApps, uAppHole?, hneHole, Option.bind_none, Option.getD_none, hprev, hrA]
      · simp only [uNestOcc, hoprev, hoA, Bool.or_self]
  obtain ⟨hrep, hocc⟩ := hgoR _ _ _ rfl hrParts.2 hresIdx
  have hrep' : uReplaceApps (uNestCanonSub [T] us nP) 0 nP e₂ =
      Expr.mkAppN (.fvar nP (.sort .zero)) (e₂.getAppArgs.drop nP) :=
    (congrArg (uReplaceApps (uNestCanonSub [T] us nP) 0 nP) he₂).trans hrep
  refine ⟨e₂.getAppArgs.drop nP, hrParts.2, hrep', ?_⟩
  rw [hrep']; exact hocc

private theorem denoteMeta_mkAppN_of_spine {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} {d : Nat} :
    ∀ {f : Expr md} {fa : AnnotTerm} {as : List (Expr md)} {vs : List AnnotTerm},
      denoteMeta acval env ψ d f = some fa →
      DenoteMetaSpine acval env ψ d as vs →
      denoteMeta acval env ψ d (Expr.mkAppN f as) = some (AnnotTerm.mkAppN fa vs)
  | _, _, [], [], hf, .nil => hf
  | f, fa, a :: as, v :: vs, hf, .cons ha htl => by
    simp only [Expr.mkAppN, AnnotTerm.mkAppN]
    exact denoteMeta_mkAppN_of_spine (by rw [denoteMeta, hf, ha]; rfl) htl

private theorem denoteMetaSpine_of_exprShiftRel {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat}
    (hacl : ∀ n φ k, (acval n φ).liftN 1 k = acval n φ) {nP d : Nat} (hle : nP ≤ d) :
    ∀ {as₁ as₂ : List (Expr md)} {vs : List AnnotTerm},
      (∀ a ∈ as₁, FVarsLt d a) →
      ListRel (ExprShiftRel nP) as₁ as₂ →
      DenoteMetaSpine acval env ψ d as₁ vs →
      DenoteMetaSpine acval env ψ (d + 1) as₂ (vs.map (·.liftN 1 (d - nP)))
  | [], [], [], _, .nil, .nil => .nil
  | a :: _, _ :: _, _ :: _, hlt, .cons ha htl, .cons hda hdtl =>
    .cons (denoteMeta_of_exprShiftRel hacl nP ha hle (hlt a (.head _)) hda)
      (denoteMetaSpine_of_exprShiftRel hacl hle (fun x hx => hlt x (.tail _ hx)) htl hdtl)

end AliasAndShiftKit

/-! ## Part 4: Native hole-field representation, `LfpDatum`, `FitAcc`, and `LfpClause` -/

section NativeLfpConstruction

/-- Lift a reflexive field's telescope past the single hole variable at position `i`
(exact 1-binder counterpart to `FixLeafI.liftTele2`). -/
def liftTele1 (i : Nat) (tl : List (Nat × Nat × AnnotTerm)) : List (Nat × Nat × AnnotTerm) :=
  (List.range tl.length).map fun k =>
    let d := tl.getD k default
    (d.1, d.2.1, d.2.2.liftN 1 (i + k))

theorem liftTele1_nil (i : Nat) : liftTele1 i [] = [] := rfl

theorem liftTele1_length (i : Nat) (tl : List (Nat × Nat × AnnotTerm)) :
    (liftTele1 i tl).length = tl.length := by simp [liftTele1]

theorem liftTele1_cons (i : Nat) (d : Nat × Nat × AnnotTerm) (tl : List (Nat × Nat × AnnotTerm)) :
    liftTele1 i (d :: tl) = (d.1, d.2.1, d.2.2.liftN 1 i) :: liftTele1 (i + 1) tl := by
  unfold liftTele1
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [List.getD_cons_zero, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, List.getD_cons_succ]
  rw [show i + (k + 1) = i + 1 + k by omega]

/-- Hole-frame field entry at position `i` for a native constructor:
* ordinary: `F.liftN 1 i`
* recursive/reflexive: `mkPisAV (liftTele1 i tl) (mkAppN (.bvar (i + tl.length)) (Eis.map (·.liftN 1 (i + tl.length))))`. -/
def nativeHoleField (rs : List Bool) (tls : List (List (Nat × Nat × AnnotTerm)))
    (Eis : List (List AnnotTerm)) (F : AnnotTerm) (i : Nat) : AnnotTerm :=
  if rs.getD i false then
    let tl := tls.getD i []
    mkPisAV (liftTele1 i tl)
      (AnnotTerm.mkAppN (.bvar (i + tl.length))
        ((Eis.getD i []).map (·.liftN 1 (i + tl.length))))
  else
    F.liftN 1 i

/-- All hole-frame fields of a native constructor from position `i` onwards. -/
def nativeHoleFieldsGo (rs : List Bool) (tls : List (List (Nat × Nat × AnnotTerm)))
    (Eis : List (List AnnotTerm)) : List AnnotTerm → Nat → List AnnotTerm
  | [], _ => []
  | F :: Fs, i => nativeHoleField rs tls Eis F i :: nativeHoleFieldsGo rs tls Eis Fs (i + 1)

theorem nativeHoleFieldsGo_length (rs : List Bool) (tls : List (List (Nat × Nat × AnnotTerm)))
    (Eis : List (List AnnotTerm)) :
    ∀ (Fs : List AnnotTerm) (i : Nat), (nativeHoleFieldsGo rs tls Eis Fs i).length = Fs.length
  | [], _ => rfl
  | _ :: Fs, i => by simp [nativeHoleFieldsGo, nativeHoleFieldsGo_length rs tls Eis Fs (i + 1)]

theorem nativeHoleFieldsGo_getElem? (rs : List Bool) (tls : List (List (Nat × Nat × AnnotTerm)))
    (Eis : List (List AnnotTerm)) :
    ∀ (Fs : List AnnotTerm) (i k : Nat),
      (nativeHoleFieldsGo rs tls Eis Fs i)[k]? =
        Fs[k]?.map fun F => nativeHoleField rs tls Eis F (i + k)
  | [], _, _ => rfl
  | F :: Fs, i, 0 => by simp [nativeHoleFieldsGo]
  | F :: Fs, i, k + 1 => by
    simp only [nativeHoleFieldsGo, List.getElem?_cons_succ]
    rw [nativeHoleFieldsGo_getElem? rs tls Eis Fs (i + 1) k,
      show i + 1 + k = i + (k + 1) by omega]

/-- The 1-member `LfpDatum` of a native inductive block, built over its real constructor
field readings `FssReal ψ = fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)`. -/
noncomputable def nativeLfpDatum (V : Type w) [SetTheory V]
    (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat))
    (ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm))
    (uAV : (LevelParam → Nat) → Nat)
    (dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm))
    (esF : Nat → (LevelParam → Nat) → List AnnotTerm)
    (ksF : Nat → List RecFieldKind)
    (eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm))
    (tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))) :
    LfpDatum V md where
  names := [p.cvT.name]
  k := 1
  N := 1
  w := fun ψ => p.resSort.eval ψ
  params := fun ψ => ((ppsAll ψ).take p.nP).map (·.2.2)
  pars := fun _ ψ => ((ppsAll ψ).take p.nP).map (·.2.2)
  ids := fun _ ψ => ((ppsAll ψ).drop p.nP).map (·.2.2)
  u := fun _ ψ => uAV ψ
  Φ := fun ψ ρp X _ =>
    famFI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)) p.nIdx
      (rssOfK ksF ctorsA.length)
      (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
      (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
      (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
      (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
      (X 0)
  inj := fun ψ _ j fs =>
    injW (p.resSort.eval ψ) j (if p.resSort.eval ψ = 0 then pt else mkTower (fs ++ [pt]))
  nctors := fun _ => ctorsA.length
  ctorName := fun _ j => (ctorsA.getD j default).1.name
  fields := fun ψ _ j =>
    nativeHoleFieldsGo (rsOf (ksF j)) (tssF j ψ) (eissF j ψ)
      (((dsF j ψ).drop p.nP).map (·.2.2)) 0
  resIdx := fun ψ _ j =>
    (esF j ψ).map (·.liftN 1 (ctorsA.getD j default).2)

section HoleFrameFacts

variable {V : Type w} [SetTheory V]

private theorem interp_lift1_hole {ρp : Nat → V} (F : AnnotTerm) (as : List V) (h : V) :
    interp V (consList as (cons h ρp)) (F.liftN 1 as.length) = interp V (consList as ρp) F := by
  rw [interp_liftN, shiftE_consList_len, show (1 : Nat) = 0 + 1 from rfl,
    shiftE_succ_cons, shiftE_zero_zero]

private theorem wellDenoted_lift1_hole {ρp : Nat → V} (F : AnnotTerm) (as : List V) (h : V) :
    WellDenoted V (consList as (cons h ρp)) (F.liftN 1 as.length) ↔
      WellDenoted V (consList as ρp) F := by
  rw [WellDenoted_liftN, shiftE_consList_len, show (1 : Nat) = 0 + 1 from rfl,
    shiftE_succ_cons, shiftE_zero_zero]

omit [SetTheory V] in
private theorem hole_at_asLen (ρp : Nat → V) (as : List V) (h : V) :
    consList as (cons h ρp) as.length = h := by
  have := consList_apply_add as (cons h ρp) 0
  rwa [Nat.zero_add] at this

private theorem spineFit_liftTele1 {ρp : Nat → V} (h : V) :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) (as bs : List V),
      SpineFit (consList as (cons h ρp)) ((liftTele1 as.length tl).map (·.2.2)) bs ↔
        SpineFit (consList as ρp) (tl.map (·.2.2)) bs
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => by simp [liftTele1_cons, SpineFit]
  | d :: tl, as, b :: bs => by
    rw [liftTele1_cons, List.map_cons, List.map_cons]
    show b ∈ˢ interp V (consList as (cons h ρp)) (d.2.2.liftN 1 as.length) ∧ _ ↔
      b ∈ˢ interp V (consList as ρp) d.2.2 ∧ _
    rw [interp_lift1_hole, consList_snoc', consList_snoc']
    have ih := spineFit_liftTele1 (ρp := ρp) h tl (as ++ [b]) bs
    rw [length_snoc'] at ih
    rw [ih]

private theorem piTele_liftTele1 {w : Nat} {ρp : Nat → V} (h : V) {B : List V → V} :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) (as acc : List V),
      piTele w (teleOfFields (consList as (cons h ρp)) ((liftTele1 as.length tl).map (·.2.2))) B acc
        = piTele w (teleOfFields (consList as ρp) (tl.map (·.2.2))) B acc
  | [], _, _ => rfl
  | d :: tl, as, acc => by
    rw [liftTele1_cons, List.map_cons, List.map_cons]
    simp only [teleOfFields, piTele]
    rw [interp_lift1_hole]
    refine piR_congr fun a _ => ?_
    rw [consList_snoc', consList_snoc']
    have ih := piTele_liftTele1 (w := w) (ρp := ρp) h (B := B) tl (as ++ [a]) (acc ++ [a])
    rw [length_snoc'] at ih
    exact ih

private theorem fieldsOkB_liftTele1 {w : Nat} {ρp : Nat → V} (h : V) :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) (as : List V),
      FieldsOkB w (consList as ρp) (tl.map (·.2.2)) →
      FieldsOkB w (consList as (cons h ρp)) ((liftTele1 as.length tl).map (·.2.2))
  | [], _, _ => trivial
  | d :: tl, as, hF => by
    rw [liftTele1_cons, List.map_cons]
    rw [List.map_cons] at hF
    obtain ⟨hok, hbnd, hrest⟩ := hF
    refine ⟨(wellDenoted_lift1_hole _ as h).mpr hok,
      fun hw => by rw [interp_lift1_hole]; exact hbnd hw, fun a ha => ?_⟩
    rw [interp_lift1_hole] at ha
    rw [consList_snoc']
    have ih := fieldsOkB_liftTele1 h tl (as ++ [a]) (by rw [← consList_snoc']; exact hrest a ha)
    rw [length_snoc'] at ih
    exact ih

private theorem holeFam_appChainOk_aux {w : Nat} :
    ∀ {Fs : List AnnotTerm} {ρ : Nat → V} {g : List V → V} {as : List V},
      SpineFit ρ Fs as →
      (∀ vs, SpineFit ρ Fs vs → g vs ∈ˢ (univ w : V)) →
      holeFam ρ Fs g ∈ˢ piTele 1 (teleOfFields ρ Fs) (fun _ => (univ w : V)) [] ∧
      AppChainOk (holeFam ρ Fs g) as
  | [], _, _, [], _, hg => ⟨by simpa [holeFam, piTele] using hg [] trivial,
      fun _ hl => absurd hl (Nat.not_lt_zero _)⟩
  | [], _, _, _ :: _, hsp, _ => hsp.elim
  | _ :: _, _, _, [], hsp, _ => hsp.elim
  | F :: Fs, ρ, g, a :: as, hsp, hg => by
    have hpi : holeFam ρ (F :: Fs) g ∈ˢ
        piR 1 (interp V ρ F)
          (fun x => piTele 1 (teleOfFields (cons x ρ) Fs) (fun _ => (univ w : V)) [x]) := by
      -- `piTele 1` ignores `acc` since body is constant `univ w`
      have hconst : ∀ (Gs : List AnnotTerm) (σ : Nat → V) (acc₁ acc₂ : List V),
          piTele 1 (teleOfFields σ Gs) (fun _ => (univ w : V)) acc₁ =
          piTele 1 (teleOfFields σ Gs) (fun _ => (univ w : V)) acc₂ := by
        intro Gs
        induction Gs with
        | nil => intro _ _ _; rfl
        | cons G Gs ih =>
          intro σ acc₁ acc₂
          simp only [teleOfFields, piTele]
          exact piR_congr fun x _ => ih (cons x σ) (acc₁ ++ [x]) (acc₂ ++ [x])
      show lamR 1 (interp V ρ F) _ ∈ˢ piR 1 (interp V ρ F) _
      rw [lamR_pos (by decide), piR_pos (by decide)]
      refine graph_mem_piSet fun x hx => ?_
      have hmemX : ∀ (Gs : List AnnotTerm) (σ : Nat → V) (h : List V → V),
          (∀ vs, SpineFit σ Gs vs → h vs ∈ˢ (univ w : V)) →
          holeFam σ Gs h ∈ˢ piTele 1 (teleOfFields σ Gs) (fun _ => (univ w : V)) [] := by
        intro Gs
        induction Gs with
        | nil => intro σ h hh; simpa [holeFam, piTele] using hh [] trivial
        | cons G Gs ihG =>
          intro σ h hh
          show lamR 1 (interp V σ G) _ ∈ˢ piR 1 (interp V σ G) _
          rw [lamR_pos (by decide), piR_pos (by decide)]
          refine graph_mem_piSet fun y hy => ?_
          rw [hconst Gs (cons y σ) ([] ++ [y]) []]
          exact ihG (cons y σ) (fun vs => h (y :: vs)) (fun vs hvs => hh (y :: vs) ⟨hy, hvs⟩)
      rw [hconst Fs (cons x ρ) [x] []]
      exact hmemX Fs (cons x ρ) (fun vs => g (x :: vs)) (fun vs hvs => hg (x :: vs) ⟨hx, hvs⟩)
    obtain ⟨_, hchain⟩ := holeFam_appChainOk_aux (Fs := Fs) (ρ := cons a ρ)
      (g := fun vs => g (a :: vs)) (as := as) hsp.2 (fun vs hvs => hg (a :: vs) ⟨hsp.1, hvs⟩)
    refine ⟨hpi, fun l hl => ?_⟩
    cases l with
    | zero =>
      refine ⟨1, interp V ρ F,
        fun x => piTele 1 (teleOfFields (cons x ρ) Fs) (fun _ => (univ w : V)) [x],
        by simpa using hpi, by simpa using hsp.1, fun h0 => absurd h0 (by decide)⟩
    | succ l =>
      obtain ⟨v, A, B, h1, h2, h3⟩ := hchain l (by simpa using hl)
      refine ⟨v, A, B, ?_, ?_, h3⟩
      · show ((a :: as).take (l + 1)).foldl app (holeFam ρ (F :: Fs) g) ∈ˢ _
        rw [List.take_succ_cons, List.foldl_cons]
        have happ : app (holeFam ρ (F :: Fs) g) a =
            holeFam (cons a ρ) Fs (fun vs => g (a :: vs)) :=
          app_lamR_pos (by decide) hsp.1
        rwa [happ]
      · simpa only [List.getD_cons_succ] using h2

/-- A native hole field at the hole frame reads identically to `slotSet` (for recursive /
reflexive fields) or `F` (for ordinary fields) and is `WellDenoted` whenever `SlotFit` holds. -/
private theorem interp_nativeHoleField_rec {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {rs : List Bool} {tls : List (List (Nat × Nat × AnnotTerm))} {Eis : List (List AnnotTerm)}
    {X : V} (F : AnnotTerm) (as : List V)
    (hri : rs.getD as.length false = true)
    (hfit : SlotFit u w ρp Ids (tls.getD as.length []) (Eis.getD as.length []) as) :
    interp V (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        (nativeHoleField rs tls Eis F as.length) =
      slotSet w u (consList as ρp) (tls.getD as.length []) (Eis.getD as.length []) X := by
  let h := holeFam ρp Ids fun vs => app X (tupW u vs)
  unfold nativeHoleField slotSet
  rw [if_pos hri, ← piTele_liftTele1 h (tls.getD as.length []) as []]
  refine interp_mkPisAV_piTele (v := w) ?_ ?_
  · intro d hd
    unfold liftTele1 at hd
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    let tl := tls.getD as.length []
    have hk' : k < tl.length := List.mem_range.mp hk
    have hmem : tl.getD k default ∈ tl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
      exact List.getElem_mem hk'
    exact hfit.2.1 (tl.getD k default) hmem
  · intro bs hbs
    rw [spineFit_liftTele1 h] at hbs
    have hlen : bs.length = (tls.getD as.length []).length := by
      rw [hbs.length_eq, List.length_map]
    obtain ⟨_, hspE⟩ := hfit.2.2 bs hbs
    simp only [List.nil_append]
    rw [← consList_append, interp_mkAppN_foldl, interp_bvar,
      show as.length + (tls.getD as.length []).length = (as ++ bs).length by simp [hlen],
      hole_at_asLen, List.map_map]
    have hmap : ((Eis.getD as.length []).map
        (interp V (consList (as ++ bs) (cons h ρp)) ∘ (·.liftN 1 (as ++ bs).length))) =
        (Eis.getD as.length []).map (interp V (consList (as ++ bs) ρp)) :=
      List.map_congr_left fun E _ => interp_lift1_hole E (as ++ bs) h
    rw [hmap, holeFam_app _ hspE, consList_append]

private theorem wellDenoted_nativeHoleField_rec {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {rs : List Bool} {tls : List (List (Nat × Nat × AnnotTerm))} {Eis : List (List AnnotTerm)}
    {X : V} (hX : X ∈ˢ lfpFamSpace V w (idxSet u ρp Ids)) (F : AnnotTerm) (as : List V)
    (hri : rs.getD as.length false = true)
    (hfit : SlotFit u w ρp Ids (tls.getD as.length []) (Eis.getD as.length []) as) :
    WellDenoted V (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        (nativeHoleField rs tls Eis F as.length) ∧
    (w ≠ 0 → slotSet w u (consList as ρp) (tls.getD as.length []) (Eis.getD as.length []) X ∈ˢ (univ w : V)) := by
  let h := holeFam ρp Ids fun vs => app X (tupW u vs)
  constructor
  · unfold nativeHoleField
    rw [if_pos hri]
    refine WellDenoted_mkPisAV_of (w := w) (fieldsOkB_liftTele1 h _ as hfit.1) fun bs hsp => ?_
    have hsp' := (spineFit_liftTele1 h _ as bs).mp hsp
    have hlen : bs.length = (tls.getD as.length []).length := by rw [hsp'.length_eq, List.length_map]
    obtain ⟨hEok, hspE⟩ := hfit.2.2 bs hsp'
    rw [← consList_append,
      show as.length + (tls.getD as.length []).length = (as ++ bs).length by simp [hlen]]
    have hargsok : ∀ a ∈ (Eis.getD as.length []).map (·.liftN 1 (as ++ bs).length),
        WellDenoted V (consList (as ++ bs) (cons h ρp)) a := by
      intro a ha
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp ha
      exact (wellDenoted_lift1_hole E (as ++ bs) h).mpr (hEok E hE)
    have hmap : ((Eis.getD as.length []).map (·.liftN 1 (as ++ bs).length)).map
        (interp V (consList (as ++ bs) (cons h ρp))) =
        (Eis.getD as.length []).map (interp V (consList (as ++ bs) ρp)) := by
      rw [List.map_map]
      exact List.map_congr_left fun E _ => interp_lift1_hole E (as ++ bs) h
    have hchain : AppChainOk (interp V (consList (as ++ bs) (cons h ρp)) (.bvar (as ++ bs).length))
        (((Eis.getD as.length []).map (·.liftN 1 (as ++ bs).length)).map
          (interp V (consList (as ++ bs) (cons h ρp)))) := by
      rw [interp_bvar, hole_at_asLen, hmap]
      exact (holeFam_appChainOk_aux (w := w) hspE fun vs hvs =>
        app_mem_piR_pos (Nat.succ_ne_zero w) hX (tupW_mem hvs)).2
    exact (mkAppN_wellDenoted_of_chain (by simp [WellDenoted_bvar]) hargsok hchain).1
  · intro hw
    unfold slotSet
    refine piTele_mem_univ hw _ hfit.1 fun bs hsp => ?_
    simp only [List.nil_append]
    rw [← consList_append]
    exact app_mem_piR_pos (Nat.succ_ne_zero w) hX (tupW_mem (hfit.2.2 bs hsp).2)

private theorem interp_nativeHoleField_ord {ρp : Nat → V}
    {rs : List Bool} {tls : List (List (Nat × Nat × AnnotTerm))} {Eis : List (List AnnotTerm)}
    (F : AnnotTerm) (as : List V) (h : V) (hri : rs.getD as.length false = false) :
    interp V (consList as (cons h ρp)) (nativeHoleField rs tls Eis F as.length) =
      interp V (consList as ρp) F := by
  unfold nativeHoleField
  rw [if_neg (by rw [hri]; exact Bool.false_ne_true)]
  exact interp_lift1_hole F as h

/-- Equivalence of `SpineFit` on `nativeHoleFieldsGo` (at the hole frame) vs `chainXIGo`
(at the X-frame), under `SlotsFitX`. -/
private theorem spineFit_nativeHoleFields_iff_chainXIGo {u w : Nat} {ρp : Nat → V}
    {Ids : List AnnotTerm} {rs : List Bool} {tls : List (List (Nat × Nat × AnnotTerm))}
    {Eis : List (List AnnotTerm)} {X t : V} (hI : IdxOk u ρp Ids) :
    ∀ (Fs : List AnnotTerm) (i : Nat) (as fs : List V), as.length = i →
      SlotsFitX u w ρp Ids rs tls Eis X t i as Fs →
      (SpineFit (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
          (nativeHoleFieldsGo rs tls Eis Fs i) fs ↔
       SpineFit (consList as (cons t (cons X ρp))) (chainXIGo u Ids rs tls Eis Fs i) fs)
  | [], _, _, [], _, _ => Iff.rfl
  | [], _, _, _ :: _, _, _ => Iff.rfl
  | _ :: _, _, _, [], _, _ => by simp [nativeHoleFieldsGo, chainXIGo, SpineFit]
  | F :: Fs, i, as, a :: fs, hi, hfit => by
    subst hi
    let h := holeFam ρp Ids fun vs => app X (tupW u vs)
    simp only [nativeHoleFieldsGo, chainXIGo_cons, SpineFit]
    have hdom : interp V (consList as (cons h ρp)) (nativeHoleField rs tls Eis F as.length) =
        interp V (consList as (cons t (cons X ρp))) (xEntry u Ids rs tls Eis F as.length) := by
      by_cases hri : rs.getD as.length false = true
      · rw [interp_nativeHoleField_rec F as hri (hfit.1 hri),
          xEntry_rec hI F as t hri (hfit.1 hri)]
      · have hri' : rs.getD as.length false = false := by simpa using hri
        rw [interp_nativeHoleField_ord F as h hri', xEntry_ord F as t hri']
    rw [hdom]
    refine and_congr_right fun ha => ?_
    rw [consList_snoc', consList_snoc']
    exact spineFit_nativeHoleFields_iff_chainXIGo hI Fs (as.length + 1) (as ++ [a]) fs
      (length_snoc' a as) (hfit.2 a ha)

/-- `FieldsOkB` of `nativeHoleFieldsGo` at the hole frame for ANY `X ∈ lfpFamSpace`,
derived directly from `ChainFacts` (requires NO `t ∈ˢ idxSet`, so works even on empty index sets!). -/
private theorem fieldsOkB_nativeHoleFields_of_chainFacts {u w nP nF : Nat} {ρp : Nat → V}
    {Ids : List AnnotTerm} {ks : List RecFieldKind} {tls : List (List (Nat × Nat × AnnotTerm))}
    {Fs : List AnnotTerm} {Eis : List (List AnnotTerm)} {Es : List AnnotTerm}
    {X : V} (hX : X ∈ˢ lfpFamSpace V w (idxSet u ρp Ids))
    (hC : ChainFacts u w nP nF ρp Ids ks tls Fs Eis Es) :
    ∀ (m : Nat) (as as' : List V), nF - as.length = m → as.length ≤ nF →
      ShadowRel nP ks as as' → SpineFit ρp ((shadowFs nP ks nF Fs).take as.length) as' →
      FieldsOkB w (consList as (cons (holeFam ρp Ids fun vs => app X (tupW u vs)) ρp))
        (nativeHoleFieldsGo (rsOf ks) tls Eis (Fs.drop as.length) as.length) := by
  let h := holeFam ρp Ids fun vs => app X (tupW u vs)
  intro m
  induction m with
  | zero =>
    intro as _ hm hle _ _
    have hdrop : Fs.drop as.length = [] := by rw [List.drop_eq_nil_iff, hC.hFs]; omega
    rw [hdrop]; trivial
  | succ m ih =>
    intro as as' hm hle hrel hsp
    have hi : as.length < nF := by omega
    have hdrop : Fs.drop as.length = Fs.getD as.length default :: Fs.drop (as.length + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [hC.hFs]; exact hi), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hC.hFs]; exact hi)]; rfl
    rw [hdrop, nativeHoleFieldsGo]
    have hag := agreeOff_shadow hrel ρp
    obtain ⟨hok', hbnd', hrec'⟩ := hC.gr as.length hi as' hsp
    have hFnb := hC.nb as.length hi
    have hokF : WellDenoted V (consList as ρp) (Fs.getD as.length default) :=
      (WellDenoted_congr_noBVar _ hFnb hag).mpr hok'
    have hvF : interp V (consList as ρp) (Fs.getD as.length default) =
        interp V (consList as' ρp) (Fs.getD as.length default) :=
      interp_congr_noBVar _ hFnb hag
    have hnext : ∀ (a a' : V), (¬ recAt nP ks (nP + as.length) → a' = a) →
        a' ∈ˢ interp V (consList as' ρp)
          (if recAt nP ks (nP + as.length) then AnnotTerm.sort 0 else Fs.getD as.length default) →
        FieldsOkB w (consList (as ++ [a]) (cons h ρp))
          (nativeHoleFieldsGo (rsOf ks) tls Eis (Fs.drop (as.length + 1)) (as.length + 1)) := by
      intro a a' ha ha'
      have h1 := ih (as ++ [a]) (as' ++ [a']) (by simp; omega) (by simp; omega)
        (ShadowRel.snoc hrel ha) (by
          rw [List.length_append, List.length_singleton, shadowFs_take_succ hi]
          exact SpineFit.append hsp ⟨ha', trivial⟩)
      simpa only [List.length_append, List.length_singleton] using h1
    by_cases hr : recAt nP ks (nP + as.length)
    · have hrs : (rsOf ks).getD as.length false = true := by
        have h2 := hr.2; rw [Nat.add_sub_cancel_left] at h2
        unfold rsOf
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hC.hks]; exact hi)]
        simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hC.hks]; exact hi)] using h2
      have hslot : SlotFit u w ρp Ids (tls.getD as.length []) (Eis.getD as.length []) as :=
        slotFit_congr_shadow hrel (hC.nbT as.length hi hr) (hC.nbE as.length hi hr) (hrec' hr)
      obtain ⟨hwd, hmem⟩ := wellDenoted_nativeHoleField_rec hX (Fs.getD as.length default) as hrs hslot
      refine ⟨hwd, fun hw => by rw [interp_nativeHoleField_rec _ as hrs hslot]; exact hmem hw,
        fun a _ => ?_⟩
      rw [consList_snoc']
      exact hnext a empty (fun hnr => absurd hr hnr) (by simp [hr, empty_mem_univ])
    · have hrs : (rsOf ks).getD as.length false = false := by
        unfold rsOf
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hC.hks]; exact hi)]
        simp only [Option.map_some, Option.getD_some, decide_eq_false_iff_not, not_or]
        refine ⟨fun h1 => hr ⟨Nat.le_add_right _ _, Or.inl ?_⟩,
          fun h2 => hr ⟨Nat.le_add_right _ _, Or.inr ?_⟩⟩
        · rwa [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hC.hks]; exact hi)]
        · rwa [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hC.hks]; exact hi)]
      refine ⟨by unfold nativeHoleField; rw [if_neg (by rw [hrs]; exact Bool.false_ne_true)]
                 exact (wellDenoted_lift1_hole _ as h).mpr hokF,
        fun hw => by rw [interp_nativeHoleField_ord _ as h hrs, hvF]; exact hbnd' hr hw,
        fun a ha => ?_⟩
      rw [interp_nativeHoleField_ord _ as h hrs, hvF] at ha
      rw [consList_snoc']
      exact hnext a a (fun _ => rfl) (by rw [if_neg hr]; exact ha)

/-- Fixed-point coincidence: the least fixed point over real chains `Fss` equals the
least fixed point over dummy chains `fssZ` whenever `ChainsRealI` relates them at the
dummy fixed point and both satisfy `XChainsOk`. -/
private theorem fixFamI_real_eq_dummy {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {rss : List (List Bool)} {tlss : List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss : List (List (List AnnotTerm))} {Fss₀ Fss Ess : List (List AnnotTerm)}
    (hX₀ : XChainsOk u w ρp Ids rss tlss Eiss Fss₀ Ess)
    (hX : XChainsOk u w ρp Ids rss tlss Eiss Fss Ess)
    (hreal : ChainsRealI (fixFamI u w ρp Ids Ids.length rss tlss Eiss Fss₀ Ess)
      u w ρp Ids rss tlss Eiss Fss₀ Fss Ess) :
    fixFamI u w ρp Ids Ids.length rss tlss Eiss Fss Ess =
      fixFamI u w ρp Ids Ids.length rss tlss Eiss Fss₀ Ess := by
  let μ₀ := fixFamI u w ρp Ids Ids.length rss tlss Eiss Fss₀ Ess
  let μ := fixFamI u w ρp Ids Ids.length rss tlss Eiss Fss Ess
  let I := idxSet u ρp Ids
  have hI : IdxOk u ρp Ids := hX₀.hI
  have hstep_le : ∀ {X : V}, X ∈ˢ lfpFamSpace V w I → FamLe I X μ₀ →
      ∀ t, t ∈ˢ I →
        fixStepI u w ρp Ids Ids.length rss tlss Eiss Fss Ess X t =
        fixStepI u w ρp Ids Ids.length rss tlss Eiss Fss₀ Ess X t := by
    intro X hXm hXμ₀ t ht
    unfold fixStepI
    refine sumSet_congr fun j => ?_
    obtain ⟨hl₀, hlE, hEs, hlen, hc⟩ := hreal
    unfold sumFibre
    by_cases hj : j < Fss.length
    · have hj₀ : j < Fss₀.length := by omega
      rw [chainsXI_getElem?, if_pos hj, chainsXI_getElem?, if_pos hj₀]
      show towerSet w (teleOfFields (cons t (cons X ρp)) (chainXI u Ids Ids.length _ _ _ _ _)) =
        towerSet w (teleOfFields (cons t (cons X ρp)) (chainXI u Ids Ids.length _ _ _ _ _))
      unfold chainXI
      rw [← hlen j hj]
      have hgo : ∀ (Fs₀' Fs' : List AnnotTerm) (i : Nat) (as : List V), as.length = i →
          ChainRealI μ₀ u w ρp Ids (rss.getD j []) (tlss.getD j []) (Eiss.getD j []) i as Fs₀' Fs' →
          SlotsFitX u w ρp Ids (rss.getD j []) (tlss.getD j []) (Eiss.getD j []) X t i as Fs₀' →
          SlotsFitX u w ρp Ids (rss.getD j []) (tlss.getD j []) (Eiss.getD j []) X t i as Fs' →
          towerSet w (teleOfFields (consList as (cons t (cons X ρp)))
            (chainXIGo u Ids (rss.getD j []) (tlss.getD j []) (Eiss.getD j []) Fs' i ++
              [idxEqAV (eqsXI Ids.length (Fss₀.getD j []).length (Ess.getD j []))])) =
          towerSet w (teleOfFields (consList as (cons t (cons X ρp)))
            (chainXIGo u Ids (rss.getD j []) (tlss.getD j []) (Eiss.getD j []) Fs₀' i ++
              [idxEqAV (eqsXI Ids.length (Fss₀.getD j []).length (Ess.getD j []))])) := by
        intro Fs₀' Fs'
        induction Fs₀' generalizing Fs' with
        | nil =>
          intro i as _ hcr _ _
          cases Fs' with
          | nil => rfl
          | cons _ _ => exact hcr.elim
        | cons F₀' Fs₀' ih =>
          intro i as hi hcr hsf₀ hsf
          cases Fs' with
          | nil => exact hcr.elim
          | cons F' Fs' =>
            subst hi
            rw [chainXIGo_cons, chainXIGo_cons, List.cons_append, List.cons_append]
            simp only [teleOfFields, towerSet]
            obtain ⟨hh, htl⟩ := hcr
            have hA : interp V (consList as (cons t (cons X ρp)))
                (xEntry u Ids (rss.getD j []) (tlss.getD j []) (Eiss.getD j []) F' as.length) =
                interp V (consList as (cons t (cons X ρp)))
                (xEntry u Ids (rss.getD j []) (tlss.getD j []) (Eiss.getD j []) F₀' as.length) := by
              by_cases hri : (rss.getD j []).getD as.length false = true
              · rw [xEntry_rec hI F' as t hri (hsf.1 hri), xEntry_rec hI F₀' as t hri (hsf₀.1 hri)]
              · have hri' : (rss.getD j []).getD as.length false = false := by simpa using hri
                rw [if_neg (by rw [hri']; exact Bool.false_ne_true)] at hh
                rw [xEntry_ord F' as t hri', xEntry_ord F₀' as t hri', hh]
            rw [hA]
            refine sigmaSet_congr' fun a ha => ?_
            have haF' : a ∈ˢ interp V (consList as ρp) F' := by
              by_cases hri : (rss.getD j []).getD as.length false = true
              · rw [if_pos hri] at hh
                rw [xEntry_rec hI F₀' as t hri (hsf₀.1 hri)] at ha
                rw [hh.2]; exact slotSet_mono hXμ₀ hh.1 a ha
              · have hri' : (rss.getD j []).getD as.length false = false := by simpa using hri
                rw [if_neg (by rw [hri']; exact Bool.false_ne_true)] at hh
                rw [xEntry_ord F₀' as t hri'] at ha
                rwa [hh]
            rw [consList_snoc']
            exact ih Fs' (as.length + 1) (as ++ [a]) (length_snoc' a as) (htl a haF')
              (hsf₀.2 a ha) (hsf.2 a (hA.symm ▸ ha))
      simpa only [consList_nil] using hgo (Fss₀.getD j []) (Fss.getD j []) 0 [] rfl (hc j hj)
        (hX₀.hfit X hXm t ht j hj₀) (hX.hfit X hXm t ht j hj)
    · have hj₀ : ¬ j < Fss₀.length := by omega
      rw [chainsXI_getElem?, if_neg hj, chainsXI_getElem?, if_neg hj₀]
  have hcl₀ : IsClosedFam w I (fixFunVI u w ρp Ids Ids.length rss tlss Eiss Fss Ess) μ₀ := by
    refine ⟨lfpFamSet_mem w I _, fun t ht x hx => ?_⟩
    have hμ₀sp : μ₀ ∈ˢ lfpFamSpace V w I := lfpFamSet_mem_space V w _ _
    rw [fixFunVI_app hμ₀sp, famFI_app ht, hstep_le hμ₀sp (fun _ _ _ h => h) t ht,
      fixFamI_app_eq hX₀ ht] at hx
    exact hx
  have hμle : FamLe I μ μ₀ := lfpFamSet_le hcl₀
  have hcl : IsClosedFam w I (fixFunVI u w ρp Ids Ids.length rss tlss Eiss Fss₀ Ess) μ := by
    refine ⟨lfpFamSet_mem w I _, fun t ht x hx => ?_⟩
    have hμsp : μ ∈ˢ lfpFamSpace V w I := lfpFamSet_mem_space V w _ _
    rw [fixFunVI_app hμsp, famFI_app ht, ← hstep_le hμsp hμle t ht,
      fixFamI_app_eq hX ht] at hx
    exact hx
  have hμ₀le : FamLe I μ₀ μ := lfpFamSet_le hcl
  have hμm : μ ∈ˢ piSet I fun _ => (univ w : V) := lfpFamSet_mem w I _
  have hμ₀m : μ₀ ∈ˢ piSet I fun _ => (univ w : V) := lfpFamSet_mem w I _
  change μ = μ₀
  rw [← eq_graph_app_of_mem_piSet hμm, ← eq_graph_app_of_mem_piSet hμ₀m]
  exact graph_congr fun t ht => Subset.antisymm (hμle t ht) (hμ₀le t ht)

/-- For a 1-member datum `D` whose `Φ` wraps `famFI`, `D.carrier ψ ρp 0` is `fixFamI`. -/
private theorem lfpTuple_one_eq_fixFamI {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}
    {rss : List (List Bool)} {tlss : List (List (List (Nat × Nat × AnnotTerm)))}
    {Eiss : List (List (List AnnotTerm))} {Fss Ess : List (List AnnotTerm)}
    (hX : XChainsOk u w ρp Ids rss tlss Eiss Fss Ess) :
    lfpTuple w 1 (fun _ => idxSet u ρp Ids)
        (fun X _ => famFI u w ρp Ids Ids.length rss tlss Eiss Fss Ess (X 0)) 0 =
      fixFamI u w ρp Ids Ids.length rss tlss Eiss Fss Ess := by
  let I := idxSet u ρp Ids
  let Φ : (Nat → V) → Nat → V := fun X _ =>
    famFI u w ρp Ids Ids.length rss tlss Eiss Fss Ess (X 0)
  let μ := fixFamI u w ρp Ids Ids.length rss tlss Eiss Fss Ess
  have hclT : IsClosedTuple w 1 (fun _ => I) Φ (fun _ => μ) := by
    refine ⟨fun _ _ => lfpFamSet_mem w I _, fun m hm t ht x hx => ?_⟩
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    change x ∈ˢ app (famFI u w ρp Ids Ids.length rss tlss Eiss Fss Ess μ) t at hx
    rw [famFI_app ht, fixFamI_app_eq hX ht] at hx
    exact hx
  have hmonoT : MonoTuple w 1 (fun _ => I) Φ := by
    intro X Y hXm _ hXY m hm t ht x hx
    obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    have hX0 : X 0 ∈ˢ lfpFamSpace V w I := by rw [lfpFamSpace_eq]; exact hXm 0 Nat.one_pos
    exact famFI_le hX hX0 (hXY 0 Nat.one_pos) t ht x hx
  have hle1 : FamLe I (lfpTuple w 1 (fun _ => I) Φ 0) μ :=
    lfpTuple_le hclT 0 Nat.one_pos
  have hclF : IsClosedFam w I (fixFunVI u w ρp Ids Ids.length rss tlss Eiss Fss Ess)
      (lfpTuple w 1 (fun _ => I) Φ 0) := by
    refine ⟨lfpTuple_mem w 1 (fun _ => I) Φ 0 Nat.one_pos, fun t ht x hx => ?_⟩
    have hL0 : lfpTuple w 1 (fun _ => I) Φ 0 ∈ˢ lfpFamSpace V w I := by
      rw [lfpFamSpace_eq]; exact lfpTuple_mem w 1 (fun _ => I) Φ 0 Nat.one_pos
    rw [fixFunVI_app hL0] at hx
    exact lfpTuple_closed ⟨_, hclT⟩ hmonoT 0 Nat.one_pos t ht x hx
  have hle2 : FamLe I μ (lfpTuple w 1 (fun _ => I) Φ 0) := lfpFamSet_le hclF
  have hm1 : lfpTuple w 1 (fun _ => I) Φ 0 ∈ˢ piSet I fun _ => (univ w : V) :=
    lfpTuple_mem w 1 (fun _ => I) Φ 0 Nat.one_pos
  have hm2 : μ ∈ˢ piSet I fun _ => (univ w : V) := lfpFamSet_mem w I _
  change lfpTuple w 1 (fun _ => I) Φ 0 = μ
  rw [← eq_graph_app_of_mem_piSet hm1, ← eq_graph_app_of_mem_piSet hm2]
  exact graph_congr fun t ht => Subset.antisymm (hle1 t ht) (hle2 t ht)

/-! ### Accessibility (`FitAcc`) for native blocks via `HoleAcc` + `TeleAcc` -/

/-- Recursive accessibility bound for a reflexive field's Π-telescope. -/
private noncomputable def piTeleBound (w : Nat) : List AnnotTerm → (Nat → V) → V
  | [], _ => unitSet
  | D :: Ds, ρ => piBound w D (piTeleBound w Ds) ρ

private theorem piTeleBound_acc_go {w : Nat} :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) {Q : Nat → Nat → Prop} {R : FrameRel V}
      {hIdx : Nat} {Eis : List AnnotTerm},
      (∀ d ∈ tl, d.2.1 = 0 ↔ w = 0) →
      (∀ i, i < tl.length → ∀ d, tl[i]? = some d → NoBVar (fun b => b = hIdx + i) d.2.2) →
      (∀ E ∈ Eis, NoBVar (fun b => b = hIdx + tl.length) E) →
      R.AgreesOff (fun b => b = hIdx) →
      Q hIdx Eis.length →
      AccOn w Q R (piTeleBound w (tl.map (·.2.2)))
        (mkPisAV tl (AnnotTerm.mkAppN (.bvar (hIdx + tl.length)) Eis)) ∧
      SizeOn w R (piTeleBound w (tl.map (·.2.2)))
  | [], Q, R, hIdx, Eis, _, _, hEnb, hAg, hQ => by
    simp only [List.map_nil, piTeleBound, mkPisAV, List.length_nil, Nat.add_zero] at hEnb ⊢
    refine ⟨AccOn.holeApp hQ fun E hE => ConstOn.of_noBVar hAg (hEnb E hE),
      SizeOn.const (unitSet_mem_univ w)⟩
  | d :: tl, Q, R, hIdx, Eis, hbits, hDnb, hEnb, hAg, hQ => by
    simp only [List.map_cons, piTeleBound, mkPisAV, List.length_cons] at hEnb ⊢
    have hD0 : NoBVar (fun b => b = hIdx) d.2.2 := by
      simpa using hDnb 0 (by simp) d rfl
    have hConstD : ConstOn R d.2.2 := ConstOn.of_noBVar hAg hD0
    have hAg' : (R.underBoth d.2.2).AgreesOff (fun b => b = hIdx + 1) := by
      rintro _ _ ⟨x, ρ, ρ', rfl, rfl, hR, _, _⟩ i hi
      cases i with
      | zero => rfl
      | succ i => exact hAg ρ ρ' hR i (fun h => hi (congrArg Nat.succ h))
    have hQ' : shiftQ Q (hIdx + 1) Eis.length := hQ
    have hEnb' : ∀ E ∈ Eis, NoBVar (fun b => b = (hIdx + 1) + tl.length) E := by
      intro E hE
      have := hEnb E hE
      rwa [show hIdx + (tl.length + 1) = (hIdx + 1) + tl.length by omega] at this
    have hDnb' : ∀ i, i < tl.length → ∀ d', tl[i]? = some d' →
        NoBVar (fun b => b = (hIdx + 1) + i) d'.2.2 := by
      intro i hi d' hd'
      have := hDnb (i + 1) (by simpa using hi) d' (by simpa using hd')
      rwa [show hIdx + (i + 1) = (hIdx + 1) + i by omega] at this
    obtain ⟨ihAcc, ihSz⟩ := piTeleBound_acc_go tl
      (fun d' hd' => hbits d' (.tail _ hd')) hDnb' hEnb' hAg' hQ'
    have hrew : hIdx + (tl.length + 1) = (hIdx + 1) + tl.length := by omega
    rw [hrew]
    refine ⟨?_, SizeOn.pi hConstD ihSz⟩
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have hd0 : d.2.1 = 0 := (hbits d (.head _)).mpr rfl
      rw [hd0]
      exact AccOn.pi0 d.1 hConstD ihAcc
    · have hwne : w ≠ 0 := Nat.pos_iff_ne_zero.mp hw
      have hdv : d.2.1 ≠ 0 := fun h0 => hwne ((hbits d (.head _)).mp h0)
      exact AccOn.pi d.1 hdv hConstD ihAcc

private theorem piTeleBound_agr_gen {w : Nat} (ord : Nat → Bool) (l : Nat) :
    ∀ (tl : List (Nat × Nat × AnnotTerm)) (r : Nat) (τ τ' : Nat → V),
      (∀ i d, tl[i]? = some d →
        ∀ σ σ', (∀ b, (b < r + i → σ b = σ' b) ∧
            (r + i ≤ b → b < r + i + l → ord (l - 1 - (b - (r + i))) = true → σ b = σ' b) ∧
            (r + i + l + 1 ≤ b → σ b = σ' b)) →
          interp V σ d.2.2 = interp V σ' d.2.2) →
      (∀ b, (b < r → τ b = τ' b) ∧
        (r ≤ b → b < r + l → ord (l - 1 - (b - r)) = true → τ b = τ' b) ∧
        (r + l + 1 ≤ b → τ b = τ' b)) →
      piTeleBound w (tl.map (·.2.2)) τ = piTeleBound w (tl.map (·.2.2)) τ'
  | [], _, _, _, _, _ => rfl
  | d :: tl, r, τ, τ', hD, hagr => by
    simp only [List.map_cons, piTeleBound]
    have hD0 : interp V τ d.2.2 = interp V τ' d.2.2 :=
      hD 0 d rfl τ τ' (by simpa using hagr)
    unfold piBound
    rw [hD0]
    split
    · refine sigmaPairs_congr fun a _ => ?_
      refine piTeleBound_agr_gen ord l tl (r + 1) (cons a τ) (cons a τ')
        (fun i d' hd' σ σ' hs => hD (i + 1) d' (by simpa using hd') σ σ' (by
          intro b; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs b)) ?_
      intro b
      cases b with
      | zero => exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩
      | succ b =>
        refine ⟨fun hb => (hagr b).1 (by omega),
          fun h1 h2 ho => (hagr b).2.1 (by omega) (by omega) (by
            rwa [show b + 1 - (r + 1) = b - r by omega] at ho),
          fun h1 => (hagr b).2.2 (by omega)⟩
    · rfl

private theorem noBVar_liftN_one_skip {P : Nat → Prop} {k : Nat} {a : AnnotTerm}
    (h : NoBVar P a) :
    NoBVar (fun b => b = k ∨ (b < k ∧ P b) ∨ (k < b ∧ P (b - 1))) (a.liftN 1 k) := by
  induction a generalizing P k with
  | bvar i =>
    simp only [AnnotTerm.liftN]
    split
    · intro hp; exact h (by
        rcases hp with rfl | ⟨_, hP⟩ | ⟨hlt, _⟩
        · omega
        · exact hP
        · omega)
    · intro hp; exact h (by
        rcases hp with heq | ⟨hlt, _⟩ | ⟨_, hP⟩
        · omega
        · omega
        · simpa using hP)
  | sort _ | const _ _ | prf => trivial
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ t b iht ihb =>
    refine ⟨iht h.1, NoBVar.mono (fun j hj => ?_) (ihb (P := shiftP P) (k := k + 1) h.2)⟩
    cases j with
    | zero => exact False.elim hj
    | succ j =>
      rcases hj with rfl | ⟨hlt, hP⟩ | ⟨hlt, hP⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨by omega, hP⟩)
      · cases j with
        | zero => omega
        | succ j' => exact Or.inr (Or.inr ⟨by omega, hP⟩)
  | pi _ _ t b iht ihb =>
    refine ⟨iht h.1, NoBVar.mono (fun j hj => ?_) (ihb (P := shiftP P) (k := k + 1) h.2)⟩
    cases j with
    | zero => exact False.elim hj
    | succ j =>
      rcases hj with rfl | ⟨hlt, hP⟩ | ⟨hlt, hP⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨by omega, hP⟩)
      · cases j with
        | zero => omega
        | succ j' => exact Or.inr (Or.inr ⟨by omega, hP⟩)
  | eqE a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | fst e ihe => exact ihe h
  | snd e ihe => exact ihe h
  | bgraph _ e ihe => exact ihe h
  | chain g e ihg ihe => exact ⟨fun m => ihg m (h.1 m), ihe h.2⟩

private theorem noBVar_false (a : AnnotTerm) : NoBVar (fun _ => False) a := by
  induction a with
  | bvar _ => exact id
  | sort _ | const _ _ | prf => trivial
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ _ iht ihb => exact ⟨iht, NoBVar.mono (fun j hj => by cases j <;> exact hj) ihb⟩
  | pi _ _ _ _ iht ihb => exact ⟨iht, NoBVar.mono (fun j hj => by cases j <;> exact hj) ihb⟩
  | eqE _ _ iha ihb => exact ⟨iha, ihb⟩
  | fst _ ihe | snd _ ihe | bgraph _ _ ihe => exact ihe
  | chain _ _ ihg ihe => exact ⟨ihg, ihe⟩

private theorem noBVar_liftN_self (k : Nat) (a : AnnotTerm) :
    NoBVar (fun b => b = k) (a.liftN 1 k) :=
  NoBVar.mono (fun _ hb => Or.inl hb) (noBVar_liftN_one_skip (P := fun _ => False) (noBVar_false a))

/-- `FitAcc` for a 1-member native block datum `D`, directly from `ChainFacts` (using
`HoleAcc` + `TeleAcc` + `fitAcc_of_per_ctor`). -/
private theorem nativeLfpDatum_fitAcc
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat}
    {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {ksF : Nat → List RecFieldKind}
    {eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    {ψ : LevelParam → Nat} {ρp : Nat → V}
    (hLenIds : ((ppsAll ψ).drop p.nP).length = p.nIdx)
    (hCtorMeta : ∀ j cA, ctorsA[j]? = some cA →
      (dsF j ψ).length = p.nP + cA.2 ∧
      (ksF j).length = cA.2 ∧
      (∀ i, i < cA.2 → (ksF j).getD i .ordinary = .recursive → ((eissF j ψ).getD i []).length = p.nIdx) ∧
      (∀ i, i < cA.2 → (ksF j).getD i .ordinary = .reflexive → ((eissF j ψ).getD i []).length = p.nIdx) ∧
      (∀ i, ∀ d ∈ (tssF j ψ).getD i [], d.2.1 = 0 ↔ p.resSort.eval ψ = 0) ∧
      (∀ i, (ksF j).getD i .ordinary ≠ .reflexive → (tssF j ψ).getD i [] = []))
    (hChain : ∀ j cA, ctorsA[j]? = some cA →
      ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp
        (((ppsAll ψ).drop p.nP).map (·.2.2)) (ksF j) (tssF j ψ)
        (((dsF j ψ).drop p.nP).map (·.2.2)) (eissF j ψ) (esF j ψ)) :
    let D := nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF
    ∃ A : V, SmallAt (D.w ψ) A ∧ D.FitAcc ψ ρp A := by
  intro D
  refine fitAcc_of_per_ctor fun c hc j hj => ?_
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  have hjA : j < ctorsA.length := hj
  let cA := ctorsA[j]
  have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hjA
  obtain ⟨hlenD, hlenK, heisRec, heisRefl, htssBits, htssNone⟩ := hCtorMeta j cA hget
  have hCj := hChain j cA hget
  let nF := cA.2
  let ks := ksF j
  let rs := rsOf ks
  let tls := tssF j ψ
  let Eis := eissF j ψ
  let Fs := ((dsF j ψ).drop p.nP).map (·.2.2)
  have hFsLen : Fs.length = nF := by simp [Fs, hlenD, nF]
  let ord : Nat → Bool := fun i => !rs.getD i false
  let Af : Nat → (Nat → V) → V := fun i τ =>
    if rs.getD i false then piTeleBound (D.w ψ) ((liftTele1 i (tls.getD i [])).map (·.2.2)) τ
    else empty
  let R : FrameRel V := holeRel D ψ ρp
  let Q0 : Nat → Nat → Prop := fun pos ar => pos = 0 ∧ ar = (D.ids 0 ψ).length
  have hIdsLen : (D.ids 0 ψ).length = p.nIdx := by simpa [D, nativeLfpDatum] using hLenIds
  have hRsTrue : ∀ i, i < nF → (rs.getD i false = true ↔ recAt p.nP ks (p.nP + i)) := fun i hi => by
    have hki : i < ks.length := by simp [ks, hlenK]; exact hi
    simp only [rs, rsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hki, Option.map_some, Option.getD_some,
      decide_eq_true_eq, recAt, Nat.add_sub_cancel_left]
    exact ⟨fun h => ⟨Nat.le_add_right _ _, h⟩, fun h => h.2⟩
  -- `TAgr` invariance for `Af` and ordinary fields
  have hNoBVar_to_agr : ∀ {l r : Nat} {a : AnnotTerm}, l ≤ nF →
      NoBVar (exclP (fun q => recAt p.nP ks q ∧ q < p.nP + l) (p.nP + l + r)) a →
      ∀ σ σ' : Nat → V,
        (∀ b, (b < r → σ b = σ' b) ∧
          (r ≤ b → b < r + l → ord (l - 1 - (b - r)) = true → σ b = σ' b) ∧
          (r + l + 1 ≤ b → σ b = σ' b)) →
        interp V σ (a.liftN 1 (l + r)) = interp V σ' (a.liftN 1 (l + r)) := by
    intro l r a hlnF hnb σ σ' hagr
    refine interp_congr_noBVar _ (noBVar_liftN_one_skip (k := l + r) hnb) fun b hb => ?_
    by_cases hbr : b < r
    · exact (hagr b).1 hbr
    · by_cases hbrl : b < r + l
      · refine (hagr b).2.1 (by omega) hbrl ?_
        cases hord : ord (l - 1 - (b - r)) with
        | true => rfl
        | false =>
          exfalso
          have hrsT : rs.getD (l - 1 - (b - r)) false = true := by
            simp only [ord, Bool.not_eq_false'] at hord; exact hord
          have hrec := (hRsTrue (l - 1 - (b - r)) (by omega)).mp hrsT
          apply hb
          refine Or.inr (Or.inl ⟨by omega, ?_⟩)
          exact ⟨p.nP + (l - 1 - (b - r)), ⟨hrec, by omega⟩, by omega, by omega⟩
      · by_cases hbeq : b = r + l
        · exact absurd (Or.inl (by omega)) hb
        · exact (hagr b).2.2 (by omega)
  have hAfAgr : ∀ l τ τ', TAgr 1 ord l τ τ' → Af l τ = Af l τ' := by
    intro l τ τ' hTA
    dsimp only [Af]
    split
    · rename_i hrsT
      by_cases hl : l < nF
      · have hrec := (hRsTrue l hl).mp hrsT
        refine piTeleBound_agr_gen ord l (liftTele1 l (tls.getD l [])) 0 τ τ' ?_ ?_
        · intro k d hd σ σ' hσ
          unfold liftTele1 at hd
          rw [List.getElem?_map] at hd
          cases hkr : (List.range (tls.getD l []).length)[k]? with
          | none => rw [hkr] at hd; exact nomatch hd
          | some k' =>
            rw [hkr] at hd
            have hklt : k < (tls.getD l []).length := by
              have := (List.getElem?_eq_some_iff.mp hkr).1; simpa using this
            have hk' : k' = k := by
              rw [List.getElem?_range hklt] at hkr; exact (Option.some.inj hkr).symm
            subst k'
            obtain rfl := Option.some.inj hd
            have hgetT : (tls.getD l [])[k]? = some ((tls.getD l []).getD k default) := by
              let tl := tls.getD l []
              change tl[k]? = some (tl.getD k default)
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
            have hnb := hCj.nbT l hl hrec k _ hgetT
            exact hNoBVar_to_agr (l := l) (r := k) (by omega) hnb σ σ' (by simpa using hσ)
        · intro b
          exact ⟨fun hb => absurd hb (Nat.not_lt_zero _),
            fun _ hb ho => (hTA b).1 (by simpa using hb) (by simpa using ho),
            fun hb => (hTA b).2 (by simpa using hb)⟩
      · have hnil : rs.getD l false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rs, rsOf, ks, hlenK]; omega)]; rfl
        rw [hnil] at hrsT; exact nomatch hrsT
    · rfl
  have hFagr : ∀ (i : Nat) (F : AnnotTerm), (D.fields ψ 0 j)[i]? = some F → ord (0 + i) = true →
      ∀ τ τ', TAgr 1 ord (0 + i) τ τ' → interp V τ F = interp V τ' F := by
    intro i F hi ho τ τ' hTA
    simp only [Nat.zero_add] at ho hTA
    have hiLt : i < nF := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simpa [D, nativeLfpDatum, nativeHoleFieldsGo_length, hlenD, nF] using this
    have hrsF : rs.getD i false = false := by
      simpa [ord] using ho
    have hgetF : Fs[i]? = some (Fs.getD i default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    simp only [D, nativeLfpDatum, nativeHoleFieldsGo_getElem?, Nat.zero_add] at hi
    rw [hgetF, Option.map_some] at hi
    obtain rfl := Option.some.inj hi
    unfold nativeHoleField
    have hrsF' : (rsOf (ksF j)).getD i false = false := hrsF
    rw [if_neg (by rw [hrsF']; exact Bool.false_ne_true)]
    have hnb := hCj.nb i hiLt
    exact hNoBVar_to_agr (l := i) (r := 0) (by omega) hnb τ τ' fun b =>
      ⟨fun hb => absurd hb (Nat.not_lt_zero _),
       fun _ hb ho' => (hTA b).1 (by simpa using hb) (by simpa using ho'),
       fun hb => (hTA b).2 (by simpa using hb)⟩
  -- Build `TeleAccP` along `nativeHoleFieldsGo`
  let shiftQN : Nat → (Nat → Nat → Prop) → Nat → Nat → Prop :=
    Nat.rec (fun Q => Q) (fun _ ih Q => shiftQ (ih Q))
  have hframe_eq : ∀ X : Nat → V, D.frame ψ ρp X = cons (D.holeVal ψ ρp X 0) ρp := by
    intro X
    simp [LfpDatum.frame, D, nativeLfpDatum]
  have hTA : TeleAccP (D.w ψ) Af 0 Q0 R (D.fields ψ 0 j) := by
    have hgo : ∀ (m : Nat) (l : Nat) (R' : FrameRel V), nF - l = m → l ≤ nF →
        (∀ σ σ', R' σ σ' → ∃ (X X' : Nat → V) (as : List V),
          as.length = l ∧
          InTupleSpace (D.w ψ) 1 (D.idx ψ ρp) X ∧
          InTupleSpace (D.w ψ) 1 (D.idx ψ ρp) X' ∧
          σ = consList as (D.frame ψ ρp X) ∧
          σ' = consList as (D.frame ψ ρp X') ∧
          SpineFit (D.frame ψ ρp X) ((D.fields ψ 0 j).take l) as) →
        TeleAccP (D.w ψ) Af l (shiftQN l Q0) R'
          (nativeHoleFieldsGo rs tls Eis (Fs.drop l) l) := by
      intro m
      induction m with
      | zero =>
        intro l R' hm hle _
        have hdrop : Fs.drop l = [] := by rw [List.drop_eq_nil_iff, hFsLen]; omega
        rw [hdrop]; trivial
      | succ m ih =>
        intro l R' hm hle hR'
        have hl : l < nF := by omega
        have hdrop : Fs.drop l = Fs.getD l default :: Fs.drop (l + 1) := by
          rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega)]; rfl
        rw [hdrop, nativeHoleFieldsGo]
        have hAgR' : R'.AgreesOff (fun b => b = l) := by
          intro σ σ' hrel b hb
          obtain ⟨X, X', as, hlenA, _, _, rfl, rfl, _⟩ := hR' σ σ' hrel
          by_cases hbl : b < l
          · exact consList_get_lt as _ _ b (by omega)
          · have hgt : l < b := by omega
            rw [consList_get_ge as _ b (by omega), consList_get_ge as _ b (by omega), hlenA,
              hframe_eq X, hframe_eq X']
            cases hbl' : b - l with
            | zero => omega
            | succ k => rfl
        have hSmallF : ∀ σ σ', R' σ σ' → SmallAt (D.w ψ)
            (interp V σ (nativeHoleField rs tls Eis (Fs.getD l default) l)) := by
          intro σ σ' hrel hw
          obtain ⟨X, _, as, hlenA, hX, _, rfl, _, hspTake⟩ := hR' σ σ' hrel
          have hX0 : X 0 ∈ˢ lfpFamSpace V (D.w ψ) (idxSet (uAV ψ) ρp (D.ids 0 ψ)) := by
            rw [lfpFamSpace_eq]; exact hX 0 Nat.one_pos
          have hokAll : FieldsOkB (D.w ψ) (D.frame ψ ρp X) (D.fields ψ 0 j) := by
            have := fieldsOkB_nativeHoleFields_of_chainFacts hX0 hCj nF [] [] (by simp [nF])
              (Nat.zero_le _) (ShadowRel.nil _ _) trivial
            simpa [D, nativeLfpDatum, LfpDatum.frame, LfpDatum.holeVal] using this
          have hokDrop := FieldsOkB.drop (Fs₁ := (D.fields ψ 0 j).take l)
            (Fs₂ := (D.fields ψ 0 j).drop l) (by rw [List.take_append_drop]; exact hokAll) hspTake
          have hdropFields : (D.fields ψ 0 j).drop l =
              nativeHoleField rs tls Eis (Fs.getD l default) l ::
                (D.fields ψ 0 j).drop (l + 1) := by
            have hltD : l < (D.fields ψ 0 j).length := by
              simp [D, nativeLfpDatum, nativeHoleFieldsGo_length, hlenD]; exact hl
            rw [List.drop_eq_getElem_cons hltD]
            congr 1
            have hget0 : (D.fields ψ 0 j)[l]? =
                some (nativeHoleField rs tls Eis (Fs.getD l default) l) := by
              simp only [D, nativeLfpDatum, nativeHoleFieldsGo_getElem?, Nat.zero_add]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simpa [Fs] using (hFsLen ▸ hl : l < Fs.length))]; rfl
            rw [List.getElem?_eq_getElem hltD] at hget0
            exact Option.some.inj hget0
          rw [hdropFields] at hokDrop
          exact hokDrop.2.1 hw
        have hAccSz : AccOn (D.w ψ) (shiftQN l Q0) R' (Af l)
            (nativeHoleField rs tls Eis (Fs.getD l default) l) ∧
            SizeOn (D.w ψ) R' (Af l) := by
          dsimp only [Af, nativeHoleField]
          by_cases hrsT : rs.getD l false = true
          · simp only [hrsT, ↓reduceIte]
            have hrec := (hRsTrue l hl).mp hrsT
            have hEisLen : ((Eis.getD l []).map (·.liftN 1 (l + (tls.getD l []).length))).length =
                (D.ids 0 ψ).length := by
              rw [List.length_map, hIdsLen]
              rcases hrec.2 with hk | hk
              · rw [Nat.add_sub_cancel_left] at hk; exact heisRec l hl hk
              · rw [Nat.add_sub_cancel_left] at hk; exact heisRefl l hl hk
            have hQiter : ∀ (r : Nat) (Q : Nat → Nat → Prop) (pos ar : Nat),
                shiftQN r Q (pos + r) ar ↔ Q pos ar := by
              intro r
              induction r with
              | zero => intro _ _ _; rfl
              | succ r ihr =>
                intro Q pos ar
                show shiftQ (shiftQN r Q) (pos + (r + 1)) ar ↔ Q pos ar
                rw [show pos + (r + 1) = (pos + r) + 1 by omega]
                exact ihr Q pos ar
            have hQl : shiftQN l Q0 l
                ((Eis.getD l []).map (·.liftN 1 (l + (tls.getD l []).length))).length := by
              have h1 := (hQiter l Q0 0
                ((Eis.getD l []).map (·.liftN 1 (l + (tls.getD l []).length))).length).mpr
                ⟨rfl, hEisLen⟩
              simpa only [Nat.zero_add] using h1
            have hbits : ∀ d ∈ liftTele1 l (tls.getD l []), d.2.1 = 0 ↔ D.w ψ = 0 := by
              intro d hd
              unfold liftTele1 at hd
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
              let tl := tls.getD l []
              have hklt : k < tl.length := List.mem_range.mp hk
              exact htssBits l (tl.getD k default) (by
                change tl.getD k default ∈ tl
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
                exact List.getElem_mem hklt)
            have hDnb : ∀ i, i < (liftTele1 l (tls.getD l [])).length →
                ∀ d, (liftTele1 l (tls.getD l []))[i]? = some d →
                  NoBVar (fun b => b = l + i) d.2.2 := by
              intro i hi d hd
              unfold liftTele1 at hd
              rw [List.getElem?_map] at hd
              have hilt : i < (tls.getD l []).length := by simpa [liftTele1_length] using hi
              rw [List.getElem?_range hilt] at hd
              obtain rfl := Option.some.inj hd
              exact noBVar_liftN_self (l + i) _
            have hEnb : ∀ E ∈ (Eis.getD l []).map (·.liftN 1 (l + (tls.getD l []).length)),
                NoBVar (fun b => b = l + (liftTele1 l (tls.getD l [])).length) E := by
              intro E hE
              obtain ⟨E₀, _, rfl⟩ := List.mem_map.mp hE
              rw [liftTele1_length]
              exact noBVar_liftN_self (l + (tls.getD l []).length) E₀
            have hres := piTeleBound_acc_go (w := D.w ψ) (liftTele1 l (tls.getD l []))
              (Q := shiftQN l Q0) (R := R') (hIdx := l) hbits hDnb hEnb hAgR' hQl
            rwa [liftTele1_length] at hres
          · simp only [hrsT]
            exact ⟨ConstOn.accOn (ConstOn.of_noBVar hAgR' (noBVar_liftN_self l _)),
              SizeOn.const (empty_mem_univ _)⟩
        refine ⟨hAccSz.1, hAccSz.2, hSmallF, ?_⟩
        refine ih (l + 1) (R'.underBoth (nativeHoleField rs tls Eis (Fs.getD l default) l))
          (by omega) (by omega) ?_
        rintro _ _ ⟨a, σ, σ', rfl, rfl, hrel, ha, _⟩
        obtain ⟨X, X', as, hlenA, hX, hX', rfl, rfl, hspTake⟩ := hR' σ σ' hrel
        refine ⟨X, X', as ++ [a], by simp [hlenA], hX, hX',
          consList_snoc' a as _, consList_snoc' a as _, ?_⟩
        have hltD : l < (D.fields ψ 0 j).length := by
          simp [D, nativeLfpDatum, nativeHoleFieldsGo_length, hlenD]; exact hl
        have hget0 : (D.fields ψ 0 j)[l]? =
            some (nativeHoleField rs tls Eis (Fs.getD l default) l) := by
          simp only [D, nativeLfpDatum, nativeHoleFieldsGo_getElem?, Nat.zero_add]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa [Fs] using (hFsLen ▸ hl : l < Fs.length))]; rfl
        rw [List.take_succ, hget0, Option.toList_some]
        exact hspTake.append ⟨ha, trivial⟩
    have h0 := hgo nF 0 R (by omega) (Nat.zero_le _)
      (fun σ σ' ⟨X, X', hX, hX', h1, h2⟩ => ⟨X, X', [], rfl, hX, hX', h1, h2, trivial⟩)
    exact h0
  -- Assemble the per-constructor uniform bound `A` via `teleBound`
  let A : V := teleBound (D.w ψ) ord Af 0 (D.fields ψ 0 j) (D.frame ψ ρp (fun _ => empty))
  refine ⟨A, fun hw => teleBound_mem hw ord Af (D.fields ψ 0 j) 0 _, fun X hX t fs hfit => ?_⟩
  have hRX : R (D.frame ψ ρp X) (D.frame ψ ρp X) := ⟨X, X, hX, hX, rfl, rfl⟩
  obtain ⟨B, gOcc, hB, hgOcc, hsOcc⟩ :=
    teleBound_support (k := 1) hAfAgr (D.fields ψ 0 j) 0 Q0 R hFagr hTA
      (D.frame ψ ρp X) hRX fs hfit.2.1
  have hAeq : teleBound (D.w ψ) ord Af 0 (D.fields ψ 0 j) (D.frame ψ ρp X) = A := by
    refine teleBound_agr (k := 1) hAfAgr (D.fields ψ 0 j) 0 hFagr _ _ fun i =>
      ⟨fun hi => absurd hi (Nat.not_lt_zero _), fun hi => ?_⟩
    rw [hframe_eq X, hframe_eq (fun _ => empty)]
    cases i with
    | zero => omega
    | succ i => rfl
  rw [hAeq] at hB
  let g : V → Nat × V × V := fun b =>
    let o := gOcc b
    (0, tupW (D.u 0 ψ) o.2.1, o.2.2)
  have hInTup : ∀ b, b ∈ˢ B → InTup 1 (D.idx ψ ρp) X (g b) := by
    intro b hb
    obtain ⟨⟨hpos, hlenVs⟩, hHold⟩ := hgOcc b hb
    unfold Holds at hHold
    rw [hpos, hframe_eq X] at hHold
    change (gOcc b).2.2 ∈ˢ (gOcc b).2.1.foldl app (D.holeVal ψ ρp X 0) at hHold
    unfold LfpDatum.holeVal at hHold
    obtain ⟨hfitVs, hmemX⟩ := (mem_foldl_app_holeFam_iff hlenVs).mp hHold
    exact ⟨Nat.one_pos, tupW_mem hfitVs, hmemX⟩
  refine ⟨B, g, hB, hInTup, fun X' hX' hIn' => ?_⟩
  have hHold' : ∀ b, b ∈ˢ B → Holds (D.frame ψ ρp X') (gOcc b) := by
    intro b hb
    obtain ⟨⟨hpos, hlenVs⟩, hHold⟩ := hgOcc b hb
    have hmemX' := (hIn' b hb).2.2
    unfold Holds at hHold ⊢
    rw [hpos, hframe_eq X] at hHold
    rw [hpos, hframe_eq X']
    change (gOcc b).2.2 ∈ˢ (gOcc b).2.1.foldl app (D.holeVal ψ ρp X 0) at hHold
    change (gOcc b).2.2 ∈ˢ (gOcc b).2.1.foldl app (D.holeVal ψ ρp X' 0)
    unfold LfpDatum.holeVal at hHold ⊢
    obtain ⟨hfitVs, _⟩ := (mem_foldl_app_holeFam_iff hlenVs).mp hHold
    exact (mem_foldl_app_holeFam_iff hlenVs).mpr ⟨hfitVs, hmemX'⟩
  have hfit' := hsOcc (D.frame ψ ρp X') ⟨X, X', hX, hX', rfl, rfl⟩ hHold'
  have hfsLen : fs.length = nF := by
    have := hfit'.length_eq
    simpa [D, nativeLfpDatum, nativeHoleFieldsGo_length, hlenD] using this
  refine ⟨hfit.1, hfit', fun l hl => ?_⟩
  obtain ⟨e, heGet, heEq⟩ := hfit.2.2 l hl
  refine ⟨e, heGet, ?_⟩
  have heMem : e ∈ D.resIdx ψ 0 j := List.mem_of_getElem? heGet
  simp only [D, nativeLfpDatum, List.mem_map] at heMem
  obtain ⟨e₀, _, rfl⟩ := heMem
  have hresEq : interp V (consList fs (D.frame ψ ρp X')) (e₀.liftN 1 (ctorsA.getD j default).2) =
      interp V (consList fs (D.frame ψ ρp X)) (e₀.liftN 1 (ctorsA.getD j default).2) := by
    have hnFget : (ctorsA.getD j default).2 = fs.length := by
      rw [List.getD_eq_getElem?_getD, hget]; exact hfsLen.symm
    rw [hnFget, hframe_eq X', hframe_eq X, interp_lift1_hole, interp_lift1_hole]
  rw [hresEq, heEq]

end HoleFrameFacts

end NativeLfpConstruction

/-! ## Part 5: 1-cons former model `mp₁`, native `LfpDatum` registration, and `EnvModelNU.{nativeCore,nativeAt}` -/

section NativeRegistration

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- Helper: every `.indInfo` stored in `env₂` after `declNativeCoreJ` is either the newly
installed family `p.cvT.name` or was already stored in `env`. -/
private theorem nativeCore_indInfo_back {env env₂ : Env md}
    {cvS : ConstantVal md} {caps : IndCaps md}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (hSn : cvS.name = p.cvT.name)
    (htail :
      (∃ (cvRa : ConstantVal md) (rhss : List (Expr md)),
        Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
          ⟨.recInfo cvRa p.majorIdx p.rulePrefix
            (Ix.Kernel.sumRules
              (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).find?
              cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss)
            :: (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).consts⟩
          = .ok env₂) ∨
      Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
        (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) = .ok env₂)
    {n : Key md} {cv : ConstantVal md} {caps' : IndCaps md}
    (hf : env₂.find? n = some (.indInfo cv caps')) (hne : n ≠ p.cvT.name) :
    env.find? n = some (.indInfo cv caps') := by
  have htblBack : ∀ {X : Env md},
      Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss X = .ok env₂ →
      X.find? n = some (.indInfo cv caps') := by
    intro X hTbl
    unfold Ix.Kernel.checkNativeTable at hTbl
    split at hTbl
    · split at hTbl
      · obtain ⟨_, _, _, _, _, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
        rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · exact nomatch hf
        · exact hf
      · obtain rfl := Except.ok.inj hTbl; exact hf
    · obtain rfl := Except.ok.inj hTbl; exact hf
  have hconsCtorsBack : ∀ (cs : List (ConstantVal md × Nat)) (X : Env md),
      (Ix.Kernel.consSumCtors p.nP cs X).find? n = some (.indInfo cv caps') →
      X.find? n = some (.indInfo cv caps') := by
    intro cs
    induction cs with
    | nil => intro X h; exact h
    | cons c cs ih =>
      intro X h
      have h' := ih ⟨.ctorInfo c.1 p.nP c.2 :: X.consts⟩ h
      rw [Ix.Kernel.Env.find?_cons] at h'
      split at h'
      · exact nomatch h'
      · exact h'
  have h1 : (⟨.indInfo cvS caps :: env.consts⟩ : Env md).find? n = some (.indInfo cv caps') := by
    rcases htail with ⟨cvRa, rhss, hTbl⟩ | hTbl
    · have hrec := htblBack hTbl
      rw [Ix.Kernel.Env.find?_cons] at hrec
      split at hrec
      · exact nomatch hrec
      · exact hconsCtorsBack ctorsA _ hrec
    · exact hconsCtorsBack ctorsA _ (htblBack hTbl)
  rw [Ix.Kernel.Env.find?_cons,
    if_neg (by simp only [ConstantInfo.name, ConstantInfo.toConstantVal, hSn]; exact hne.symm)] at h1
  exact h1

/-- Construct the 1-cons former model `mp₁ : EnvModelM V μ ⟨.indInfo cvS caps :: env.consts⟩`
by installing the real leaf `mp₂.base2.acval cvS.name` onto `u.mp`, using `mp₂`'s
already-established typing, membership, and `UnitLaw` facts. -/
private theorem formerModel_of_nativeCore' {env env₂ : Env md}
    (u : EnvModelU V μ env) (hE : EtaFamiliesClosed env)
    (mp₂ : EnvModelM V μ env₂) (hext : EnvExt env env₂) (hmext : ModelExt u.mp mp₂)
    {cvS : ConstantVal md} {caps : IndCaps md}
    (hTfresh : env.find? cvS.name = none)
    (hnres : Ix.Kernel.reservedBasisNames.contains cvS.name = false)
    (hpshape : cvS.name.isProjFnShape = false)
    (hresS : cvS.type.constsResolve env = true)
    (htyEnv : ∀ ψ : LevelParam → Nat, ∃ ta, denoteMeta u.mp.base2.acval env ψ 0 cvS.type = some ta)
    (hfS₂ : env₂.find? cvS.name = some (.indInfo cvS caps))
    (hfrC₁ : ∀ c, caps.etaCtor = some c →
      (⟨.indInfo cvS caps :: env.consts⟩ : Env md).find? c = none) :
    ∃ mp₁ : EnvModelM V μ ⟨.indInfo cvS caps :: env.consts⟩,
      mp₁.base2.acval = acvalWith u.mp.base2.acval cvS.name (mp₂.base2.acval cvS.name) := by
  let c₀ : ConstantInfo md := .indInfo cvS caps
  let A : (LevelParam → Nat) → AnnotTerm := mp₂.base2.acval cvS.name
  have hmem₂ : c₀ ∈ env₂.consts := Ix.Kernel.Semantics.Env.find?_mem hfS₂
  have hwfC₀ := mp₂.base2.wf c₀ hmem₂
  have hwf₁ : Ix.Kernel.EnvWF ⟨c₀ :: env.consts⟩ :=
    u.mp.base2.wf.cons
      ⟨hwfC₀.1, hwfC₀.2.1, Ix.Kernel.Expr.constsResolve_mono hresS,
       hwfC₀.2.2.2.1,
       (fun _ _ _ h => by dsimp only [c₀] at h; cases h),
       (fun _ _ _ _ h => by dsimp only [c₀] at h; cases h),
       (fun _ h => by dsimp only [c₀] at h; cases h),
       hwfC₀.2.2.2.2.2.2.2⟩
  have hcbS : ConstsBound env cvS.type := constsBound_of_constsResolve _ hresS
  have hcbSP : ConstsBoundP env cvS.type := constsBoundP_of_constsResolve _ hresS
  have htyTransfer : ∀ ψ : LevelParam → Nat,
      ∃ ta : AnnotTerm,
        denoteMeta (acvalWith u.mp.base2.acval cvS.name A)
          ⟨c₀ :: env.consts⟩ ψ 0 cvS.type = some ta ∧
        denoteMeta mp₂.base2.acval env₂ ψ 0 cvS.type = some ta := by
    intro ψ
    obtain ⟨ta, hta⟩ := htyEnv ψ
    exact ⟨ta,
      denoteMeta_cons_mono (c₀ := c₀) hTfresh (ConsCrossAt.ofNtc fun _ h => nomatch h) ψ 0 hcbS hta,
      denoteMeta_of_modelExt_envExt hext hmext ψ 0 cvS.type hcbSP hta⟩
  refine declStep_preserves_of_ind_member_cons u.mp (c₀ := c₀) (A := A)
    hTfresh hnres (Or.inl ⟨cvS, caps, rfl⟩)
    (ConsHead.ofFresh hwf₁ (fun ψ => mp₂.base2.cval_closedL cvS.name ψ) hnres
      (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h))
    (mp₂.base2.acval_closed cvS.name)
    (mp₂.base2.acval_params cvS.name c₀ hfS₂)
    (mp₂.base2.acval_wellDenoted cvS.name)
    (mp₂.acval_validV cvS.name)
    (fun ψ => let ⟨ta, h1, _⟩ := htyTransfer ψ; ⟨ta, h1⟩)
    (fun ψ ta hta ρ => by
      obtain ⟨ta', h1, h2⟩ := htyTransfer ψ
      obtain rfl := Option.some.inj (h1.symm.trans hta)
      exact mp₂.type_wellDenotedV c₀ hmem₂ ψ ta' h2 ρ)
    (fun ψ ta hta ρ => by
      obtain ⟨ta', h1, h2⟩ := htyTransfer ψ
      obtain rfl := Option.some.inj (h1.symm.trans hta)
      exact mp₂.mem_type c₀ hmem₂ ψ ta' h2 ρ)
    (fun m₂ hac => by
      refine capsOk_cons_native u.mp (c₀ := c₀) (A := A) (T := cvS.name) hTfresh
        (ConsCrossEnv.ofNtc fun _ h => nomatch h) hpshape
        (Or.inl ⟨cvS, caps, rfl, rfl⟩)
        (fun T' cvT' caps' hf _ hres hcape => hE T' cvT' caps' hf hcape hres)
        m₂ hac ?_
      intro cvT caps' hf _
      have hself := Ix.Kernel.Env.find?_cons_self c₀ env
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (hself.symm.trans hf))
      refine ⟨fun he hfam φ' => ?_, fun hu φ' => ?_⟩
      · exfalso
        obtain ⟨C, hCe, -, ⟨cvC, cnP, cnF, hfC⟩, -⟩ := hfam
        rw [hfrC₁ C hCe] at hfC
        exact nomatch hfC
      · -- `UnitLaw` reads only `m₂.acval cvS.name` and `denoteMeta m₂.acval env₁ ... cvS.type`,
        -- both identical to `mp₂.base2` where `mp₂.caps_ok` already holds!
        intro us hus
        obtain ⟨TVa, hTVa₂, hwd₂, huniq₂⟩ := mp₂.caps_ok.2 cvS.name cvS caps hfS₂ hu hnres φ' us hus
        obtain ⟨ta', h1, h2⟩ := htyTransfer (Level.substFn φ' cvS.levelParams us)
        rw [denotePInstLevels mp₂.base2] at hTVa₂
        obtain rfl := Option.some.inj (h2.symm.trans hTVa₂)
        have hTVa₁ : denoteMeta m₂.acval ⟨c₀ :: env.consts⟩ φ' 0
            (cvS.type.instantiateLevelParams cvS.levelParams us) = some ta' := by
          rw [denotePInstLevels m₂, hac]; exact h1
        have hleaf : m₂.acval cvS.name (Level.substFn φ' cvS.levelParams us) =
            mp₂.base2.acval cvS.name (Level.substFn φ' cvS.levelParams us) := by
          rw [hac]
          change acvalWith u.mp.base2.acval cvS.name A cvS.name _ = _
          rw [acvalWith_self]
        refine ⟨ta', hTVa₁, hwd₂, fun ρ ts rest x y hlen hfit hx hy => ?_⟩
        rw [hleaf] at hx hy
        exact huniq₂ ρ ts rest x y hlen hfit hx hy)

private theorem denoteMeta_of_findPres_noProjFresh {md : Mode}
    {ac₁ ac₂ : Key md → (LevelParam → Nat) → AnnotTerm} {env₁ env₂ : Env md}
    (hfind₁₂ : ∀ n ci, env₁.find? n = some ci → env₂.find? n = some ci)
    (hag₁₂ : ∀ n, (env₁.find? n).isSome = true → ac₂ n = ac₁ n)
    (hchain : ∀ sn i entry, env₁.findProj? sn i = some entry → ¬(entry.off ≤ 1) →
      (env₁.find? (Ix.Kernel.projChainKey sn i)).isSome = true) :
    ∀ (ψ : LevelParam → Nat) (d : Nat) (e : Expr md),
      ConstsBound env₁ e → NoProjFresh env₁ e →
      ∀ {ea : AnnotTerm},
        denoteMeta ac₁ env₁ ψ d e = some ea →
        denoteMeta ac₂ env₂ ψ d e = some ea := by
  intro ψ d e
  induction d, e using denoteMeta.induct (env := env₁) with
  | case1 _ _ => intro _ _ _ h; rw [denoteMeta] at h ⊢; exact h
  | case2 _ _ _ => intro _ _ _ h; rw [denoteMeta] at h ⊢; exact h
  | case3 d n us ci hf hlen =>
    intro _ _ _ h
    rw [denoteMeta, hf] at h
    rw [denoteMeta, hfind₁₂ n ci hf, hag₁₂ n (by rw [hf]; rfl)]
    exact h
  | case4 d n us ci hf hlen =>
    intro _ _ _ h; rw [denoteMeta, hf] at h; dsimp only at h; rw [if_neg hlen] at h; exact nomatch h
  | case5 d n us hf =>
    intro hcb; have := constsBound_const.mp hcb; rw [hf] at this; exact nomatch this
  | case6 d ty body m ihty ihbody =>
    intro hcb hnp ea h
    obtain ⟨hb1, hb2⟩ := constsBound_forallE.mp hcb
    have hnp1 : NoProjFresh env₁ ty := fun T hT i =>
      (Ix.Kernel.Expr.noProjAt_forallE.mp (hnp T hT i)).1
    have hnp2 : NoProjFresh env₁ (body.instantiate1 (.fvar d ty)) := fun T hT i =>
      Ix.Kernel.Expr.NoProjAt.instantiate1 (Ix.Kernel.Expr.noProjAt_fvar.mpr (hnp1 T hT i))
        body 0 (Ix.Kernel.Expr.noProjAt_forallE.mp (hnp T hT i)).2
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv h
    rw [denoteMeta, ihty hb1 hnp1 hta,
      ihbody (ConstsBound.instantiate1 (constsBound_fvar.mpr hb1) body 0 hb2) hnp2 hba]
    rfl
  | case7 d ty body m ihty ihbody =>
    intro hcb hnp ea h
    obtain ⟨hb1, hb2⟩ := constsBound_lam.mp hcb
    have hnp1 : NoProjFresh env₁ ty := fun T hT i =>
      (Ix.Kernel.Expr.noProjAt_lam.mp (hnp T hT i)).1
    have hnp2 : NoProjFresh env₁ (body.instantiate1 (.fvar d ty)) := fun T hT i =>
      Ix.Kernel.Expr.NoProjAt.instantiate1 (Ix.Kernel.Expr.noProjAt_fvar.mpr (hnp1 T hT i))
        body 0 (Ix.Kernel.Expr.noProjAt_lam.mp (hnp T hT i)).2
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_lam_inv h
    rw [denoteMeta, ihty hb1 hnp1 hta,
      ihbody (ConstsBound.instantiate1 (constsBound_fvar.mpr hb1) body 0 hb2) hnp2 hba]
    rfl
  | case8 d f a ihf iha =>
    intro hcb hnp ea h
    obtain ⟨hb1, hb2⟩ := constsBound_app.mp hcb
    have hnp1 : NoProjFresh env₁ f := fun T hT i => (Ix.Kernel.Expr.noProjAt_app.mp (hnp T hT i)).1
    have hnp2 : NoProjFresh env₁ a := fun T hT i => (Ix.Kernel.Expr.noProjAt_app.mp (hnp T hT i)).2
    obtain ⟨fa, aa, hf', ha', rfl⟩ := denoteMeta_app_inv h
    rw [denoteMeta, ihf hb1 hnp1 hf', iha hb2 hnp2 ha']; rfl
  | case9 _ _ _ _ => intro _ _ _ h; rw [denoteMeta] at h; exact nomatch h
  | case10 d sn i e0 ihe =>
    intro hcb hnp ea h
    have hbe := constsBound_proj.mp hcb
    have hnpE : NoProjFresh env₁ e0 := fun T hT j => (Ix.Kernel.Expr.noProjAt_proj.mp (hnp T hT j)).2
    rw [denoteMeta] at h ⊢
    cases hde : denoteMeta ac₁ env₁ ψ d e0 with
    | none => simp [hde] at h
    | some ea0 =>
      rw [hde] at h
      rw [ihe hbe hnpE hde]
      cases hfp₁ : env₁.findProj? sn i with
      | none =>
        have hfp₂ : env₂.findProj? sn i = none := by
          unfold Ix.Kernel.Env.findProj? at hfp₁ ⊢
          cases hft : env₁.find? (Ix.Kernel.projTableName sn) with
          | none =>
            exact absurd ⟨rfl, rfl⟩ (Ix.Kernel.Expr.noProjAt_proj.mp (hnp sn hft i)).1
          | some ci =>
            rw [hft] at hfp₁
            rw [hfind₁₂ _ _ hft]
            exact hfp₁
        rw [hfp₁] at h; rw [hfp₂]; exact h
      | some entry =>
        obtain ⟨tbl, hft, hi, rfl⟩ := Ix.Kernel.Env.findProj?_some hfp₁
        have hfp₂ : env₂.findProj? sn i = some (tbl.entry i) :=
          Ix.Kernel.Env.findProj?_of_table (hfind₁₂ _ _ hft) hi
        rw [hfp₁] at h; rw [hfp₂]
        simp only [bind, Option.bind] at h ⊢
        unfold projNodeAV? at h ⊢
        by_cases hle' : (tbl.entry i).off ≤ 1
        · rw [if_pos hle'] at h ⊢; exact h
        · rw [if_neg hle'] at h ⊢
          have hch := hchain sn i _ hfp₁ hle'
          cases hfc : env₁.find? (Ix.Kernel.projChainKey sn i) with
          | none => rw [hfc] at hch; exact nomatch hch
          | some ci =>
            rw [hfc] at h
            rw [hfind₁₂ _ _ hfc, hag₁₂ _ (by rw [hfc]; rfl)]
            exact h
  | case11 d n hsup =>
    intro _ _ ea h
    obtain ⟨_, _, _, _, _, _, _, _, hN, hZ, hS, -⟩ := Ix.Kernel.natLitSupported_inv hsup
    have hsup₂ : Ix.Kernel.natLitSupported env₂ = true := by
      rw [← Ix.Kernel.natLitSupported_congr (env₁ := env₁) (env₂ := env₂)
        (by rw [hN, hfind₁₂ _ _ hN]) (by rw [hZ, hfind₁₂ _ _ hZ]) (by rw [hS, hfind₁₂ _ _ hS])]
      exact hsup
    rw [denoteMeta, if_pos hsup] at h
    rw [denoteMeta, if_pos hsup₂,
      hag₁₂ Ix.Kernel.natZeroName (by rw [hZ]; rfl),
      hag₁₂ Ix.Kernel.natSuccName (by rw [hS]; rfl)]
    exact h
  | case12 _ _ hsup => intro _ _ _ h; rw [denoteMeta, if_neg hsup] at h; exact nomatch h
  | case13 d s hsup =>
    intro _ _ ea h
    obtain ⟨hnat, _, _, _, _, _, _, _, _, _, _, hS, hO, hL, hN, hC, hH, hF, -⟩ :=
      Ix.Kernel.strLitSupported_inv hsup
    obtain ⟨_, _, _, _, _, _, _, _, hNat, hZ, hSu, -⟩ := Ix.Kernel.natLitSupported_inv hnat
    have hnat₂ : Ix.Kernel.natLitSupported env₂ = true := by
      rw [← Ix.Kernel.natLitSupported_congr (env₁ := env₁) (env₂ := env₂)
        (by rw [hNat, hfind₁₂ _ _ hNat]) (by rw [hZ, hfind₁₂ _ _ hZ]) (by rw [hSu, hfind₁₂ _ _ hSu])]
      exact hnat
    have hsup₂ : Ix.Kernel.strLitSupported env₂ = true := by
      unfold Ix.Kernel.strLitSupported at hsup ⊢
      simp only [Bool.and_eq_true] at hsup ⊢
      refine ⟨⟨⟨⟨⟨⟨⟨hnat₂, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simpa only [Ix.Kernel.stringTyOk, hS, hfind₁₂ _ _ hS] using hsup.1.1.1.1.1.1.2
      · simpa only [Ix.Kernel.stringOfListTyOk, hO, hfind₁₂ _ _ hO] using hsup.1.1.1.1.1.2
      · simpa only [Ix.Kernel.listTyOk, hL, hfind₁₂ _ _ hL] using hsup.1.1.1.1.2
      · simpa only [Ix.Kernel.listNilTyOk, hN, hfind₁₂ _ _ hN] using hsup.1.1.1.2
      · simpa only [Ix.Kernel.listConsTyOk, hC, hfind₁₂ _ _ hC] using hsup.1.1.2
      · simpa only [Ix.Kernel.charTyOk, hH, hfind₁₂ _ _ hH] using hsup.1.2
      · simpa only [Ix.Kernel.charOfNatTyOk, hF, hfind₁₂ _ _ hF] using hsup.2
    rw [denoteMeta, if_pos hsup] at h
    rw [denoteMeta, if_pos hsup₂,
      hag₁₂ Ix.Kernel.stringOfListName (by rw [hO]; rfl),
      hag₁₂ Ix.Kernel.listNilName (by rw [hN]; rfl),
      hag₁₂ Ix.Kernel.charName (by rw [hH]; rfl),
      hag₁₂ Ix.Kernel.listConsName (by rw [hC]; rfl),
      hag₁₂ Ix.Kernel.charOfNatName (by rw [hF]; rfl),
      hag₁₂ Ix.Kernel.natZeroName (by rw [hZ]; rfl),
      hag₁₂ Ix.Kernel.natSuccName (by rw [hSu]; rfl)]
    have hlpN : levelParamsAt env₂ Ix.Kernel.listNilName = levelParamsAt env₁ Ix.Kernel.listNilName := by
      simp only [levelParamsAt, hN, hfind₁₂ _ _ hN]
    have hlpC : levelParamsAt env₂ Ix.Kernel.listConsName = levelParamsAt env₁ Ix.Kernel.listConsName := by
      simp only [levelParamsAt, hC, hfind₁₂ _ _ hC]
    rw [hlpN, hlpC]; exact h
  | case14 _ _ hsup => intro _ _ _ h; rw [denoteMeta, if_neg hsup] at h; exact nomatch h
  | case15 _ e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    intro _ _ _ h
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
    | lit l => cases l with | natVal _ => exact (h9 _ rfl).elim | strVal _ => exact (h10 _ rfl).elim

private theorem nativeCore_lfpClause (V : Type w) [SetTheory V]
    {μ : CheckMode} {md : Mode} {env₂ env₀ : Env md}
    {mp₂ : EnvModelM V μ env₂}
    {p : NativeParts md} {cvS cvTa : ConstantVal md} {ctorsA : List (ConstantVal md × Nat)}
    {bsT : List (Expr md × BinderMeta)}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat}
    {fssZ : (LevelParam → Nat) → List (List AnnotTerm)}
    {idxF : Nat → List (Expr md)}
    {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {srcsF : Nat → List (Option Nat)}
    {ksF : Nat → List RecFieldKind}
    {fvsPF xFvsF : Nat → List (Expr md)}
    {xrestF : Nat → Expr md}
    {eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    (hfam : NativeFamAt mp₂ p cvS cvTa ctorsA env₀ bsT ppsAll uAV fssZ idxF dsF esF srcsF ksF
      fvsPF xFvsF xrestF eissF tssF)
    (hRealChains : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
        Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
        ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
          (ksF j) (tssF j ψ) (((dsF j ψ).drop p.nP).map (·.2.2)) (eissF j ψ) (esF j ψ) ∧
        ChainValidFacts p.nP cA.2 ρp (ksF j) (tssF j ψ)
          (((dsF j ψ).drop p.nP).map (·.2.2)) (eissF j ψ) (esF j ψ))
    (hXReal : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)))
    (hCarrierEq : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V ((nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF).params ψ).reverse ρp →
      (nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF).carrier ψ ρp 0 =
        fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)) p.nIdx
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) ∧
      fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)) p.nIdx
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) =
      fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)) p.nIdx
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (fssZ ψ)
          (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))) :
    LfpClause mp₂.base2.acval (nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF) := by
  let D : LfpDatum V md := nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF
  let Ids : (LevelParam → Nat) → List AnnotTerm := fun ψ => ((ppsAll ψ).drop p.nP).map (·.2.2)
  let rss : List (List Bool) := rssOfK ksF ctorsA.length
  let Tlss : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm))) :=
    fun ψ => tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  let Eiss : (LevelParam → Nat) → List (List (List AnnotTerm)) :=
    fun ψ => eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  let Fss : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  let Ess : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  have hlenIds : ∀ ψ, (Ids ψ).length = p.nIdx := fun ψ => by simp [Ids, hfam.former.len ψ]
  have hlenFss : ∀ ψ, (Fss ψ).length = ctorsA.length := fun ψ => by
    simp [Fss, fssOfR_length, fixCtorDataList_length]
  have hFssD : ∀ ψ j cA, ctorsA[j]? = some cA →
      (Fss ψ).getD j [] = ((dsF j ψ).drop p.nP).map (·.2.2) :=
    fun ψ j cA hj => fssOfR_fixCtorDataList_getD hj
  have hEssD : ∀ ψ j cA, ctorsA[j]? = some cA → (Ess ψ).getD j [] = esF j ψ :=
    fun ψ j cA hj => essOfR_fixCtorDataList_getD hj
  have hEissD : ∀ ψ j cA, ctorsA[j]? = some cA → (Eiss ψ).getD j [] = eissF j ψ :=
    fun ψ j cA hj => eissOfR_fixCtorDataList_getD hj
  have hTlssD : ∀ ψ j cA, ctorsA[j]? = some cA → (Tlss ψ).getD j [] = tssF j ψ :=
    fun ψ j cA hj => tlssOfR_fixCtorDataList_getD hj
  refine
    { kN := Nat.le_refl 1
      idxOk := fun ψ ρp hρp c hc => by
        obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
        exact (hfam.frames ψ ρp hρp).1.hI
      maps := fun ψ ρp hρp X hX c hc => by
        obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
        have hXR := hXReal ψ ρp hρp
        have hX0 : X 0 ∈ˢ lfpFamSpace V (D.w ψ) (idxSet (uAV ψ) ρp (Ids ψ)) := by
          rw [lfpFamSpace_eq]; exact hX 0 Nat.one_pos
        have hmem := famFI_mem hXR.hok hX0
        dsimp only [nativeLfpDatum]
        rw [← hlenIds ψ]
        rwa [lfpFamSpace_eq] at hmem
      fitAcc := fun ψ ρp hρp =>
        nativeLfpDatum_fitAcc (by simp [hfam.former.len ψ])
          (fun j cA hj => ⟨(hfam.ctor j cA hj).len ψ, (hfam.ctor j cA hj).ksLen,
            fun i hi hk => (hfam.ctor j cA hj).eisLen ψ i hk hi,
            fun i hi hk => (hfam.ctor j cA hj).eisLenRefl ψ i hk hi,
            fun i d hd => (hfam.ctor j cA hj).tssBits ψ i d hd,
            fun i hk => (hfam.ctor j cA hj).tssNone ψ i hk⟩)
          (fun j cA hj => (hRealChains j cA hj ψ ρp hρp).1)
      fibre := fun ψ ρp hρp X hX c hc t ht x => ?_
      leaf := fun mm hmm ψ ρ as is hsa hsi => ?_
      mkZero := fun ψ hw _ j fs => by
        dsimp only [nativeLfpDatum] at hw ⊢
        rw [hw, injW_zero]
      mkInj := fun ψ hw c _ j fs j' fs' hj hj' hfl hfl' heq => ?_
      ctor := fun c hc j ψ ρ as fs t hsa ht hHF => ?_
      parsLen := fun _ _ _ => rfl
      parsSat := fun _ _ _ _ h => h
      parsSatInv := fun _ _ _ _ h => h
      resIdxFit := fun ψ ρp hρp c hc j hj fs hsp => ?_
      injNePt := fun ψ hw _ _ j fs => by
        dsimp only [nativeLfpDatum] at hw ⊢
        rw [if_neg hw, injW_pos hw]
        unfold inj spair
        exact (pt_ne_kpair (V := V) (vnat j) _).symm
      fieldsOk := fun ψ ρp hρp _ X hX c hc j hj => ?_ }
  · -- `fibre`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    have hXR := hXReal ψ ρp hρp
    have hX0 : X 0 ∈ˢ lfpFamSpace V (D.w ψ) (idxSet (uAV ψ) ρp (Ids ψ)) := by
      rw [lfpFamSpace_eq]; exact hX 0 Nat.one_pos
    change t ∈ˢ idxSet (uAV ψ) ρp (Ids ψ) at ht
    show x ∈ˢ app (famFI (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) p.nIdx
      rss (Tlss ψ) (Eiss ψ) (Fss ψ) (Ess ψ) (X 0)) t ↔ _
    rw [← hlenIds ψ, famFI_app ht]
    have hI := hXR.hI
    constructor
    · intro hx
      by_cases hw : p.resSort.eval ψ = 0
      · rw [hw] at hx
        obtain ⟨rfl, j, fs, hjF, hfsLen, hspXI, hEqAll⟩ := fixStepI_zero_elim hx
        have hjA : j < ctorsA.length := by rwa [hlenFss ψ] at hjF
        let cA := ctorsA[j]
        have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hjA
        have hsf := hXR.hfit (X 0) hX0 t ht j hjF
        rw [rssOfK_getD hjA, hTlssD ψ j cA hget, hEissD ψ j cA hget, hFssD ψ j cA hget] at hspXI hsf
        have hspH : SpineFit (D.frame ψ ρp X) (D.fields ψ 0 j) fs := by
          have := (spineFit_nativeHoleFields_iff_chainXIGo hI _ 0 [] fs rfl hsf).mpr
            (by simpa [Ids] using hspXI)
          simpa [D, nativeLfpDatum, LfpDatum.frame, LfpDatum.holeVal] using this
        have hEq := (EqAll_eqsXI_gen hfsLen).mp hEqAll
        rw [hFssD ψ j cA hget] at hfsLen
        have hfsLenC : fs.length = cA.2 := by rw [hfsLen]; simp [(hfam.ctor j cA hget).len ψ]
        rw [hEssD ψ j cA hget] at hEq
        refine ⟨j, fs, ⟨hjA, hspH, fun l hl => ?_⟩, ?_⟩
        · have hlE : l < (esF j ψ).length := by
            rw [(hfam.ctor j cA hget).lenE ψ, ← hlenIds ψ]; exact hl
          refine ⟨((esF j ψ)[l]).liftN 1 (ctorsA.getD j default).2, ?_, ?_⟩
          · simp only [nativeLfpDatum, List.getElem?_map, List.getElem?_eq_getElem hlE, Option.map_some]
          · have hcn : (ctorsA.getD j default).2 = fs.length := by
              rw [List.getD_eq_getElem?_getD, hget]; exact hfsLenC.symm
            rw [hcn]
            have hframeEq : D.frame ψ ρp X = cons (D.holeVal ψ ρp X 0) ρp := by
              simp [LfpDatum.frame, D, nativeLfpDatum]
            rw [hframeEq, interp_lift1_hole]
            have := hEq l hl
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlE, Option.getD_some] at this
        · simp only [nativeLfpDatum, hw, injW_zero]
      · obtain ⟨j, fs, rfl, hjF, hfsLen, hspXI, hEqAll⟩ := fixStepI_elim hw hx
        have hjA : j < ctorsA.length := by rwa [hlenFss ψ] at hjF
        let cA := ctorsA[j]
        have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hjA
        have hsf := hXR.hfit (X 0) hX0 t ht j hjF
        rw [rssOfK_getD hjA, hTlssD ψ j cA hget, hEissD ψ j cA hget, hFssD ψ j cA hget] at hspXI hsf
        have hspH : SpineFit (D.frame ψ ρp X) (D.fields ψ 0 j) fs := by
          have := (spineFit_nativeHoleFields_iff_chainXIGo hI _ 0 [] fs rfl hsf).mpr
            (by simpa [Ids] using hspXI)
          simpa [D, nativeLfpDatum, LfpDatum.frame, LfpDatum.holeVal] using this
        have hEq := (EqAll_eqsXI_gen hfsLen).mp hEqAll
        rw [hFssD ψ j cA hget] at hfsLen
        have hfsLenC : fs.length = cA.2 := by rw [hfsLen]; simp [(hfam.ctor j cA hget).len ψ]
        rw [hEssD ψ j cA hget] at hEq
        refine ⟨j, fs, ⟨hjA, hspH, fun l hl => ?_⟩, ?_⟩
        · have hlE : l < (esF j ψ).length := by
            rw [(hfam.ctor j cA hget).lenE ψ, ← hlenIds ψ]; exact hl
          refine ⟨((esF j ψ)[l]).liftN 1 (ctorsA.getD j default).2, ?_, ?_⟩
          · simp only [nativeLfpDatum, List.getElem?_map, List.getElem?_eq_getElem hlE, Option.map_some]
          · have hcn : (ctorsA.getD j default).2 = fs.length := by
              rw [List.getD_eq_getElem?_getD, hget]; exact hfsLenC.symm
            rw [hcn]
            have hframeEq : D.frame ψ ρp X = cons (D.holeVal ψ ρp X 0) ρp := by
              simp [LfpDatum.frame, D, nativeLfpDatum]
            rw [hframeEq, interp_lift1_hole]
            have := hEq l hl
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlE, Option.getD_some] at this
        · simp only [nativeLfpDatum, injW_pos hw, if_neg hw]
    · rintro ⟨j, fs, ⟨hjA', hspH, hresH⟩, rfl⟩
      have hjA : j < ctorsA.length := by simpa [D, nativeLfpDatum] using hjA'
      have hjF : j < (Fss ψ).length := by rw [hlenFss ψ]; exact hjA
      let cA := ctorsA[j]
      have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hjA
      have hsf := hXR.hfit (X 0) hX0 t ht j hjF
      rw [rssOfK_getD hjA, hTlssD ψ j cA hget, hEissD ψ j cA hget, hFssD ψ j cA hget] at hsf
      have hspXI : SpineFit (cons t (cons (X 0) ρp))
          (chainXIGo (uAV ψ) (Ids ψ) (rss.getD j []) ((Tlss ψ).getD j [])
            ((Eiss ψ).getD j []) ((Fss ψ).getD j []) 0) fs := by
        rw [rssOfK_getD hjA, hTlssD ψ j cA hget, hEissD ψ j cA hget, hFssD ψ j cA hget]
        refine (spineFit_nativeHoleFields_iff_chainXIGo hI (((dsF j ψ).drop p.nP).map (·.2.2))
          0 [] fs rfl hsf).mp ?_
        simpa [D, nativeLfpDatum, LfpDatum.frame, LfpDatum.holeVal] using hspH
      have hfsLen : fs.length = ((Fss ψ).getD j []).length := by
        rw [hspXI.length_eq, chainXIGo_length]
      have hfsLenC : fs.length = cA.2 := by
        rw [hfsLen, hFssD ψ j cA hget]; simp [(hfam.ctor j cA hget).len ψ]
      have hEqAll : EqAll (consList fs (cons t (cons (X 0) ρp)))
          (eqsXI (Ids ψ).length ((Fss ψ).getD j []).length ((Ess ψ).getD j [])) := by
        refine (EqAll_eqsXI_gen hfsLen).mpr fun l hl => ?_
        obtain ⟨e, heGet, heEq⟩ := hresH l hl
        have hlE : l < (esF j ψ).length := by
          rw [(hfam.ctor j cA hget).lenE ψ, ← hlenIds ψ]; exact hl
        simp only [nativeLfpDatum, List.getElem?_map, List.getElem?_eq_getElem hlE,
          Option.map_some, Option.some.injEq] at heGet
        subst heGet
        have hcn : (ctorsA.getD j default).2 = fs.length := by
          rw [List.getD_eq_getElem?_getD, hget]; exact hfsLenC.symm
        have hframeEq : D.frame ψ ρp X = cons (D.holeVal ψ ρp X 0) ρp := by
          simp [LfpDatum.frame, D, nativeLfpDatum]
        rw [hcn, hframeEq, interp_lift1_hole] at heEq
        rw [hEssD ψ j cA hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlE,
          Option.getD_some]
        exact heEq
      have hchainFit : SpineFit (cons t (cons (X 0) ρp))
          (chainXI (uAV ψ) (Ids ψ) (Ids ψ).length (rss.getD j []) ((Tlss ψ).getD j [])
            ((Eiss ψ).getD j []) ((Fss ψ).getD j []) ((Ess ψ).getD j []))
          (fs ++ [pt]) :=
        spineFit_append_idxEq.mpr ⟨fs, rfl, hspXI, hEqAll⟩
      unfold fixStepI
      have hfib : sumFibre (p.resSort.eval ψ) (cons t (cons (X 0) ρp))
          (chainsXI (uAV ψ) (Ids ψ) (Ids ψ).length rss (Tlss ψ) (Eiss ψ) (Fss ψ) (Ess ψ)) j =
          towerSet (p.resSort.eval ψ) (teleOfFields (cons t (cons (X 0) ρp))
            (chainXI (uAV ψ) (Ids ψ) (Ids ψ).length (rss.getD j []) ((Tlss ψ).getD j [])
              ((Eiss ψ).getD j []) ((Fss ψ).getD j []) ((Ess ψ).getD j []))) := by
        unfold sumFibre; rw [chainsXI_getElem?, if_pos hjF]
      refine injW_mem (i := j) ?_
      rw [hfib]
      by_cases hw : p.resSort.eval ψ = 0
      · rw [if_pos hw, hw]; exact pt_mem_tower (fitsS_teleOfFields.mpr hchainFit)
      · rw [if_neg hw]; exact mkTower_mem_teleOfFields hw hchainFit
  · -- `leaf`
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    have hρp : Sat V (D.params ψ).reverse (consList as ρ) := by
      simpa using sat_of_spineFit (Sat_nil V ρ) hsa
    have hspAll : SpineFit ρ ((ppsAll ψ).map (·.2.2)) (as ++ is) := by
      have hsplit : (ppsAll ψ).map (·.2.2) =
          ((ppsAll ψ).take p.nP).map (·.2.2) ++ ((ppsAll ψ).drop p.nP).map (·.2.2) := by
        rw [← List.map_append, List.take_append_drop]
      rw [hsplit]
      exact hsa.append hsi
    have hlenIs : is.length = (Ids ψ).length := hsi.length_eq
    have hsh : shiftE (Ids ψ).length 0 (consList (as ++ is) ρ) = consList as ρ := by
      rw [consList_append, ← hlenIs, shiftE_consList]
    have hfr : Semantics.frameIdx (Ids ψ).length (consList (as ++ is) ρ) = is := by
      rw [consList_append, ← hlenIs, frameIdx_consList']
    have hbase : FixBaseI (uAV ψ) (p.resSort.eval ψ) (consList (as ++ is) ρ) (Ids ψ)
        rss (Tlss ψ) (Eiss ψ) (fssZ ψ) (Ess ψ) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hsh]; exact (hfam.frames ψ (consList as ρ) hρp).1.hI
      · rw [hsh]; exact (hfam.frames ψ (consList as ρ) hρp).1.hok
      · rw [hsh, hfr]; exact hsi
    show (as ++ is).foldl app (interp V ρ (mp₂.base2.acval p.cvT.name ψ)) =
      app (D.carrier ψ (consList as ρ) 0) (tupW (uAV ψ) is)
    rw [hfam.leafT ψ]
    have hfold := nativeTyAVI_fold (u := uAV ψ) (w := p.resSort.eval ψ)
      (Ids := Ids ψ) (rss := rss) (tlss := Tlss ψ) (Eiss := Eiss ψ) (Fss := fssZ ψ)
      (Ess := Ess ψ) hspAll hbase
    rw [hsh, hfr] at hfold
    rw [hfold]
    obtain ⟨hc1, hc2⟩ := hCarrierEq ψ (consList as ρ) hρp
    rw [hc1, hc2, hlenIds ψ]
  · -- `mkInj`
    dsimp only [nativeLfpDatum] at hw heq
    rw [if_neg hw, if_neg hw, injW_pos hw, injW_pos hw] at heq
    unfold inj spair at heq
    obtain ⟨hjEq, htwEq⟩ := kpair_inj heq
    have hjv : j = j' := vnat_inj hjEq
    subst hjv
    refine ⟨rfl, ?_⟩
    have hlenEq : (fs ++ [pt]).length = (fs' ++ [pt]).length := by
      simp [hfl, hfl']
    have happ := mkTower_inj hlenEq htwEq
    exact List.append_inj_left' happ rfl
  · -- `ctor`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    obtain ⟨hjA', hspH, _⟩ := hHF
    have hjA : j < ctorsA.length := by simpa [D, nativeLfpDatum] using hjA'
    let cA := ctorsA[j]
    have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hjA
    have hρp : Sat V (D.params ψ).reverse (consList as ρ) := by
      simpa using sat_of_spineFit (Sat_nil V ρ) hsa
    have hρpC : Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse (consList as ρ) :=
      (hfam.paramsIff j cA hget ψ (consList as ρ)).mp hρp
    have hCtorName : D.ctorName 0 j = cA.1.name := by
      simp only [D, nativeLfpDatum, List.getD_eq_getElem?_getD, hget]; rfl
    rw [hCtorName, hfam.leafC j cA hget ψ]
    by_cases hw : p.resSort.eval ψ = 0
    · rw [hw, sumMkAV_zero, foldl_app_pt']
      simp only [nativeLfpDatum, hw, injW_zero]
    · have hXR := hXReal ψ (consList as ρ) hρp
      have hReal := (hfam.frames ψ (consList as ρ) hρp).2.1
      obtain ⟨hc1, hc2⟩ := hCarrierEq ψ (consList as ρ) hρp
      have hjF : j < (Fss ψ).length := by rw [hlenFss ψ]; exact hjA
      have hsf := hXR.hfit (D.carrier ψ (consList as ρ) 0)
        (by rw [lfpFamSpace_eq]; exact lfpTuple_mem _ _ _ _ 0 Nat.one_pos) t ht j hjF
      rw [rssOfK_getD hjA, hTlssD ψ j cA hget, hEissD ψ j cA hget, hFssD ψ j cA hget] at hsf
      have hspXI : SpineFit (cons t (cons (D.carrier ψ (consList as ρ) 0) (consList as ρ)))
          (chainXIGo (uAV ψ) (Ids ψ) (rsOf (ksF j)) (tssF j ψ) (eissF j ψ)
            (((dsF j ψ).drop p.nP).map (·.2.2)) 0) fs :=
        (spineFit_nativeHoleFields_iff_chainXIGo hXR.hI _ 0 [] fs rfl hsf).mp
          (by simpa [D, nativeLfpDatum, LfpDatum.frame, LfpDatum.holeVal] using hspH)
      have hcrSelf : ChainRealI (D.carrier ψ (consList as ρ) 0) (uAV ψ) (p.resSort.eval ψ)
          (consList as ρ) (Ids ψ) (rsOf (ksF j)) (tssF j ψ) (eissF j ψ) 0 []
          (((dsF j ψ).drop p.nP).map (·.2.2)) (((dsF j ψ).drop p.nP).map (·.2.2)) := by
        have hcr0 := hReal.2.2.2.2 j hjF
        rw [rssOfK_getD hjA, hTlssD ψ j cA hget, hEissD ψ j cA hget, hFssD ψ j cA hget] at hcr0
        rw [hc1, hc2]
        have hgo : ∀ (i : Nat) (as' : List V) (Fs₀' Fs' : List AnnotTerm),
            ChainRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) (consList as ρ) (Ids ψ) p.nIdx
              rss (Tlss ψ) (Eiss ψ) (fssZ ψ) (Ess ψ))
              (uAV ψ) (p.resSort.eval ψ) (consList as ρ) (Ids ψ) (rsOf (ksF j))
              (tssF j ψ) (eissF j ψ) i as' Fs₀' Fs' →
            ChainRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) (consList as ρ) (Ids ψ) p.nIdx
              rss (Tlss ψ) (Eiss ψ) (fssZ ψ) (Ess ψ))
              (uAV ψ) (p.resSort.eval ψ) (consList as ρ) (Ids ψ) (rsOf (ksF j))
              (tssF j ψ) (eissF j ψ) i as' Fs' Fs' := by
          intro i as' Fs₀' Fs'
          induction Fs₀' generalizing i as' Fs' with
          | nil => intro h; cases Fs' with | nil => trivial | cons _ _ => exact h.elim
          | cons F₀' Fs₀' ih =>
            intro h
            cases Fs' with
            | nil => exact h.elim
            | cons F' Fs' =>
              obtain ⟨hh, htl⟩ := h
              refine ⟨?_, fun a ha => ih (i + 1) (as' ++ [a]) Fs' (htl a ha)⟩
              split
              · rename_i hrs; rwa [if_pos hrs] at hh
              · rfl
        exact hgo 0 [] _ _ hcr0
      have hspReal : SpineFit (consList as ρ) (((dsF j ψ).drop p.nP).map (·.2.2)) fs :=
        spineFit_real_of_XI hXR.hI (fun _ _ _ h => h) _ _ 0 [] fs rfl hcrSelf hsf hspXI
      have hspP : SpineFit ρ (((dsF j ψ).take p.nP).map (·.2.2)) as :=
        (spineFit_iff_of_sat_iff
          (by simp [hfam.former.len ψ, (hfam.ctor j cA hget).len ψ])
          (fun ρ' => hfam.paramsIff j cA hget ψ ρ') ρ as
          (by rw [hsa.length_eq]; simp [nativeLfpDatum, hfam.former.len ψ])).mp hsa
      have hokAll : SumFieldsOkB (p.resSort.eval ψ) (consList as ρ) (uChains (Fss ψ)) := by
        refine SumFieldsOkB_uChains fun Fs' hFs' => ?_
        obtain ⟨j', hj'⟩ := List.getElem?_of_mem hFs'
        have hj'A : j' < ctorsA.length := by
          have := (List.getElem?_eq_some_iff.mp hj').1; rwa [hlenFss ψ] at this
        have hget' : Fs' = (Fss ψ).getD j' [] := by
          rw [List.getD_eq_getElem?_getD, hj']; rfl
        rw [hget']
        exact ((hfam.frames ψ (consList as ρ) hρp).2.2.1 j' hj'A).1
      have hjU : (uChains (Fss ψ))[j]? =
          some (((dsF j ψ).drop p.nP).map (·.2.2) ++ [idxEqAV []]) := by
        rw [uChains_getElem?, List.getElem?_eq_getElem hjF, Option.map_some]
        congr 1; congr 1
        have := hFssD ψ j cA hget
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjF, Option.getD_some] at this
      have hdsSplit : dsF j ψ = (dsF j ψ).take p.nP ++ (dsF j ψ).drop p.nP :=
        (List.take_append_drop p.nP (dsF j ψ)).symm
      have hfold := sumMkAV_fold (V := V) hw hspP hspReal hokAll hjU
      rw [← hdsSplit] at hfold
      simpa [D, nativeLfpDatum, injW_pos hw, if_neg hw, Fss] using hfold
  · -- `resIdxFit`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    have hj : j < ctorsA.length := by simpa [D, nativeLfpDatum] using hj
    let cA := ctorsA[j]
    have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hj
    have hspReal : SpineFit ρp (((dsF j ψ).drop p.nP).map (·.2.2)) fs := by
      have hReal := (hfam.frames ψ ρp hρp).2.1
      obtain ⟨hc1, hc2⟩ := hCarrierEq ψ ρp hρp
      have hjF : j < (Fss ψ).length := by rw [hlenFss ψ]; exact hj
      have hcrSelf : ChainRealI (D.carrier ψ ρp 0) (uAV ψ) (p.resSort.eval ψ)
          ρp (Ids ψ) (rsOf (ksF j)) (tssF j ψ) (eissF j ψ) 0 []
          (((dsF j ψ).drop p.nP).map (·.2.2)) (((dsF j ψ).drop p.nP).map (·.2.2)) := by
        have hcr0 := hReal.2.2.2.2 j hjF
        rw [rssOfK_getD hj, hTlssD ψ j cA hget, hEissD ψ j cA hget, hFssD ψ j cA hget] at hcr0
        rw [hc1, hc2]
        have hgo : ∀ (i : Nat) (as' : List V) (Fs₀' Fs' : List AnnotTerm),
            ChainRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) p.nIdx
              rss (Tlss ψ) (Eiss ψ) (fssZ ψ) (Ess ψ))
              (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) (rsOf (ksF j))
              (tssF j ψ) (eissF j ψ) i as' Fs₀' Fs' →
            ChainRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) p.nIdx
              rss (Tlss ψ) (Eiss ψ) (fssZ ψ) (Ess ψ))
              (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) (rsOf (ksF j))
              (tssF j ψ) (eissF j ψ) i as' Fs' Fs' := by
          intro i as' Fs₀' Fs'
          induction Fs₀' generalizing i as' Fs' with
          | nil => intro h; cases Fs' with | nil => trivial | cons _ _ => exact h.elim
          | cons F₀' Fs₀' ih =>
            intro h
            cases Fs' with
            | nil => exact h.elim
            | cons F' Fs' =>
              obtain ⟨hh, htl⟩ := h
              refine ⟨?_, fun a ha => ih (i + 1) (as' ++ [a]) Fs' (htl a ha)⟩
              split
              · rename_i hrs; rwa [if_pos hrs] at hh
              · rfl
        exact hgo 0 [] _ _ hcr0
      have hwalk : ∀ (i : Nat) (as bs : List V) (Fs' : List AnnotTerm), as.length = i →
          ChainRealI (D.carrier ψ ρp 0) (uAV ψ) (p.resSort.eval ψ)
            ρp (Ids ψ) (rsOf (ksF j)) (tssF j ψ) (eissF j ψ) i as Fs' Fs' →
          SpineFit (consList as (D.frame ψ ρp (D.carrier ψ ρp)))
            (nativeHoleFieldsGo (rsOf (ksF j)) (tssF j ψ) (eissF j ψ) Fs' i) bs →
          SpineFit (consList as ρp) Fs' bs := by
        intro i as bs Fs'
        induction Fs' generalizing i as bs with
        | nil => intro _ _ h; cases bs with | nil => trivial | cons _ _ => exact h.elim
        | cons F' Fs' ih =>
          intro hi hcr hsp'
          subst hi
          cases bs with
          | nil => exact hsp'.elim
          | cons b bs =>
            simp only [nativeHoleFieldsGo, SpineFit] at hsp'
            obtain ⟨hb, hrest⟩ := hsp'
            obtain ⟨hh, htl⟩ := hcr
            have hframeEq : D.frame ψ ρp (D.carrier ψ ρp) =
                cons (holeFam ρp (Ids ψ) fun vs => app (D.carrier ψ ρp 0) (tupW (uAV ψ) vs)) ρp := by
              simp [LfpDatum.frame, LfpDatum.holeVal, D, nativeLfpDatum, Ids]
            have hb' : b ∈ˢ interp V (consList as ρp) F' := by
              by_cases hri : (rsOf (ksF j)).getD as.length false = true
              · rw [if_pos hri] at hh
                rw [hframeEq, interp_nativeHoleField_rec F' as hri hh.1] at hb
                rwa [hh.2]
              · have hri' : (rsOf (ksF j)).getD as.length false = false := by simpa using hri
                rwa [hframeEq, interp_nativeHoleField_ord F' as _ hri'] at hb
            refine ⟨hb', ?_⟩
            rw [consList_snoc'] at hrest ⊢
            exact ih (as.length + 1) (as ++ [b]) bs (length_snoc' b as) (htl b hb') hrest
      exact hwalk 0 [] fs _ rfl hcrSelf (by simpa [D, nativeLfpDatum] using hsp)
    have hidxFit := ((hfam.frames ψ ρp hρp).2.2.1 j hj).2 fs
      (by rw [hFssD ψ j cA hget]; exact hspReal)
    have hfsLen : fs.length = cA.2 := by
      rw [hspReal.length_eq]; simp [(hfam.ctor j cA hget).len ψ]
    have hcn : (ctorsA.getD j default).2 = fs.length := by
      rw [List.getD_eq_getElem?_getD, hget]; exact hfsLen.symm
    have hframeEq : D.frame ψ ρp (D.carrier ψ ρp) = cons (D.holeVal ψ ρp (D.carrier ψ ρp) 0) ρp := by
      simp [LfpDatum.frame, D, nativeLfpDatum]
    have hmapEq : (D.resIdx ψ 0 j).map (interp V (consList fs (D.frame ψ ρp (D.carrier ψ ρp)))) =
        idxValsAt ρp ((Ess ψ).getD j []) fs := by
      rw [hframeEq]
      simp only [D, nativeLfpDatum, idxValsAt, List.map_map, hEssD ψ j cA hget, hcn]
      exact List.map_congr_left fun E _ => interp_lift1_hole E fs _
    rw [hmapEq]
    exact hidxFit.2
  · -- `fieldsOk`
    obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    let cA := ctorsA[j]
    have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hj
    have hX0 : X 0 ∈ˢ lfpFamSpace V (D.w ψ) (idxSet (uAV ψ) ρp (Ids ψ)) := by
      rw [lfpFamSpace_eq]; exact hX 0 Nat.one_pos
    have := fieldsOkB_nativeHoleFields_of_chainFacts hX0 (hRealChains j cA hget ψ ρp hρp).1
      cA.2 [] [] (by simp) (Nat.zero_le _) (ShadowRel.nil _ _) trivial
    simpa [D, nativeLfpDatum, LfpDatum.frame, LfpDatum.holeVal, Ids] using this

private theorem nativeCore_lfpCtorReads (V : Type w) [SetTheory V]
    {μ : CheckMode} {md : Mode} {env env₂ env₀ : Env md}
    {mp₂ : EnvModelM V μ env₂}
    {p : NativeParts md} {cvS cvTa : ConstantVal md} {caps : IndCaps md}
    {ctorsA : List (ConstantVal md × Nat)}
    {bsT : List (Expr md × BinderMeta)}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat}
    {fssZ : (LevelParam → Nat) → List (List AnnotTerm)}
    {idxF : Nat → List (Expr md)}
    {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {srcsF : Nat → List (Option Nat)}
    {ksF : Nat → List RecFieldKind}
    {fvsPF xFvsF : Nat → List (Expr md)}
    {xrestF : Nat → Expr md}
    {eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    (hTfresh : env.find? p.cvT.name = none)
    (hfT₂ : env₂.find? p.cvT.name = some (.indInfo cvS caps))
    (hfC₂ : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      env₂.find? cA.1.name = some (.ctorInfo cA.1 p.nP cA.2))
    (hctorRun : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      cA.1.type.hasFvar = false ∧ ∃ (c : ConstantVal md × Nat) (sorts : List Level),
        SumCtorRunJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩ ⟨.indInfo cvS caps :: env.consts⟩
          p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large c.1 cA.2 cvTa cA.1 sorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA p.kinds = true)
    (hfam : NativeFamAt mp₂ p cvS cvTa ctorsA env₀ bsT ppsAll uAV fssZ idxF dsF esF srcsF ksF
      fvsPF xFvsF xrestF eissF tssF)
    (hFormerReadS : ∀ ψ : LevelParam → Nat,
      ∃ taS : AnnotTerm,
        denoteMeta mp₂.base2.acval env₂ ψ 0 cvS.type = some taS ∧
        (∀ ρ : Nat → V, interp V ρ taS = interp V ρ (mkPisAV (ppsAll ψ) (.sort (p.resSort.eval ψ)))))
    (hrd : LfpReads mp₂.base2.acval env₂
      (nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF)) :
    LfpCtorReads mp₂.base2.acval env₂
      (nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF) := by
  let D : LfpDatum V md := nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF
  refine ⟨rfl, fun c hc j hj => ?_⟩
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  let cA := ctorsA[j]
  have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hj
  obtain ⟨hfvC, c0, sorts, hCtor⟩ := hctorRun j cA hget
  have hD2 := hfam.ctor j cA hget
  have hlpsC : cA.1.levelParams = p.cvT.levelParams := hfam.lpsA cA (List.mem_of_getElem? hget)
  obtain ⟨crest, hopP, hopX⟩ := hD2.opens
  have hrel0 : ExprShiftRel p.nP cA.1.type cA.1.type := exprShiftRel_of_not_hasFvar p.nP hfvC
  obtain ⟨crest', huInst, hrelCrest⟩ :=
    uInstPisWith_phs_of_openPisAtFvars p.nP p.nP 0 (by omega) hrel0 hopP
  let sub := uNestCanonSub [p.cvT.name] (cA.1.levelParams.map .param) p.nP
  let A := uReplaceApps sub 0 p.nP crest'
  have hcanon : uNestCanonCrest [p.cvT.name] (cA.1.levelParams.map .param) p.nP cA.1.type = some A := by
    simp only [uNestCanonCrest, uNestPhs, Option.map_eq_some_iff, A, sub]
    exact ⟨crest', by simpa using huInst, rfl⟩
  have hFOkJ : Ix.Kernel.nativeOpenedOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx cA.1.type
      cA.2 (ksF j) = true := by
    unfold Ix.Kernel.nativeFieldsOk at hFOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hFOk
    have h1 := hFOk.2 j hj
    rw [hget, hfam.ks j hj] at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.2
  obtain ⟨fvsP_e, crest_e, xFvs_e, xrest_e, hopP_e, hopX_e, hOpEnv⟩ := fixOpened_of hFOkJ
  obtain ⟨hfvsP_eq, hcr_eq⟩ := Prod.mk.inj (Option.some.inj (hopP.symm.trans hopP_e))
  subst hfvsP_eq; subst hcr_eq
  obtain ⟨hxFvs_eq, hxrest_eq⟩ := Prod.mk.inj (Option.some.inj (hopX.symm.trans hopX_e))
  subst hxFvs_eq; subst hxrest_eq
  obtain ⟨_, _, fvsP_c, crest_c, _, _, xFvs_c, idxArgs_c, hopP_c, _, _, hopX_c, _⟩ := hCtor
  obtain ⟨hfvsPc, hcrPc⟩ := Prod.mk.inj (Option.some.inj (hopP.symm.trans hopP_c))
  subst hfvsPc; subst hcrPc
  obtain ⟨hxFvsPc, hxrestEq⟩ := Prod.mk.inj (Option.some.inj (hopX.symm.trans hopX_c))
  subst hxFvsPc
  have hCrestWalk : ∀ (m i : Nat) (cur₁ cur₂ : Expr md) (xFvsRest : List (Expr md)),
      cA.2 - i = m → i ≤ cA.2 →
      FVarsLt (p.nP + i) cur₁ →
      ExprShiftRel p.nP cur₁ cur₂ →
      openPisAtFvars m cur₁ (p.nP + i) = some (xFvsRest, xrestF j) →
      xFvsRest = (xFvsF j).drop i →
      uNestOcc [p.cvT.name] 0 0 (uReplaceApps sub 0 p.nP cur₂) = false ∧
      ∀ ψ : LevelParam → Nat, ∃ ab : List (Nat × Nat × AnnotTerm),
        ab.length = m ∧
        ab.map (·.2.2) =
          nativeHoleFieldsGo (rsOf (ksF j)) (tssF j ψ) (eissF j ψ)
            ((((dsF j ψ).drop p.nP).map (·.2.2)).drop i) i ∧
        denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i) (uReplaceApps sub 0 p.nP cur₂) =
          some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (m + i))
            ((esF j ψ).map (·.liftN 1 cA.2)))) := by
    intro m
    induction m with
    | zero =>
      intro i cur₁ cur₂ xFvsRest hm hle hltCur hrel hop _
      have hiEq : i = cA.2 := by omega
      subst hiEq
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨_, rfl⟩ := hop
      have hfnR : (xrestF j).getAppFn = .const p.cvT.name (cA.1.levelParams.map .param) := by
        rw [hxrestEq, hlpsC, Expr.getAppFn_mkAppN]; rfl
      have hpfR : (xrestF j).getAppArgs.take p.nP = fvsPF j := by
        rw [hxrestEq, Expr.getAppArgs_mkAppN]
        simp only [Expr.getAppArgs, List.nil_append]
        simp [hD2.pLen]
      obtain ⟨idxArgs₂, hfaIdx, hrepR, hoccR⟩ :=
        uReplaceApps_mkAppN_recApp (us := cA.1.levelParams.map .param) hTfresh hrel hfnR hpfR
          hD2.pLen hD2.pIdx hOpEnv.residRes
      refine ⟨hoccR, fun ψ => ?_⟩
      have hdropNil : ((((dsF j ψ).drop p.nP).map (·.2.2)).drop cA.2) = [] := by
        rw [List.drop_eq_nil_iff]; simp [hD2.len ψ]
      refine ⟨[], rfl, by rw [hdropNil]; rfl, ?_⟩
      rw [hrepR]
      have hfvar : denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + cA.2)
          (.fvar p.nP (.sort .zero)) = some (.bvar (0 + cA.2)) := by
        rw [denoteMeta]; congr 2; omega
      have hsp₂ : DenoteMetaSpine mp₂.base2.acval env₂ ψ (p.nP + 1 + cA.2) idxArgs₂
          ((esF j ψ).map (·.liftN 1 cA.2)) := by
        have h1 := denoteMetaSpine_of_exprShiftRel mp₂.base2.acval_closed (nP := p.nP)
          (d := p.nP + cA.2) (by omega)
          (fun a ha => hltCur.getAppArgs a (List.mem_of_mem_drop ha))
          hfaIdx (by rw [← hD2.idxEq]; exact hD2.idxRead ψ)
        simpa only [show p.nP + cA.2 + 1 = p.nP + 1 + cA.2 by omega,
          show p.nP + cA.2 - p.nP = cA.2 by omega] using h1
      simpa [mkPisAV] using denoteMeta_mkAppN_of_spine hfvar hsp₂
    | succ m ih =>
      intro i cur₁ cur₂ xFvsRest hm hle hltCur hrel hop hdropEq
      cases hrel with
      | @forallE t₁ t₂ b₁ b₂ bm ht hb =>
        simp only [openPisAtFvars] at hop
        split at hop
        · next fvs' o' hop' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hop
          obtain ⟨hxCons, rfl⟩ := hop
          have hiLt : i < cA.2 := by omega
          have hgetX : (xFvsF j)[i]? = some (.fvar (p.nP + i) t₁) := by
            have h0 := congrArg (·[0]?) (hxCons.trans hdropEq)
            simpa [List.getElem?_drop] using h0.symm
          have hdropNext : fvs' = (xFvsF j).drop (i + 1) := by
            have h1 := congrArg List.tail (hxCons.trans hdropEq)
            simpa [List.tail_drop] using h1
          have hfvStep : ExprShiftRel p.nP (.fvar (p.nP + i) t₁) (.fvar (p.nP + 1 + i) (.sort .zero)) := by
            have := ExprShiftRel.fvar (md := md) (nP := p.nP) (p.nP + i) t₁ (.sort .zero)
            rw [if_neg (by omega), show p.nP + i + 1 = p.nP + 1 + i by omega] at this
            exact this
          have hrelNext := hb.instantiate1 hfvStep 0
          have hltNext : FVarsLt (p.nP + (i + 1)) (b₁.instantiate1 (.fvar (p.nP + i) t₁)) :=
            (hltCur.2.mono (by omega)).instantiate1 (v := .fvar (p.nP + i) t₁)
              (by show p.nP + i < p.nP + (i + 1); omega) 0
          obtain ⟨hoccRest, hdenRest⟩ :=
            ih (i + 1) _ _ fvs' (by omega) (by omega) hltNext hrelNext
              (by rwa [show p.nP + i + 1 = p.nP + (i + 1) by omega] at hop') hdropNext
          have hdomRes : uNestOcc [p.cvT.name] 0 0 (uReplaceApps sub 0 p.nP t₂) = false ∧
              ∀ ψ : LevelParam → Nat,
                denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i) (uReplaceApps sub 0 p.nP t₂) =
                  some (nativeHoleField (rsOf (ksF j)) (tssF j ψ) (eissF j ψ)
                    ((((dsF j ψ).drop p.nP).map (·.2.2)).getD i default) i) := by
            rcases hOpEnv.kinds i hiLt with hord | hrec | hrefl
            · have hresDom := hOpEnv.ord i _ hgetX hord
              obtain ⟨hrepD, hoccD⟩ :=
                uReplaceApps_id_and_occ_false (us := cA.1.levelParams.map .param) hTfresh ht hresDom
              have hrsF : (rsOf (ksF j)).getD i false = false := by
                unfold rsOf
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_eq_getElem (by rw [hD2.ksLen]; exact hiLt)]
                simp only [Option.map_some, Option.getD_some]
                have : (ksF j)[i]'(by rw [hD2.ksLen]; exact hiLt) = .ordinary := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hD2.ksLen]; exact hiLt)] using hord
                rw [this]; rfl
              refine ⟨by rw [hrepD]; exact hoccD, fun ψ => ?_⟩
              rw [hrepD]
              have hdm := hD2.domRead ψ i _ hgetX
              have hdenD := denoteMeta_of_exprShiftRel mp₂.base2.acval_closed p.nP ht
                (d := p.nP + i) (by omega) hltCur.1 hdm
              rw [show p.nP + i + 1 = p.nP + 1 + i by omega,
                  show p.nP + i - p.nP = i by omega] at hdenD
              unfold nativeHoleField
              rw [if_neg (by rw [hrsF]; exact Bool.false_ne_true)]
              have hgetDs : (((dsF j ψ).drop p.nP).map (·.2.2)).getD i default =
                  ((dsF j ψ).getD (p.nP + i) default).2.2 := by
                rw [drop_map_getD (hD2.len ψ) hiLt]
              rw [hgetDs]
              exact hdenD
            · obtain ⟨hfnD, hpfD, _, hresD, _, _⟩ := hOpEnv.recF i _ hgetX hrec
              simp only [Expr.fvarTypeD] at hfnD hpfD hresD
              obtain ⟨idxD₂, hfaD, hrepD, hoccD⟩ :=
                uReplaceApps_mkAppN_recApp (us := cA.1.levelParams.map .param) hTfresh ht
                  (by simpa [hlpsC] using hfnD) hpfD hD2.pLen hD2.pIdx hresD
              have hrsT : (rsOf (ksF j)).getD i false = true := by
                unfold rsOf
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_eq_getElem (by rw [hD2.ksLen]; exact hiLt)]
                simp only [Option.map_some, Option.getD_some]
                have : (ksF j)[i]'(by rw [hD2.ksLen]; exact hiLt) = .recursive := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hD2.ksLen]; exact hiLt)] using hrec
                rw [this]; rfl
              refine ⟨hoccD, fun ψ => ?_⟩
              rw [hrepD]
              unfold nativeHoleField
              rw [if_pos hrsT, hD2.tssNone ψ i (by rw [hrec]; intro h; cases h)]
              dsimp only
              rw [liftTele1_nil, List.length_nil, Nat.add_zero]
              have hfvar : denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i)
                  (.fvar p.nP (.sort .zero)) = some (.bvar i) := by
                rw [denoteMeta]; congr 2; omega
              have hspD := denoteMetaSpine_of_exprShiftRel mp₂.base2.acval_closed (nP := p.nP)
                (d := p.nP + i) (by omega)
                (fun a ha => hltCur.1.getAppArgs a (List.mem_of_mem_drop ha))
                hfaD (hD2.eisRead ψ i _ hgetX hrec)
              rw [show p.nP + i + 1 = p.nP + 1 + i by omega,
                  show p.nP + i - p.nP = i by omega] at hspD
              simpa [mkPisAV] using denoteMeta_mkAppN_of_spine hfvar hspD
            · obtain ⟨afvsE, bodyE, hopAE, _, hresA, hfnB, hpfB, _, hresB, _, _⟩ :=
                hOpEnv.reflF i _ hgetX hrefl
              simp only [Expr.fvarTypeD] at hopAE hresA hfnB hpfB hresB
              have hrsT : (rsOf (ksF j)).getD i false = true := by
                unfold rsOf
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_eq_getElem (by rw [hD2.ksLen]; exact hiLt)]
                simp only [Option.map_some, Option.getD_some]
                have : (ksF j)[i]'(by rw [hD2.ksLen]; exact hiLt) = .reflexive := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hD2.ksLen]; exact hiLt)] using hrefl
                rw [this]; rfl
              have hReflWalk : ∀ (r k : Nat) (e₁ e₂ : Expr md) (afvsRest : List (Expr md)),
                  afvsE.length - k = r → k ≤ afvsE.length →
                  FVarsLt (p.nP + i + k) e₁ →
                  ExprShiftRel p.nP e₁ e₂ →
                  openPisAtFvars r e₁ (p.nP + i + k) = some (afvsRest, bodyE) →
                  afvsRest = afvsE.drop k →
                  (∀ ψ : LevelParam → Nat,
                    denoteMeta mp₂.base2.acval env₂ ψ (p.nP + i + k) e₁ =
                      some (mkPisAV (((tssF j ψ).getD i []).drop k)
                        (AnnotTerm.mkAppN (mp₂.base2.acval p.cvT.name ψ)
                          (paramBvarsAt p.nP (p.nP + i + ((tssF j ψ).getD i []).length) ++
                            (eissF j ψ).getD i [])))) →
                  uNestOcc [p.cvT.name] 0 0 (uReplaceApps sub 0 p.nP e₂) = false ∧
                  ∀ ψ : LevelParam → Nat,
                    denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i + k) (uReplaceApps sub 0 p.nP e₂) =
                      some (mkPisAV (liftTele1 (i + k) (((tssF j ψ).getD i []).drop k))
                        (AnnotTerm.mkAppN (.bvar (i + afvsE.length))
                          (((eissF j ψ).getD i []).map (·.liftN 1 (i + afvsE.length))))) := by
                intro r
                induction r with
                | zero =>
                  intro k e₁ e₂ _ hr hle hltE hrB hopB _ _
                  have hkEq : k = afvsE.length := by omega
                  subst hkEq
                  simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hopB
                  obtain ⟨_, rfl⟩ := hopB
                  obtain ⟨idxB₂, hfaB, hrepB, hoccB⟩ :=
                    uReplaceApps_mkAppN_recApp (us := cA.1.levelParams.map .param) hTfresh hrB
                      (by simpa [hlpsC] using hfnB) hpfB hD2.pLen hD2.pIdx hresB
                  refine ⟨hoccB, fun ψ => ?_⟩
                  obtain ⟨afvsψ, bodyψ, hopψ, hlenψ, _, hspψ⟩ := hD2.reflOpen ψ i _ hgetX hrefl
                  simp only [Expr.fvarTypeD] at hopψ hlenψ
                  have hlenA : afvsE.length = ((tssF j ψ).getD i []).length := by
                    rw [openPisAtFvars_length hopAE, ← hlenψ]
                  rw [hlenψ] at hopψ
                  obtain ⟨_, hbodyψEq⟩ := Prod.mk.inj (Option.some.inj (hopAE.symm.trans hopψ))
                  subst hbodyψEq
                  rw [List.drop_eq_nil_of_le (by omega), liftTele1_nil, hrepB]
                  have hfvar : denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i + afvsE.length)
                      (.fvar p.nP (.sort .zero)) = some (.bvar (i + afvsE.length)) := by
                    rw [denoteMeta]; congr 2; omega
                  have hspB := denoteMetaSpine_of_exprShiftRel mp₂.base2.acval_closed (nP := p.nP)
                    (d := p.nP + i + afvsE.length) (by omega)
                    (fun a ha => hltE.getAppArgs a (List.mem_of_mem_drop ha))
                    hfaB (by rwa [← hlenA] at hspψ)
                  rw [show p.nP + i + afvsE.length + 1 = p.nP + 1 + i + afvsE.length by omega,
                      show p.nP + i + afvsE.length - p.nP = i + afvsE.length by omega] at hspB
                  simpa [mkPisAV] using denoteMeta_mkAppN_of_spine hfvar hspB
                | succ r ihr =>
                  intro k e₁ e₂ afvsRest hr hle hltE hrB hopB hdropA hdmE
                  cases hrB with
                  | @forallE t₁' t₂' b₁' b₂' bm' ht' hb' =>
                    simp only [openPisAtFvars] at hopB
                    split at hopB
                    · next afvs' b' hopB' =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hopB
                      obtain ⟨haCons, rfl⟩ := hopB
                      have hkLt : k < afvsE.length := by omega
                      have hgetA : afvsE[k]? = some (.fvar (p.nP + i + k) t₁') := by
                        have h0 := congrArg (·[0]?) (haCons.trans hdropA)
                        simpa [List.getElem?_drop] using h0.symm
                      have hdropA' : afvs' = afvsE.drop (k + 1) := by
                        have h1 := congrArg List.tail (haCons.trans hdropA)
                        simpa [List.tail_drop] using h1
                      have hresAk := hresA _ (List.mem_of_getElem? hgetA)
                      obtain ⟨hrepAk, hoccAk⟩ :=
                        uReplaceApps_id_and_occ_false (us := cA.1.levelParams.map .param)
                          hTfresh ht' hresAk
                      have hfvA : ExprShiftRel p.nP (.fvar (p.nP + i + k) t₁')
                          (.fvar (p.nP + 1 + i + k) (.sort .zero)) := by
                        have := ExprShiftRel.fvar (md := md) (nP := p.nP) (p.nP + i + k) t₁' (.sort .zero)
                        rw [if_neg (by omega), show p.nP + i + k + 1 = p.nP + 1 + i + k by omega] at this
                        exact this
                      have hstepDen : ∀ ψ : LevelParam → Nat,
                          (0, pwBit ψ bm'.pw) =
                            ((((tssF j ψ).getD i []).getD k default).1,
                             (((tssF j ψ).getD i []).getD k default).2.1) ∧
                          denoteMeta mp₂.base2.acval env₂ ψ (p.nP + i + (k + 1))
                            (b₁'.instantiate1 (.fvar (p.nP + i + k) t₁')) =
                            some (mkPisAV (((tssF j ψ).getD i []).drop (k + 1))
                              (AnnotTerm.mkAppN (mp₂.base2.acval p.cvT.name ψ)
                                (paramBvarsAt p.nP (p.nP + i + ((tssF j ψ).getD i []).length) ++
                                  (eissF j ψ).getD i []))) := by
                        intro ψ
                        obtain ⟨_, _, _, hlenψ, _, _⟩ := hD2.reflOpen ψ i _ hgetX hrefl
                        simp only [Expr.fvarTypeD] at hlenψ
                        have hlenA : afvsE.length = ((tssF j ψ).getD i []).length := by
                          rw [openPisAtFvars_length hopAE, ← hlenψ]
                        have hdropT : ((tssF j ψ).getD i []).drop k =
                            ((tssF j ψ).getD i []).getD k default :: ((tssF j ψ).getD i []).drop (k + 1) := by
                          let tl := (tssF j ψ).getD i []
                          have htlLen : tl.length = afvsE.length := hlenA.symm
                          show tl.drop k = tl.getD k default :: tl.drop (k + 1)
                          rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by omega)]; rfl
                        have hdm := hdmE ψ
                        rw [hdropT, mkPisAV] at hdm
                        obtain ⟨ta', ba', _, hba', hpiEq⟩ := denoteMeta_forallE_inv hdm
                        injection hpiEq with hu' hv' hdom' hbaEq
                        refine ⟨Prod.ext hu'.symm hv'.symm, ?_⟩
                        rw [show p.nP + i + (k + 1) = p.nP + i + k + 1 by omega, hba', hbaEq]
                      have hltB' : FVarsLt (p.nP + i + (k + 1))
                          (b₁'.instantiate1 (.fvar (p.nP + i + k) t₁')) :=
                        (hltE.2.mono (by omega)).instantiate1 (v := .fvar (p.nP + i + k) t₁')
                          (by show p.nP + i + k < p.nP + i + (k + 1); omega) 0
                      obtain ⟨hoccB', hdenB'⟩ :=
                        ihr (k + 1) _ _ afvs' (by omega) (by omega) hltB' (hb'.instantiate1 hfvA 0)
                          (by rwa [show p.nP + i + k + 1 = p.nP + i + (k + 1) by omega] at hopB')
                          hdropA' (fun ψ => (hstepDen ψ).2)
                      have hrepInst : uReplaceApps sub 0 p.nP (b₂'.instantiate1 (.fvar (p.nP + 1 + i + k) (.sort .zero))) =
                          (uReplaceApps sub 0 p.nP b₂').instantiate1 (.fvar (p.nP + 1 + i + k) (.sort .zero)) :=
                        uReplaceApps_instantiate1_ge uNestCanonSub_closed (by omega) _ 0
                      refine ⟨?_, fun ψ => ?_⟩
                      · rw [uReplaceApps, uNestOcc, show uReplaceApps sub 0 p.nP t₂' = t₂' from hrepAk,
                          hoccAk, Bool.false_or]
                        rw [← uNestOcc_instantiate1_zero [p.cvT.name] (d := p.nP + 1 + i + k)
                          (ty := .sort .zero) _ 0, ← hrepInst]
                        exact hoccB'
                      · obtain ⟨afvsψ, bodyψ, hopψ, hlenψ, hdomsψ, _⟩ := hD2.reflOpen ψ i _ hgetX hrefl
                        simp only [Expr.fvarTypeD] at hopψ hlenψ
                        have hlenA : afvsE.length = ((tssF j ψ).getD i []).length := by
                          rw [openPisAtFvars_length hopAE, ← hlenψ]
                        rw [hlenψ] at hopψ
                        obtain ⟨hafvsEq, _⟩ := Prod.mk.inj (Option.some.inj (hopAE.symm.trans hopψ))
                        subst hafvsEq
                        have hdenDom : denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i + k) t₂' =
                            some ((((tssF j ψ).getD i []).getD k default).2.2.liftN 1 (i + k)) := by
                          have h1 := denoteMeta_of_exprShiftRel mp₂.base2.acval_closed p.nP ht'
                            (d := p.nP + i + k) (by omega) hltE.1 (hdomsψ k _ hgetA)
                          simpa only [show p.nP + i + k + 1 = p.nP + 1 + i + k by omega,
                            show p.nP + i + k - p.nP = i + k by omega] using h1
                        have hdropT : ((tssF j ψ).getD i []).drop k =
                            ((tssF j ψ).getD i []).getD k default :: ((tssF j ψ).getD i []).drop (k + 1) := by
                          let tl := (tssF j ψ).getD i []
                          have htlLen : tl.length = afvsE.length := hlenA.symm
                          show tl.drop k = tl.getD k default :: tl.drop (k + 1)
                          rw [List.drop_eq_getElem_cons (by omega), List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by omega)]; rfl
                        obtain ⟨hu', hv'⟩ := Prod.mk.inj (hstepDen ψ).1
                        rw [hdropT, liftTele1_cons, mkPisAV, uReplaceApps,
                          show uReplaceApps sub 0 p.nP t₂' = t₂' from hrepAk, denoteMeta, hdenDom]
                        have hdenB'' : denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i + k + 1)
                            ((uReplaceApps sub 0 p.nP b₂').instantiate1 (.fvar (p.nP + 1 + i + k) t₂')) =
                            some (mkPisAV (liftTele1 (i + (k + 1)) (((tssF j ψ).getD i []).drop (k + 1)))
                              (AnnotTerm.mkAppN (.bvar (i + afvsE.length))
                                (((eissF j ψ).getD i []).map (·.liftN 1 (i + afvsE.length))))) := by
                          rw [denoteMeta_eq_of_exprEqFvarTyNB (p.nP + 1 + i + k + 1)
                            ((ExprEqFvarTyNB.refl _).instantiate1 (ExprEqFvarTyNB.fvar _ _ _) 0),
                            ← hrepInst]
                          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdenB' ψ
                        rw [hdenB'']
                        dsimp only [bind, Option.bind]
                        rw [hu', hv', show i + k + 1 = i + (k + 1) by omega]
                    · exact nomatch hopB
                  | _ => simp [openPisAtFvars] at hopB
              obtain ⟨hoccR, hdenR⟩ := hReflWalk afvsE.length 0 t₁ t₂ afvsE (Nat.sub_zero _)
                (Nat.zero_le _) (by simpa using hltCur.1) ht
                (by rw [openPisAtFvars_length hopAE]; exact hopAE) rfl
                (fun ψ => by
                  have hdm := hD2.domRead ψ i _ hgetX
                  simp only [Expr.fvarTypeD] at hdm
                  rw [hD2.reflEntry ψ i hrefl hiLt] at hdm
                  simpa only [Nat.add_zero, List.drop_zero] using hdm)
              refine ⟨hoccR, fun ψ => ?_⟩
              obtain ⟨afvsψ, _, hopψ, hlenψ, _, _⟩ := hD2.reflOpen ψ i _ hgetX hrefl
              simp only [Expr.fvarTypeD] at hlenψ
              have hlenA : afvsE.length = ((tssF j ψ).getD i []).length := by
                rw [openPisAtFvars_length hopAE, ← hlenψ]
              unfold nativeHoleField
              rw [if_pos hrsT]
              simpa only [Nat.add_zero, List.drop_zero, hlenA] using hdenR ψ
          have hrepInst : uReplaceApps sub 0 p.nP (b₂.instantiate1 (.fvar (p.nP + 1 + i) (.sort .zero))) =
              (uReplaceApps sub 0 p.nP b₂).instantiate1 (.fvar (p.nP + 1 + i) (.sort .zero)) :=
            uReplaceApps_instantiate1_ge uNestCanonSub_closed (by omega) _ 0
          refine ⟨?_, fun ψ => ?_⟩
          · simp only [uReplaceApps, uNestOcc, hdomRes.1, Bool.false_or]
            rw [← uNestOcc_instantiate1_zero [p.cvT.name] (d := p.nP + 1 + i)
              (ty := .sort .zero) _ 0, ← hrepInst]
            exact hoccRest
          · obtain ⟨abRest, hlenRest, hmapRest, hdenRest'⟩ := hdenRest ψ
            have hdropDs : (((dsF j ψ).drop p.nP).map (·.2.2)).drop i =
                (((dsF j ψ).drop p.nP).map (·.2.2)).getD i default ::
                  (((dsF j ψ).drop p.nP).map (·.2.2)).drop (i + 1) := by
              rw [List.drop_eq_getElem_cons (by simp [hD2.len ψ]; exact hiLt),
                List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [hD2.len ψ]; exact hiLt)]; rfl
            let dHead := (0, pwBit ψ bm.pw,
              nativeHoleField (rsOf (ksF j)) (tssF j ψ) (eissF j ψ)
                ((((dsF j ψ).drop p.nP).map (·.2.2)).getD i default) i)
            refine ⟨dHead :: abRest, by simp [hlenRest], ?_, ?_⟩
            · rw [hdropDs, nativeHoleFieldsGo, List.map_cons, hmapRest]
            · rw [uReplaceApps, denoteMeta, hdomRes.2 ψ]
              have hdenB'' : denoteMeta mp₂.base2.acval env₂ ψ (p.nP + 1 + i + 1)
                  ((uReplaceApps sub 0 p.nP b₂).instantiate1 (.fvar (p.nP + 1 + i) (uReplaceApps sub 0 p.nP t₂))) =
                  some (mkPisAV abRest (AnnotTerm.mkAppN (.bvar ((m + 1) + i))
                    ((esF j ψ).map (·.liftN 1 cA.2)))) := by
                rw [denoteMeta_eq_of_exprEqFvarTyNB (p.nP + 1 + i + 1)
                  ((ExprEqFvarTyNB.refl _).instantiate1 (ExprEqFvarTyNB.fvar _ _ _) 0),
                  ← hrepInst]
                simpa only [show p.nP + 1 + (i + 1) = p.nP + 1 + i + 1 by omega,
                  show m + (i + 1) = (m + 1) + i by omega] using hdenRest'
              rw [hdenB'']; rfl
        · exact nomatch hop
      | _ => simp [openPisAtFvars] at hop
  have hltCrest : FVarsLt (p.nP + 0) crest := by
    have h1 := fvarsLt_openPisAtFvars p.nP 0 (fvarsLt_of_not_hasFvar 0 hfvC) hopP
    simpa using h1
  obtain ⟨hoccA, hdenA⟩ := hCrestWalk cA.2 0 crest crest' (xFvsF j) (Nat.sub_zero _)
    (Nat.zero_le _) hltCrest hrelCrest hopX rfl
  refine ⟨cA.1, p.nP, cA.2, by
    simp only [nativeLfpDatum, List.getD_eq_getElem?_getD, hget]; exact hfC₂ j cA hget,
    hfvC, ?_, ?_, A, hcanon, hoccA, fun ψ => ?_⟩
  · intro mm hmm
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨cvS, caps, hfT₂, hfam.lpsS.trans hlpsC.symm⟩
  · intro ψ dsC bodyC hden₂ hle ρ hρp
    have hmkEq : mkPisAV dsC bodyC =
        mkPisAV (dsF j ψ) (ctorBodyAVI mp₂.base2 p.cvT.name p.nP cA.2 ψ (esF j ψ)) :=
      Option.some.inj (hden₂.symm.trans (hD2.read ψ))
    have htakeEq : dsC.take p.nP = (dsF j ψ).take p.nP := by
      have hst1 := stripPisAV_mkPisAV (dsC.take p.nP) (mkPisAV (dsC.drop p.nP) bodyC)
      have hst2 := stripPisAV_mkPisAV ((dsF j ψ).take p.nP)
        (mkPisAV ((dsF j ψ).drop p.nP) (ctorBodyAVI mp₂.base2 p.cvT.name p.nP cA.2 ψ (esF j ψ)))
      rw [← mkPisAV_append, List.take_append_drop, List.length_take_of_le hle] at hst1
      rw [← mkPisAV_append, List.take_append_drop,
        List.length_take_of_le (by rw [hD2.len ψ]; omega)] at hst2
      rw [hmkEq, hst2] at hst1
      exact (Prod.mk.inj (Option.some.inj hst1)).1.symm
    rw [htakeEq]
    exact (hfam.paramsIff j cA hget ψ ρ).mp hρp
  · obtain ⟨ab, habLen, habMap, hdenAψ⟩ := hdenA ψ
    let Ty₀ : AnnotTerm :=
      match uInstPisWith (uNestPhs p.nP) cvS.type with
      | some ty => (denoteMeta mp₂.base2.acval env₂ ψ p.nP ty).getD
          (mkPisAV ((ppsAll ψ).drop p.nP) (.sort (D.w ψ)))
      | none => mkPisAV ((ppsAll ψ).drop p.nP) (.sort (D.w ψ))
    have hTy₀Read : ∀ ty, uInstPisWith (uNestPhs p.nP) cvS.type = some ty →
        denoteMeta mp₂.base2.acval env₂ ψ p.nP ty = some Ty₀ := by
      intro ty hty
      obtain ⟨cvS', caps', hf', hRψ⟩ := hrd 0 Nat.one_pos
      change env₂.find? p.cvT.name = some (.indInfo cvS' caps') at hf'
      rw [hfT₂] at hf'
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf')
      obtain ⟨taS, _, hdenS, _, _, _, _⟩ := hRψ ψ
      obtain ⟨_, bodyS, _, _, hdenTy⟩ :=
        denoteMeta_uInstPisWith_phs_exists_nb p.nP 0 hdenS (by simpa [uNestPhs] using hty)
      simp only [Nat.zero_add] at hdenTy
      simp only [Ty₀, hty, hdenTy, Option.getD_some]
    have hTy₀Interp : ∀ (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
        interp V ρp Ty₀ = interp V ρp (mkPisAV ((ppsAll ψ).drop p.nP) (.sort (D.w ψ))) := by
      intro ρp hρp
      cases hty : uInstPisWith (uNestPhs p.nP) cvS.type with
      | none => simp [Ty₀, hty]
      | some ty =>
        obtain ⟨taS, hdenS, hEqS⟩ := hFormerReadS ψ
        obtain ⟨pdsS, bodyS, hpdsLen, htaEq, hdenTy⟩ :=
          denoteMeta_uInstPisWith_phs_exists_nb p.nP 0 hdenS (by simpa [uNestPhs] using hty)
        simp only [Nat.zero_add] at hdenTy
        simp only [Ty₀, hty, hdenTy, Option.getD_some]
        let as := Semantics.frameIdx p.nP ρp
        let ρ₀ := shiftE p.nP 0 ρp
        have hcons : consList as ρ₀ = ρp := consList_frameIdx p.nP ρp
        have hspP : SpineFit ρ₀ (((ppsAll ψ).take p.nP).map (·.2.2)) as := by
          have h1 := spineFit_frameIdx_of_sat hρp
          have hl : (D.params ψ).length = p.nP := by
            simp [D, nativeLfpDatum, hfam.former.len ψ]
          rw [hl] at h1
          exact h1
        have hpiEq : interp V ρ₀ (mkPisAV pdsS bodyS) =
            interp V ρ₀ (mkPisAV ((ppsAll ψ).take p.nP ++ (ppsAll ψ).drop p.nP) (.sort (D.w ψ))) := by
          rw [List.take_append_drop, ← htaEq, hEqS ρ₀]; rfl
        have hinv := mkPisAV_eq_mkPisAV_sort_inv_nb (by simp [hpdsLen, hfam.former.len ψ])
          (fun d hd => by rw [List.take_append_drop] at hd; exact hfam.former.bits ψ d hd)
          hpiEq as hspP
        simpa only [hcons] using hinv
    refine ⟨by simp [nativeLfpDatum, hfam.former.len ψ],
      by simp [nativeLfpDatum, nativeHoleFieldsGo_length, hD2.len ψ],
      ab, [Ty₀], ?_, habLen, rfl, ?_, ?_⟩
    · simpa only [D, nativeLfpDatum, List.getD_eq_getElem?_getD, hget, Option.getD_some,
        Nat.add_zero, Nat.sub_self, A] using hdenAψ
    · intro mm hmm
      obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
      refine ⟨cvS, caps, hfT₂, by simpa using hTy₀Read, fun ρp X hρp hX => ?_⟩
      simp only [List.range_zero, List.map_nil, consList_nil, List.getD_cons_zero]
      rw [hTy₀Interp ρp hρp]
      have hX0 : X 0 ∈ˢ piR (D.w ψ + 1) (idxSet (uAV ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)))
          (fun _ => (univ (D.w ψ) : V)) := by
        have h1 := hX 0 Nat.one_pos
        rwa [← lfpFamSpace_eq, lfpFamSpace_eq] at h1
      exact holeFam_mem_mkPisAV_sort
        (fun d hd => hfam.former.bits ψ d (List.mem_of_mem_drop hd))
        (fun vs hvs => app_mem_piR_pos (Nat.succ_ne_zero _) hX0 (tupW_mem hvs))
    · have hmapEq : ab.map (·.2.2) = D.fields ψ 0 j := by
        simpa [D, nativeLfpDatum] using habMap
      rw [hmapEq]
      exact FieldsEqOn.refl _ _

/-- **Native block install step on `EnvModelNU`** (exact drop-in for `EnvModelN.nativeCore`
with the alias-former guard `halias`): runs `declNativeCoreJ`, transports existing `lfpBlocks`,
builds the 1-member `LfpDatum` directly over the real constructor fields (via `fixChainFactsJ`
at the 1-cons former model `mp₁`), proves `LfpClause`, `LfpStored`, `LfpReads`, `LfpCtorReads`,
and `LfpOwn`, registers `D` via `addLfpEx`, and registers `fam` in the `NativeFam` registry. -/
theorem EnvModelNU.nativeCore (V : Type w) [SetTheory V]
    {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nPd : Nat} {p₀ : NativeParts md}
    {R : NativeFam md → Prop} (h : EnvModelNU V μ env R)
    (hdp : Ix.Kernel.nativeParts? nPd block = some p₀)
    {isRec : Bool} {cvS cvTa : ConstantVal md} {caps : IndCaps md} {p₁ : InductiveShape md}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr md)} {trest : Expr md} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ rulesJ env p₀.toInductiveShape (fun p₁ => Ix.Kernel.nativeCapsAt p₁ isRec)
      ⟨.indInfo cvS caps :: env.consts⟩ cvTa p₁)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩
      ⟨.indInfo cvS caps :: env.consts⟩
      p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large cvTa p.ctors ctorsA
      sortss)
    (hK : Ix.Kernel.classifyFixKinds (m := Ix.Kernel.CheckM md) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : Ix.Kernel.nativeCaps p = Ix.Kernel.nativeCapsAt p₁ isRec)
    (hopT2 : Ix.Kernel.openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩ true false p.resSort p.nP
      (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA
      p.kinds = true)
    (hFR : FormerReadJ ⟨.indInfo cvS caps :: env.consts⟩ p cvTa ctorsA)
    (htail :
      (∃ (cvRa : ConstantVal md) (rhss : List (Expr md)),
        (p.large = true →
          (∀ φ : LevelParam → Nat, Level.eval φ p.resSort ≠ 0) ∨ p.ctors.length < 2) ∧
        NativeRecJ rulesJ (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩)
          p cvTa ctorsA cvRa rhss ∧
        Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
          ⟨.recInfo cvRa p.majorIdx p.rulePrefix
            (Ix.Kernel.sumRules
              (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).find?
              cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss)
            :: (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).consts⟩
          = .ok env₂) ∨
      Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
        (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) = .ok env₂)
    (halias : AliasFormerGuard p.nP p.nIdx p.resSort cvS cvTa) :
    EnvModelNU V μ env₂ (fun f => R f ∨ f = ⟨p, cvS, cvTa, ctorsA⟩) := by
  refine EnvModelNU.stepReg V h fun u hT hE => ?_
  -- 1. Run `declNativeCoreJ` to get `mp₂`, `ModelExt u.mp mp₂`, `EtaFamiliesClosed env₂`, `EnvExt env env₂`, `NativeFamOk mp₂`
  obtain ⟨mp₂, hcore⟩ := declNativeCoreJ judgeFrames_rulesJ (fun m => judgeSound_rulesJ_of m)
    judgeInv_rulesJ (fun m φ => sortClaim_rulesJ_of m φ) u.mp hE hdp hnd₀ hInd hp hCtors hK hcaps
    hopT2 hsorts hFOk hFR htail
  obtain ⟨hmext, hfamOk'⟩ := hcore hT
  have hfamOk : NativeFamOk mp₂ ⟨p, cvS, cvTa, ctorsA⟩ := hfamOk' cvS caps rfl
  have hE₂ : EtaFamiliesClosed env₂ := by
    rcases htail with ⟨cvRa, rhss, hwl, hRec, hTbl⟩ | hTbl
    · exact declNativeRunJ_etaClosed hE ⟨hnd₀, isRec, _, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa,
        rhss, tfvs, trest, isorts, hInd, hp, hCtors, hK, hcaps, hwl, hopT2, hsorts, hFOk, hRec,
        hTbl, hFR⟩
    · exact declNativeNoRecRunJ_etaClosed hE ⟨hnd₀, isRec, _, cvTa, p₁, p, ctorsA, sortss, kinds,
        tfvs, trest, isorts, hInd, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl, hFR⟩
  have hext : EnvExt env env₂ := by
    rcases htail with ⟨cvRa, rhss, hwl, hRec, hTbl⟩ | hTbl
    · exact declNativeRunJ_envExt ⟨hnd₀, isRec, _, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa,
        rhss, tfvs, trest, isorts, hInd, hp, hCtors, hK, hcaps, hwl, hopT2, hsorts, hFOk, hRec,
        hTbl, hFR⟩
    · exact declNativeNoRecRunJ_envExt ⟨hnd₀, isRec, _, cvTa, p₁, p, ctorsA, sortss, kinds,
        tfvs, trest, isorts, hInd, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl, hFR⟩
  -- 2. Unpack `hInd` and `hfamOk`
  obtain ⟨cvTa₀, s, bs₀, cvS', hccv₀, hTaBr, hstrip₀, hSt, hp₁Eq, henv₁Eq⟩ := hInd
  have hEqC₀ : ConstantInfo.indInfo cvS' (Ix.Kernel.nativeCapsAt p₁ isRec) = .indInfo cvS caps :=
    (List.cons.inj (congrArg Env.consts henv₁Eq)).1.symm
  obtain ⟨hcvS', hcapsEq⟩ := ConstantInfo.indInfo.inj hEqC₀
  subst cvS'
  have hcapsP : caps = Ix.Kernel.nativeCaps p := hcapsEq.symm.trans hcaps.symm
  have hpT : p.cvT = p₀.cvT := by simp [hp, hp₁Eq, Ix.Kernel.NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by simp [hp, hp₁Eq, Ix.Kernel.NativeParts.withKinds]
  have hpP : p.nP = p₀.nP := by simp [hp, hp₁Eq, Ix.Kernel.NativeParts.withKinds]
  have hpI : p.nIdx = p₀.nIdx := by simp [hp, hp₁Eq, Ix.Kernel.NativeParts.withKinds]
  have hpS : p.resSort = s := by simp [hp, hp₁Eq, Ix.Kernel.NativeParts.withKinds]
  have hpProp : p.isProp = (Level.isEquiv p.resSort .zero == some true) := by
    simp [hp, hp₁Eq, Ix.Kernel.NativeParts.withKinds]
  have hProp' : p.isProp = true → (Level.isEquiv p.resSort .zero == some true) = true :=
    fun hpr => by rw [← hpProp]; exact hpr
  have hccvTa : ∃ cvT', cvT'.name = p.cvT.name ∧ cvT'.levelParams = p.cvT.levelParams ∧
      ConstantValCheckJ rulesJ env cvT' cvTa := by
    rcases hTaBr with rfl | ⟨ty, hc⟩
    · exact ⟨p₀.cvT, congrArg ConstantVal.name hpT.symm, by rw [hpT], hccv₀⟩
    · exact ⟨{ p₀.cvT with type := ty }, by simp [hpT], by rw [hpT], hc⟩
  have hSn : cvS.name = p.cvT.name := by
    rcases hSt with rfl | ⟨rfl, _, _⟩
    · obtain ⟨cvT', hn', _, hc'⟩ := hccvTa; rw [hc'.name_eq]; exact hn'
    · rw [hccv₀.name_eq]; exact congrArg ConstantVal.name hpT.symm
  have hccvS : ∃ cvT', cvT'.name = p.cvT.name ∧ ConstantValCheckJ rulesJ env cvT' cvS := by
    rcases hSt with rfl | ⟨rfl, _, _⟩
    · obtain ⟨cvT', hn', _, hc'⟩ := hccvTa; exact ⟨cvT', hn', hc'⟩
    · exact ⟨p₀.cvT, congrArg ConstantVal.name hpT.symm, hccv₀⟩
  obtain ⟨cvTS, hTSn, hccvS'⟩ := hccvS
  obtain ⟨hfindS, hnresS, hpshapeS, hndLpsS, hlbS, hfvS, typeS, stypeS, uS, hannS, _, hresS, hinfS, _, htyS⟩ :=
    hccvS'.inv
  have hTfreshS : env.find? cvS.name = none := by rw [htyS]; exact hfindS
  have hTfresh : env.find? p.cvT.name = none := by rwa [← hSn]
  have hsynS := (judgeFrames_rulesJ env).annot_syntax hannS hfvS hlbS
  have hfvS_false : cvS.type.hasFvar = false := by rw [htyS]; exact hsynS.1
  have hndLpsS' : cvS.levelParams.Nodup := by
    rw [htyS]
    have hgo : ∀ l : List LevelParam, LevelParam.nodup l = true → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hl
        simp only [LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true'] at hl
        exact List.nodup_cons.mpr ⟨by simpa [List.contains_eq_mem] using hl.1, ih hl.2⟩
    exact hgo _ hndLpsS
  have htyEnvS : ∀ ψ : LevelParam → Nat,
      ∃ ta, denoteMeta u.mp.base2.acval env ψ 0 cvS.type = some ta := fun ψ => by
    obtain ⟨ta, hta⟩ := (judgeSound_rulesJ_of u.mp).accepted ψ hinfS
      (Expr.WScoped.of_not_hasFvar hsynS.1) hsynS.2 (Expr.LeavesBounded.of_not_hasFvar hsynS.1)
    exact ⟨ta, by rw [htyS]; exact hta⟩
  have hresS' : cvS.type.constsResolve env = true := by rw [htyS]; exact hresS
  have hnresS' : Ix.Kernel.reservedBasisNames.contains cvS.name = false := by
    rw [htyS]; exact hnresS
  have hpshapeS' : cvS.name.isProjFnShape = false := by rw [htyS]; exact hpshapeS
  -- Unpack `NativeFamAt mp₂`
  obtain ⟨env₀, bsT, ppsAll, uAV, fssZ, idxF, dsF, esF, srcsF, ksF, fvsPF, xFvsF, xrestF,
    eissF, tssF, hfam⟩ := hfamOk
  -- Lookups in `env₁` and `env₂`
  let env₁ : Env md := ⟨.indInfo cvS caps :: env.consts⟩
  have hfT₁ : env₁.find? p.cvT.name = some (.indInfo cvS caps) := by
    rw [← hSn]; exact Ix.Kernel.Env.find?_cons_self _ _
  have hhtail_simple :
      (∃ (cvRa : ConstantVal md) (rhss : List (Expr md)),
        Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
          ⟨.recInfo cvRa p.majorIdx p.rulePrefix
            (Ix.Kernel.sumRules (Ix.Kernel.consSumCtors p.nP ctorsA env₁).find?
              cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss)
            :: (Ix.Kernel.consSumCtors p.nP ctorsA env₁).consts⟩ = .ok env₂) ∨
      Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
        (Ix.Kernel.consSumCtors p.nP ctorsA env₁) = .ok env₂ := by
    rcases htail with ⟨cvRa, rhss, _, _, hTbl⟩ | hTbl
    · exact Or.inl ⟨cvRa, rhss, hTbl⟩
    · exact Or.inr hTbl
  -- `EnvExt env₁ env₂` (constructors + optional rec + optional table)
  obtain ⟨hlenA, hlenS, hallC⟩ := id hCtors
  have hctorFresh₁ : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∃ (c : ConstantVal md × Nat) (sorts : List Level), p.ctors[j]? = some c ∧ cA.2 = c.2 ∧ cA.1.name = c.1.name ∧
        env₁.find? cA.1.name = none ∧ cA.1.name.isProjFnShape = false ∧
        cA.1.type.hasFvar = false ∧
        SumCtorRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort
          p.isProp p.large c.1 cA.2 cvTa cA.1 sorts := by
    intro j cA hj
    have hjl : j < p.ctors.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨hnF, sorts, _, hCtor⟩ := hallC j p.ctors[j] cA (List.getElem?_eq_getElem hjl) hj
    rw [← hnF] at hCtor
    obtain ⟨_, hccvC⟩ := hCtor.check
    obtain ⟨hfindC, _, hpshapeC, _, hlbC, hfvC, _, _, _, hannC, _, _, _, _, htyC⟩ := hccvC.inv
    have hfvC' : cA.1.type.hasFvar = false := by
      rw [htyC]; exact ((judgeFrames_rulesJ env₁).annot_syntax hannC hfvC hlbC).1
    exact ⟨p.ctors[j], sorts, List.getElem?_eq_getElem hjl, hnF, by rw [htyC],
      by rw [htyC]; exact hfindC, by rw [htyC]; exact hpshapeC, hfvC', hCtor⟩
  have hndA : (ctorsA.map (·.1.name)).Nodup := by
    have heq : ctorsA.map (·.1.name) = p.ctors.map (·.1.name) := by
      apply List.ext_getElem?
      intro i; rw [List.getElem?_map, List.getElem?_map]
      cases hi : ctorsA[i]? with
      | none => rw [List.getElem?_eq_none (by rw [List.getElem?_eq_none_iff] at hi; omega)]
      | some cA =>
        obtain ⟨c, _, hc, _, hn, _⟩ := hctorFresh₁ i cA hi
        rw [hc]; simp [hn]
    rw [heq, hpC]; exact hnd₀
  have hext₁C : EnvExt env₁ (Ix.Kernel.consSumCtors p.nP ctorsA env₁) :=
    EnvExt.consSumCtors_over (EnvExt.refl env₁)
      (fun c hc => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
        obtain ⟨_, _, _, _, _, hfr, _⟩ := hctorFresh₁ j c hj
        exact hfr)
      hndA
      (fun c hc => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
        obtain ⟨_, _, _, _, _, _, hsh, _⟩ := hctorFresh₁ j c hj
        exact hsh)
  -- Clean lookup preservation `env₁ → env₂`
  have hfind₁₂ : ∀ n ci, env₁.find? n = some ci → env₂.find? n = some ci := by
    intro n ci hf1
    have hfc : (Ix.Kernel.consSumCtors p.nP ctorsA env₁).find? n = some ci := hext₁C.find hf1
    have htblFind : ∀ {X : Env md}, X.find? n = some ci →
        Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss X = .ok env₂ →
        env₂.find? n = some ci := by
      intro X hfX hTbl
      unfold Ix.Kernel.checkNativeTable at hTbl
      split at hTbl
      · split at hTbl
        · obtain ⟨_, _, _, _, hfrTbl, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
          exact Ix.Kernel.Env.find?_cons_of_fresh hfrTbl hfX
        · obtain rfl := Except.ok.inj hTbl; exact hfX
      · obtain rfl := Except.ok.inj hTbl; exact hfX
    rcases htail with ⟨cvRa, rhss, _, hRec, hTbl⟩ | hTbl
    · have hfrR : (Ix.Kernel.consSumCtors p.nP ctorsA env₁).find? cvRa.name = none := by
        obtain ⟨hRn, -, hRf, -⟩ := hRec.recursor; rw [hRn]; exact hRf
      exact htblFind (Ix.Kernel.Env.find?_cons_of_fresh hfrR hfc) hTbl
    · exact htblFind hfc hTbl
  have hfT₂ : env₂.find? p.cvT.name = some (.indInfo cvS caps) := hfind₁₂ _ _ hfT₁
  have hfC₂ : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      env₂.find? cA.1.name = some (.ctorInfo cA.1 p.nP cA.2) := by
    intro j cA hj
    have hfc : (Ix.Kernel.consSumCtors p.nP ctorsA env₁).find? cA.1.name =
        some (.ctorInfo cA.1 p.nP cA.2) := by
      have hgo : ∀ (cs : List (ConstantVal md × Nat)) (X : Env md),
          (cs.map (·.1.name)).Nodup → cA ∈ cs →
          (Ix.Kernel.consSumCtors p.nP cs X).find? cA.1.name = some (.ctorInfo cA.1 p.nP cA.2) := by
        intro cs
        induction cs with
        | nil => intro _ _ hm; exact nomatch hm
        | cons c cs ih =>
          intro X hnd hm
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp only [Ix.Kernel.consSumCtors]
            have hnotMem : ∀ (cs' : List (ConstantVal md × Nat)) (Y : Env md),
                cA.1.name ∉ cs'.map (·.1.name) →
                (Ix.Kernel.consSumCtors p.nP cs' Y).find? cA.1.name = Y.find? cA.1.name := by
              intro cs'
              induction cs' with
              | nil => intro Y _; rfl
              | cons d ds ihd =>
                intro Y hnm
                simp only [List.map_cons, List.mem_cons, not_or] at hnm
                simp only [Ix.Kernel.consSumCtors]
                rw [ihd _ hnm.2, Ix.Kernel.Env.find?_cons,
                  if_neg (by simp only [ConstantInfo.name, ConstantInfo.toConstantVal]; exact fun h => hnm.1 h.symm)]
            rw [hnotMem cs _ hnd.1]
            exact Ix.Kernel.Env.find?_cons_self _ _
          · exact ih _ hnd.2 hm'
      exact hgo ctorsA env₁ hndA (List.mem_of_getElem? hj)
    have htblFind : ∀ {X : Env md}, X.find? cA.1.name = some (.ctorInfo cA.1 p.nP cA.2) →
        Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss X = .ok env₂ →
        env₂.find? cA.1.name = some (.ctorInfo cA.1 p.nP cA.2) := by
      intro X hfX hTbl
      unfold Ix.Kernel.checkNativeTable at hTbl
      split at hTbl
      · split at hTbl
        · obtain ⟨_, _, _, _, hfrTbl, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
          exact Ix.Kernel.Env.find?_cons_of_fresh hfrTbl hfX
        · obtain rfl := Except.ok.inj hTbl; exact hfX
      · obtain rfl := Except.ok.inj hTbl; exact hfX
    rcases htail with ⟨cvRa, rhss, _, hRec, hTbl⟩ | hTbl
    · have hfrR : (Ix.Kernel.consSumCtors p.nP ctorsA env₁).find? cvRa.name = none := by
        obtain ⟨hRn, -, hRf, -⟩ := hRec.recursor; rw [hRn]; exact hRf
      exact htblFind (Ix.Kernel.Env.find?_cons_of_fresh hfrR hfc) hTbl
    · exact htblFind hfc hTbl
  -- 3. Build 1-cons former model `mp₁ : EnvModelM V μ env₁` and extract real `ChainFacts`
  have hfrC₁ : ∀ c, caps.etaCtor = some c → env₁.find? c = none := by
    intro c hce
    rw [hcapsP] at hce
    unfold Ix.Kernel.nativeCaps Ix.Kernel.nativeCapsAt at hce
    split at hce
    · next ct hct =>
      obtain rfl : ct.1.name = c := Option.some.inj hce
      obtain ⟨cA0, hA0⟩ := List.length_eq_one_iff.mp (by rw [hlenA, hct]; rfl : ctorsA.length = 1)
      obtain ⟨ct', _, hct', _, hname', hfr', _⟩ := hctorFresh₁ 0 cA0 (by rw [hA0]; rfl)
      rw [hct] at hct'; obtain rfl := Option.some.inj hct'
      rwa [← hname']
    · exact nomatch hce
  obtain ⟨mp₁, hac₁⟩ := formerModel_of_nativeCore' u hE mp₂ hext hmext hTfreshS hnresS'
    hpshapeS' hresS' htyEnvS (by rw [hSn]; exact hfT₂) hfrC₁
  have hden₁₂ : ∀ (ψ : LevelParam → Nat) (d : Nat) (e : Expr md) (ea : AnnotTerm),
      ConstsBound env₁ e → NoProjFresh env₁ e →
      denoteMeta mp₁.base2.acval env₁ ψ d e = some ea →
      denoteMeta mp₂.base2.acval env₂ ψ d e = some ea := by
    have hag₁₂ : ∀ n, (env₁.find? n).isSome = true → mp₂.base2.acval n = mp₁.base2.acval n := by
      intro n hn
      rw [hac₁]
      by_cases heq : n = cvS.name
      · subst heq; rw [acvalWith_self]
      · rw [acvalWith_ne heq]
        have hn0 : (env.find? n).isSome = true := by
          rw [Ix.Kernel.Env.find?_cons,
            if_neg (by simp only [ConstantInfo.name, ConstantInfo.toConstantVal]; exact fun h => heq h.symm)] at hn
          exact hn
        exact (modelExt_find?_isSome_and_acval hmext n hn0).2
    intro ψ d e ea hcb hnp h
    exact denoteMeta_of_findPres_noProjFresh hfind₁₂ hag₁₂
      (fun sn i entry hfp hle => mp₁.base2.proj_ok.chain_isSome hfp hle) ψ d e hcb hnp h
  -- Obtain `FormerData mp₁.base2 cvTa ... ppsAll` (same `ppsAll` by determinism via `hden₁₂`)
  obtain ⟨cvTTa, hTTan, _, hccvTa'⟩ := hccvTa
  obtain ⟨pps₁, hFD₁⟩ := formerDataJ (judgeSound_rulesJ_of u.mp) judgeInv_rulesJ hccvTa' hfam.stripT
  have hFD₁' : FormerData mp₁.base2 cvTa (p.nP + p.nIdx) p.resSort pps₁ :=
    hFD₁.cross (c₀ := .indInfo cvS caps) hTfreshS (ConsCrossAt.ofNtc fun _ h => nomatch h)
      (constsBound_of_constsResolve _ hFD₁.cr) mp₁.base2 hac₁
  have hppsEq : pps₁ = ppsAll := by
    funext ψ
    have h1 := hden₁₂ ψ 0 cvTa.type _ (constsBound_of_constsResolve _ hFD₁'.cr)
      ((noProjFresh_of_check judgeInv_rulesJ hccvTa').mono fun n hn => find?_none_of_cons hn)
      (hFD₁'.read ψ)
    have h2 := hfam.former.read ψ
    have heq := Option.some.inj (h1.symm.trans h2)
    have hst1 := stripPisAV_mkPisAV (pps₁ ψ) (.sort (p.resSort.eval ψ))
    have hst2 := stripPisAV_mkPisAV (ppsAll ψ) (.sort (p.resSort.eval ψ))
    rw [hFD₁'.len ψ] at hst1; rw [hfam.former.len ψ] at hst2
    rw [heq, hst2] at hst1
    exact (Prod.mk.inj (Option.some.inj hst1)).1.symm
  subst pps₁
  -- Obtain `ChainFacts` and `ChainValidFacts` for EVERY constructor `j` at `mp₁.base2`
  -- over the EXACT SAME `dsF`, `esF`, `eissF`, `tssF` of `hfam`!
  have hleafT₁ : ∀ ψ, mp₁.base2.acval p.cvT.name ψ = mp₂.base2.acval p.cvT.name ψ := fun ψ => by
    rw [hac₁, ← hSn, acvalWith_self]
  have hleafT₁' : ∀ ψ, ∃ B, mp₁.base2.acval p.cvT.name ψ =
      mkLamsC (p.resSort.eval ψ + 1) (ppsAll ψ) B := fun ψ => by
    rw [hleafT₁ ψ, hfam.leafT ψ]; exact ⟨_, rfl⟩
  have hZall : FormerZeroSrcAll p.cvT.name p.nP p.nIdx p.resSort cvTa cvS ctorsA := by
    rcases hFR with ⟨caps', hf'⟩ | hz
    · refine Or.inl ⟨?_, bsT, hfam.stripT⟩
      exact (ConstantInfo.indInfo.inj (Option.some.inj (hfT₁.symm.trans hf'))).1
    · exact Or.inr hz
  have hrunOf₁ : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∃ (c : ConstantVal md × Nat) (sorts : List Level), SumCtorRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort
        p.isProp p.large c.1 cA.2 cvTa cA.1 sorts := fun j cA hj => by
    obtain ⟨c, sorts, _, _, _, _, _, _, hCtor⟩ := hctorFresh₁ j cA hj
    exact ⟨c, sorts, hCtor⟩
  obtain ⟨idxF₁, dsF₁, esF₁, srcsF₁, fvsPF₁, xFvsF₁, xrestF₁, eissF₁, tssF₁, hcf₁⟩ :=
    fixCtorFunsJ (judgeSound_rulesJ_of mp₁) judgeInv_rulesJ (sortClaim_rulesJ_of mp₁) hfT₁
      hfam.lpsS hZall hFOk hrunOf₁
  -- Identify `(dsF₁, esF₁, eissF₁, tssF₁)` with `(dsF, esF, eissF, tssF)` via `hden₁₂`!
  have hcfIdent : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      (∀ ψ, dsF₁ j ψ = dsF j ψ) ∧ (∀ ψ, esF₁ j ψ = esF j ψ) ∧
      (∀ ψ, eissF₁ j ψ = eissF j ψ) ∧ (∀ ψ, tssF₁ j ψ = tssF j ψ) := by
    intro j cA hj
    have hD1 := hcf₁ j cA hj
    have hD2 := hfam.ctor j cA hj
    obtain ⟨c, sorts, _, _, _, _, _, _, hCtor⟩ := hctorFresh₁ j cA hj
    obtain ⟨_, hccvC⟩ := hCtor.check
    have hnpC : NoProjFresh env₁ cA.1.type := noProjFresh_of_check judgeInv_rulesJ hccvC
    have hresC₁ : cA.1.type.constsResolve env₁ = true := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, htrC, _, _, htyC⟩ := hccvC.inv
      rw [htyC]; exact htrC
    have hcbC₁ : ConstsBound env₁ cA.1.type := constsBound_of_constsResolve _ hresC₁
    -- `hD1` transfers to `mp₂.base2` via `FixCtorDataI.transfer`
    have hD1₂ := hD1.transfer (m' := mp₂.base2) (P := fun e => ConstsBound env₁ e ∧ NoProjFresh env₁ e)
      (funext hleafT₁).symm
      (fun ψ d e ea ⟨hcb, hnp⟩ hr => hden₁₂ ψ d e ea hcb hnp hr)
      (fun n e d fvs o ⟨hcb, hnp⟩ hop => by
        obtain ⟨hb1, hb2⟩ := openPisAtFvars_constsBound n hcb hop
        have hnp' : ∀ T, env₁.find? (Ix.Kernel.projTableName T) = none → ∀ i,
            (∀ x ∈ fvs, Expr.NoProjAt T i x) ∧ Expr.NoProjAt T i o :=
          fun T hT i => noProjAt_openPisAtFvars n (hnp T hT i) hop
        exact ⟨fun x hx => ⟨hb1 x hx, fun T hT i => (hnp' T hT i).1 x hx⟩,
          hb2, fun T hT i => (hnp' T hT i).2⟩)
      (fun k ty ⟨hcb, hnp⟩ => ⟨constsBound_fvar.mp hcb,
        fun T hT i => Ix.Kernel.Expr.noProjAt_fvar.mp (hnp T hT i)⟩)
      (fun e ⟨hcb, hnp⟩ a ha => ⟨constsBound_getAppArgs e hcb a ha,
        fun T hT i => Ix.Kernel.Expr.NoProjAt.getAppArgs (hnp T hT i) a ha⟩)
      ⟨hcbC₁, hnpC⟩
    -- Identical readings at `mp₂.base2`!
    obtain ⟨crest1, hopP1, hopX1⟩ := hD1₂.opens
    obtain ⟨crest2, hopP2, hopX2⟩ := hD2.opens
    obtain ⟨hfvsP, hcrEq⟩ := Prod.mk.inj (Option.some.inj (hopP1.symm.trans hopP2))
    rw [hfvsP] at hD1₂; subst hcrEq
    obtain ⟨hxFvs, hxrest⟩ := Prod.mk.inj (Option.some.inj (hopX1.symm.trans hopX2))
    have hksj : p.kinds.getD j [] = ksF j := by
      rw [List.getD_eq_getElem?_getD, hfam.ks j (List.getElem?_eq_some_iff.mp hj).1]; rfl
    rw [hxFvs, hxrest, hksj] at hD1₂
    have hdsEq : ∀ ψ, dsF₁ j ψ = dsF j ψ := fun ψ => by
      have heq := Option.some.inj ((hD1₂.read ψ).symm.trans (hD2.read ψ))
      have hst1 := stripPisAV_mkPisAV (dsF₁ j ψ) (ctorBodyAVI mp₂.base2 p.cvT.name p.nP cA.2 ψ (esF₁ j ψ))
      have hst2 := stripPisAV_mkPisAV (dsF j ψ) (ctorBodyAVI mp₂.base2 p.cvT.name p.nP cA.2 ψ (esF j ψ))
      rw [hD1₂.len ψ] at hst1; rw [hD2.len ψ] at hst2
      rw [heq, hst2] at hst1
      exact (Prod.mk.inj (Option.some.inj hst1)).1.symm
    have hesEq : ∀ ψ, esF₁ j ψ = esF j ψ := fun ψ => by
      have hidxEq : idxF₁ j = idxF j := hD1₂.idxEq.trans hD2.idxEq.symm
      rw [hidxEq] at hD1₂
      exact DenoteMetaSpine.unique (hD1₂.idxRead ψ) (hD2.idxRead ψ)
    have htssEq : ∀ ψ, tssF₁ j ψ = tssF j ψ := fun ψ => by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < cA.2
      · have hi1 : i < (tssF₁ j ψ).length := by rw [hD1₂.tssLen ψ]; exact hi
        have hi2 : i < (tssF j ψ).length := by rw [hD2.tssLen ψ]; exact hi
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
        congr 1
        suffices (tssF₁ j ψ).getD i [] = (tssF j ψ).getD i [] by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using this
        by_cases hrefl : (ksF j).getD i .ordinary = .reflexive
        · have hx : (xFvsF j)[i]? = some ((xFvsF j)[i]'(by rw [hD1₂.xLen]; exact hi)) :=
            List.getElem?_eq_getElem _
          have h1 := hD1₂.reflEntry ψ i hrefl hi
          have h2 := hD2.reflEntry ψ i hrefl hi
          rw [hdsEq ψ] at h1
          have h12 := h1.symm.trans h2
          obtain ⟨_, _, _, hlen1, _, _⟩ := hD1₂.reflOpen ψ i _ hx hrefl
          obtain ⟨_, _, _, hlen2, _, _⟩ := hD2.reflOpen ψ i _ hx hrefl
          have hst1 := stripPisAV_mkPisAV ((tssF₁ j ψ).getD i [])
            (AnnotTerm.mkAppN (mp₂.base2.acval p.cvT.name ψ)
              (paramBvarsAt p.nP (p.nP + i + ((tssF₁ j ψ).getD i []).length) ++ (eissF₁ j ψ).getD i []))
          have hst2 := stripPisAV_mkPisAV ((tssF j ψ).getD i [])
            (AnnotTerm.mkAppN (mp₂.base2.acval p.cvT.name ψ)
              (paramBvarsAt p.nP (p.nP + i + ((tssF j ψ).getD i []).length) ++ (eissF j ψ).getD i []))
          rw [hlen1, ← hlen2] at hst1 h12
          rw [h12, hst2] at hst1
          exact (Prod.mk.inj (Option.some.inj hst1)).1.symm
        · rw [hD1₂.tssNone ψ i hrefl, hD2.tssNone ψ i hrefl]
      · rw [List.getElem?_eq_none (by rw [hD1₂.tssLen ψ]; omega),
            List.getElem?_eq_none (by rw [hD2.tssLen ψ]; omega)]
    have heissEq : ∀ ψ, eissF₁ j ψ = eissF j ψ := fun ψ => by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < cA.2
      · have hi1 : i < (eissF₁ j ψ).length := by rw [hD1₂.eissLen ψ]; exact hi
        have hi2 : i < (eissF j ψ).length := by rw [hD2.eissLen ψ]; exact hi
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
        congr 1
        suffices (eissF₁ j ψ).getD i [] = (eissF j ψ).getD i [] by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using this
        have hx : (xFvsF j)[i]? = some ((xFvsF j)[i]'(by rw [hD1₂.xLen]; exact hi)) :=
          List.getElem?_eq_getElem _
        by_cases hrec : (ksF j).getD i .ordinary = .recursive
        · exact DenoteMetaSpine.unique (hD1₂.eisRead ψ i _ hx hrec) (hD2.eisRead ψ i _ hx hrec)
        · by_cases hrefl : (ksF j).getD i .ordinary = .reflexive
          · obtain ⟨afvs1, body1, hop1, hlen1, _, hsp1⟩ := hD1₂.reflOpen ψ i _ hx hrefl
            obtain ⟨afvs2, body2, hop2, hlen2, _, hsp2⟩ := hD2.reflOpen ψ i _ hx hrefl
            have hteq : (tssF₁ j ψ).getD i [] = (tssF j ψ).getD i [] := by rw [htssEq ψ]
            rw [hteq] at hop1 hsp1
            obtain ⟨_, hbodyEq⟩ := Prod.mk.inj (Option.some.inj (hop1.symm.trans hop2))
            subst hbodyEq
            exact DenoteMetaSpine.unique hsp1 hsp2
          · rw [hD1₂.ordNone ψ i hrec hrefl, hD2.ordNone ψ i hrec hrefl]
      · rw [List.getElem?_eq_none (by rw [hD1₂.eissLen ψ]; omega),
            List.getElem?_eq_none (by rw [hD2.eissLen ψ]; omega)]
    exact ⟨hdsEq, hesEq, heissEq, htssEq⟩
  -- Real `ChainFacts` and `ChainValidFacts` at every `(ψ, ρp)`!
  have hRealChains : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (ksF j) (tssF j ψ) (((dsF j ψ).drop p.nP).map (·.2.2)) (eissF j ψ) (esF j ψ) ∧
      ChainValidFacts p.nP cA.2 ρp (ksF j) (tssF j ψ)
        (((dsF j ψ).drop p.nP).map (·.2.2)) (eissF j ψ) (esF j ψ) := by
    intro j cA hj ψ ρp hρp
    obtain ⟨c, _, _, _, _, _, _, _, hCtor⟩ := hctorFresh₁ j cA hj
    obtain ⟨hds, hes, heis, htss⟩ := hcfIdent j cA hj
    have h1 := fixChainFactsJ (judgeSound_rulesJ_of mp₁) judgeInv_rulesJ (sortClaim_rulesJ_of mp₁)
      hCtor hProp' hFD₁' hleafT₁' (hcf₁ j cA hj) (uAV ψ) ψ ρp hρp
    have h2 := fixChainValidFactsJ (judgeSound_rulesJ_of mp₁) judgeInv_rulesJ (sortClaim_rulesJ_of mp₁)
      hCtor hProp' hFD₁' hleafT₁' (hcf₁ j cA hj) ψ ρp hρp
    have hksj : p.kinds.getD j [] = ksF j := by
      rw [List.getD_eq_getElem?_getD, hfam.ks j (List.getElem?_eq_some_iff.mp hj).1]; rfl
    rw [hds ψ, hes ψ, heis ψ, htss ψ, hksj] at h1 h2
    exact ⟨h1, h2⟩
  -- 4. Define the 1-member `LfpDatum` `D` over the real constructor fields
  let D : LfpDatum V md := nativeLfpDatum (V := V) p ctorsA ppsAll uAV dsF esF ksF eissF tssF
  let Ids : (LevelParam → Nat) → List AnnotTerm := fun ψ => ((ppsAll ψ).drop p.nP).map (·.2.2)
  let rss : List (List Bool) := rssOfK ksF ctorsA.length
  let Tlss : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm))) :=
    fun ψ => tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  let Eiss : (LevelParam → Nat) → List (List (List AnnotTerm)) :=
    fun ψ => eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  let Fss : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  let Ess : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  have hlenIds : ∀ ψ, (Ids ψ).length = p.nIdx := fun ψ => by simp [Ids, hfam.former.len ψ]
  have hlenFss : ∀ ψ, (Fss ψ).length = ctorsA.length := fun ψ => by
    simp [Fss, fssOfR_length, fixCtorDataList_length]
  have hFssD : ∀ ψ j cA, ctorsA[j]? = some cA →
      (Fss ψ).getD j [] = ((dsF j ψ).drop p.nP).map (·.2.2) :=
    fun ψ j cA hj => fssOfR_fixCtorDataList_getD hj
  have hEssD : ∀ ψ j cA, ctorsA[j]? = some cA → (Ess ψ).getD j [] = esF j ψ :=
    fun ψ j cA hj => essOfR_fixCtorDataList_getD hj
  have hEissD : ∀ ψ j cA, ctorsA[j]? = some cA → (Eiss ψ).getD j [] = eissF j ψ :=
    fun ψ j cA hj => eissOfR_fixCtorDataList_getD hj
  have hTlssD : ∀ ψ j cA, ctorsA[j]? = some cA → (Tlss ψ).getD j [] = tssF j ψ :=
    fun ψ j cA hj => tlssOfR_fixCtorDataList_getD hj
  have hXReal : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) rss (Tlss ψ) (Eiss ψ) (Fss ψ) (Ess ψ) := by
    intro ψ ρp hρp
    have hI := (hfam.frames ψ ρp hρp).1.hI
    have hIV : FieldsValid ρp (Ids ψ) := idxValid_of mp₁ hopT2 hFD₁' ψ ρp hρp
    refine (xChainsOk_of (nP := p.nP) hI hIV (hlenFss ψ) (fun j hj => rssOfK_getD hj) ?_ ?_).1
    · intro j hj
      let cA := ctorsA[j]
      have hjA : ctorsA[j]? = some cA := List.getElem?_eq_getElem hj
      rw [hFssD ψ j cA hjA, hEssD ψ j cA hjA, hEissD ψ j cA hjA, hTlssD ψ j cA hjA]
      have hlenFs : (((dsF j ψ).drop p.nP).map (·.2.2)).length = cA.2 := by
        simp [(hfam.ctor j cA hjA).len ψ]
      rw [hlenFs]
      exact (hRealChains j cA hjA ψ ρp hρp).1
    · intro j hj
      let cA := ctorsA[j]
      have hjA : ctorsA[j]? = some cA := List.getElem?_eq_getElem hj
      rw [hFssD ψ j cA hjA, hEssD ψ j cA hjA, hEissD ψ j cA hjA, hTlssD ψ j cA hjA]
      have hlenFs : (((dsF j ψ).drop p.nP).map (·.2.2)).length = cA.2 := by
        simp [(hfam.ctor j cA hjA).len ψ]
      rw [hlenFs]
      exact (hRealChains j cA hjA ψ ρp hρp).2
  -- Carrier equality: `D.carrier ψ ρp 0 = fixFamI ... Fss ... = fixFamI ... fssZ ...`
  have hCarrierEq : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (D.params ψ).reverse ρp →
      D.carrier ψ ρp 0 = fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) p.nIdx
        rss (Tlss ψ) (Eiss ψ) (Fss ψ) (Ess ψ) ∧
      fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) p.nIdx
        rss (Tlss ψ) (Eiss ψ) (Fss ψ) (Ess ψ) =
      fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) p.nIdx
        rss (Tlss ψ) (Eiss ψ) (fssZ ψ) (Ess ψ) := by
    intro ψ ρp hρp
    have hXR := hXReal ψ ρp hρp
    have hX0 := (hfam.frames ψ ρp hρp).1
    have hReal := (hfam.frames ψ ρp hρp).2.1
    rw [← hlenIds ψ] at hReal
    constructor
    · dsimp only [LfpDatum.carrier, D, nativeLfpDatum]
      rw [← hlenIds ψ]
      exact lfpTuple_one_eq_fixFamI hXR
    · rw [← hlenIds ψ]
      exact fixFamI_real_eq_dummy hX0 hXR hReal
  -- 5. Assemble `LfpClause mp₂.base2.acval D`
  have hL : LfpClause mp₂.base2.acval D :=
    nativeCore_lfpClause V hfam hRealChains hXReal hCarrierEq
  -- 6. Assemble `LfpStored env₂ D`
  have hst : LfpStored env₂ D :=
    ⟨rfl,
     fun mm hmm => by
       obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
       exact ⟨cvS, caps, hfT₂⟩,
     fun c hc j hj => by
       obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
       let cA := ctorsA[j]
       have hget : ctorsA[j]? = some cA := List.getElem?_eq_getElem hj
       refine ⟨cA.1, p.nP, cA.2, ?_⟩
       simp only [D, nativeLfpDatum, List.getD_eq_getElem?_getD, hget]
       exact hfC₂ j cA hget⟩
  -- 7. Assemble `LfpReads mp₂.base2.acval env₂ D` (keep direct `hFormerReadS` for `LfpCtorReads` below)
  have hFormerReadS : ∀ ψ : LevelParam → Nat,
      ∃ taS : AnnotTerm,
        denoteMeta mp₂.base2.acval env₂ ψ 0 cvS.type = some taS ∧
        (∀ ρ : Nat → V, interp V ρ taS = interp V ρ (mkPisAV (ppsAll ψ) (.sort (D.w ψ)))) := by
    intro ψ
    obtain ⟨taS, htaS_env⟩ := htyEnvS ψ
    have htaS₂ : denoteMeta mp₂.base2.acval env₂ ψ 0 cvS.type = some taS :=
      denoteMeta_of_modelExt_envExt hext hmext ψ 0 cvS.type
        (constsBoundP_of_constsResolve _ hresS') htaS_env
    refine ⟨taS, htaS₂, ?_⟩
    rcases hSt with rfl | ⟨rfl, hdq, _⟩
    · have hEqTa : taS = mkPisAV (ppsAll ψ) (.sort (D.w ψ)) :=
        Option.some.inj (htaS₂.symm.trans (hfam.former.read ψ))
      intro ρ; rw [hEqTa]
    · have htaTa_env : denoteMeta u.mp.base2.acval env ψ 0 cvTa.type =
          some (mkPisAV (ppsAll ψ) (.sort (D.w ψ))) := hFD₁.read ψ
      have hlbS_annot : cvS.type.looseBVarsBounded 0 = true := by rw [htyS]; exact hsynS.2
      obtain ⟨_, _, _, _, hlbTa0, hfvTa0, typeTa, stypeTa, _, hannTa, _, _, hinfTa, _, htyTa⟩ :=
        hccvTa'.inv
      have hsynTa := (judgeFrames_rulesJ env).annot_syntax hannTa hfvTa0 hlbTa0
      have hfvTa_false : cvTa.type.hasFvar = false := by rw [htyTa]; exact hsynTa.1
      have hlbTa_annot : cvTa.type.looseBVarsBounded 0 = true := by rw [htyTa]; exact hsynTa.2
      have hwdS : ∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ taS := by
        have hinfS' : rulesJ.infer env 0 cvS.type stypeS := by rw [htyS]; exact hinfS
        obtain ⟨tsS, htsS⟩ := (judgeSound_rulesJ_of u.mp).reads ψ hinfS'
          (Expr.WScoped.of_not_hasFvar hfvS_false) hlbS_annot
          (Expr.LeavesBounded.of_not_hasFvar hfvS_false)
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvS_false)) htaS_env
        exact ((judgeSound_rulesJ_of u.mp).infer ψ hinfS'
          (Expr.WScoped.of_not_hasFvar hfvS_false) hlbS_annot
          (Expr.LeavesBounded.of_not_hasFvar hfvS_false)
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvS_false))
          htaS_env htsS).1
      have hwdTa : ∀ ρ : Nat → V, Sat V [] ρ → WellDenotedV V ρ (mkPisAV (ppsAll ψ) (.sort (D.w ψ))) := by
        have hinfTa' : rulesJ.infer env 0 cvTa.type stypeTa := by rw [htyTa]; exact hinfTa
        obtain ⟨tsTa, htsTa⟩ := (judgeSound_rulesJ_of u.mp).reads ψ hinfTa'
          (Expr.WScoped.of_not_hasFvar hfvTa_false) hlbTa_annot
          (Expr.LeavesBounded.of_not_hasFvar hfvTa_false)
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvTa_false)) htaTa_env
        exact ((judgeSound_rulesJ_of u.mp).infer ψ hinfTa'
          (Expr.WScoped.of_not_hasFvar hfvTa_false) hlbTa_annot
          (Expr.LeavesBounded.of_not_hasFvar hfvTa_false)
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvTa_false))
          htaTa_env htsTa).1
      have hdeq := (judgeSound_rulesJ_of u.mp).defeq ψ hdq
        (Expr.WScoped.of_not_hasFvar hfvS_false) hlbS_annot (Expr.LeavesBounded.of_not_hasFvar hfvS_false)
        (Expr.WScoped.of_not_hasFvar hfvTa_false) hlbTa_annot (Expr.LeavesBounded.of_not_hasFvar hfvTa_false)
        (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvS_false))
        (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvTa_false))
        htaS_env htaTa_env hwdS hwdTa
      intro ρ; exact hdeq ρ (Sat_nil V ρ)
  have hrd : LfpReads mp₂.base2.acval env₂ D := by
    intro mm hmm
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    refine ⟨cvS, caps, hfT₂, fun ψ => ?_⟩
    obtain ⟨taS, htaS₂, hEqInterp⟩ := hFormerReadS ψ
    have hmapPps : (ppsAll ψ).map (·.2.2) = D.pars 0 ψ ++ D.ids 0 ψ := by
      simp only [D, nativeLfpDatum, ← List.map_append, List.take_append_drop]
    refine ⟨taS, ppsAll ψ, htaS₂, hEqInterp, hmapPps, hfam.former.bits ψ, ?_⟩
    intro k bs s hstripS
    rcases halias with rfl | ⟨_, hsortGuard⟩
    · exact Option.some.inj (htaS₂.symm.trans (hfam.former.read ψ))
    · have hpb : cvS.type.piBinders.2 = .sort s := by
        have hgo : ∀ (n : Nat) (e : Expr md) (bs' : List (Expr md × BinderMeta)) (s' : Level),
            e.stripPis n = some (bs', .sort s') → e.piBinders.2 = .sort s' := by
          intro n
          induction n with
          | zero => intro e _ _ h; cases e <;> simp [Expr.stripPis, Expr.piBinders] at h ⊢; exact h.2
          | succ n ihn =>
            intro e _ _ h
            cases e <;> simp only [Expr.stripPis, Option.map_eq_some_iff, reduceCtorEq] at h
            obtain ⟨⟨bs'', _⟩, hb, heq⟩ := h; cases heq
            simpa [Expr.piBinders] using ihn _ _ _ hb
        exact hgo k cvS.type bs s hstripS
      obtain ⟨_, _, hdenEq⟩ := hsortGuard s hpb
      have htaEq := hdenEq mp₂.base2.acval env₂ ψ
      rw [htaS₂, hfam.former.read ψ] at htaEq
      exact Option.some.inj htaEq
  -- 8. Assemble `LfpCtorReads mp₂.base2.acval env₂ D`
  have hrdC : LfpCtorReads mp₂.base2.acval env₂ D :=
    nativeCore_lfpCtorReads V hTfresh hfT₂ hfC₂
      (fun j cA hj => by
        obtain ⟨c, sorts, _, _, _, _, _, hfvC, hCtor⟩ := hctorFresh₁ j cA hj
        exact ⟨hfvC, c, sorts, hCtor⟩)
      hFOk hfam hFormerReadS hrd
  -- 9. Assemble `LfpOwn env₂ D` via `lfpOwn_one`
  have hcaps_all : caps.all = [p.cvT.name] := by
    rw [hcapsP]; unfold Ix.Kernel.nativeCaps Ix.Kernel.nativeCapsAt; split <;> rfl
  have hcaps_nP : caps.nparams = p.nP := by
    rw [hcapsP]; unfold Ix.Kernel.nativeCaps Ix.Kernel.nativeCapsAt; split <;> rfl
  have hcaps_ctors : caps.ctors = ctorsA.map (·.1.name) := by
    have h1 : caps.ctors = p.ctors.map (·.1.name) := by
      rw [hcapsP]; unfold Ix.Kernel.nativeCaps Ix.Kernel.nativeCapsAt
      cases p.ctors with
      | nil => rfl
      | cons a as => cases as with | nil => rfl | cons b bs => rfl
    rw [h1]
    apply List.ext_getElem?
    intro i; rw [List.getElem?_map, List.getElem?_map]
    cases hi : ctorsA[i]? with
    | none => rw [List.getElem?_eq_none (by rw [List.getElem?_eq_none_iff] at hi; omega)]
    | some cA =>
      obtain ⟨c, _, hc, _, hn, _⟩ := hctorFresh₁ i cA hi
      rw [hc]; simp [hn]
  have hcsFilter : caps.ctors.filterMap (uCtorLook env₂.find? p.cvT.name) =
      ctorsA.map (fun cA => (cA.1, p.nP, cA.2)) := by
    rw [hcaps_ctors]
    have hgo : ∀ (k : Nat) (cs : List (ConstantVal md × Nat)),
        (∀ i cA, cs[i]? = some cA → ctorsA[k + i]? = some cA) →
        (cs.map (·.1.name)).filterMap (uCtorLook env₂.find? p.cvT.name) =
          cs.map (fun cA => (cA.1, p.nP, cA.2)) := by
      intro k cs
      induction cs generalizing k with
      | nil => intro _; rfl
      | cons cA cs ih =>
        intro hsub
        have h0 : ctorsA[k]? = some cA := by simpa using hsub 0 cA rfl
        obtain ⟨cbs, es, hstripC, _⟩ := (hfam.ctor k cA h0).resid
        have hent : uCtorEntry p.cvT.name (.ctorInfo cA.1 p.nP cA.2) = some (cA.1, p.nP, cA.2) :=
          uCtorEntry_self rfl hstripC (by rw [Expr.getAppFn_mkAppN]; rfl)
        simp only [List.map_cons, List.filterMap_cons, uCtorLook, hfC₂ k cA h0, Option.bind_some, hent]
        congr 1
        exact ih (k + 1) fun i c' hi => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub (i + 1) c' hi
    exact hgo 0 ctorsA (fun _ _ h => by simpa using h)
  have hpick : uNestPick caps (ctorsA.map (fun cA => (cA.1, p.nP, cA.2))) = some (p.nP, ctorsA) := by
    cases ctorsA with
    | nil => simp [uNestPick, hcaps_nP]
    | cons cA cs =>
      simp only [List.map_cons, uNestPick, List.map_map, Option.some.injEq, Prod.mk.injEq, true_and]
      show (cA.1, cA.2) :: cs.map (fun x => (x.1, x.2)) = cA :: cs
      simp
  have hown : LfpOwn env₂ D :=
    lfpOwn_one (D := D) (T := p.cvT.name) (cv := cvS) (caps := caps)
      (cs := ctorsA.map (fun cA => (cA.1, p.nP, cA.2)))
      rfl rfl hfT₂ hcsFilter
      ⟨p.nP, ctorsA, hpick, rfl, fun j hj => by
        have hget : ctorsA[j]? = some ctorsA[j] := List.getElem?_eq_getElem hj
        simp only [D, nativeLfpDatum, List.getD_eq_getElem?_getD, hget]
        exact hfC₂ j ctorsA[j] hget⟩
      (fun nP' hL => by
        have hpEq : nP' = p.nP := (Prod.mk.inj (Option.some.inj (hL.symm.trans hpick))).1
        exact ⟨hndLpsS', fun ψ => by rw [hpEq]; simp [D, nativeLfpDatum, hfam.former.len ψ]⟩)
      hndLpsS'
      (fun nP' L hL j hj => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hpick.symm.trans hL))
        have hget : ctorsA[j]? = some ctorsA[j] := List.getElem?_eq_getElem hj
        obtain ⟨cbs, es, hstripC, hlenEs⟩ := (hfam.ctor j ctorsA[j] hget).resid
        have hlpsJ := hfam.lpsA ctorsA[j] (List.mem_of_getElem? hget)
        refine ⟨cbs, Ix.Kernel.structPsAt ctorsA[j].2 p.nP ++ es, by rwa [hlpsJ], fun ψ => ?_⟩
        simp [D, nativeLfpDatum, Ix.Kernel.structPsAt, hlenEs, hfam.former.len ψ])
      ⟨by rw [hcaps_ctors, List.length_map]; rfl,
       fun j hj => by
         rw [hcaps_ctors, List.getD_eq_getElem?_getD, List.getElem?_map,
           List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
         simp [D, nativeLfpDatum, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj],
       fun ψ => by rw [hcaps_nP]; simp [D, nativeLfpDatum, hfam.former.len ψ]⟩
      (formerSort_of_aliasGuard hfvS_false hcaps_nP hfam.stripT (fun _ => rfl)
        (fun ψ => hlenIds ψ) halias)
  -- 10. Transport `u → EnvModelUEx V μ env₂ [p.cvT.name]` and register `D` via `addLfpEx`
  let u₂Ex : EnvModelUEx V μ env₂ [p.cvT.name] :=
    u.transportEx mp₂ hext hmext [p.cvT.name]
      (fun n cv caps' hf hnex _ =>
        nativeCore_indInfo_back hSn hhtail_simple hf (fun heq => hnex (by simp [heq])))
      (fun n hn => by rcases List.mem_singleton.mp hn with rfl; exact hTfresh)
  let u₂ : EnvModelU V μ env₂ :=
    u₂Ex.addLfpEx D hL hst hrd hrdC (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) rfl
      (fun mm hmm cv caps' hf => by
        obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
        change env₂.find? p.cvT.name = some (.indInfo cv caps') at hf
        rw [hfT₂] at hf
        obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
        exact hcaps_all)
      hown rfl (by simp [D, nativeLfpDatum])
  exact ⟨hE₂, u₂, hmext, hfamOk' cvS caps rfl⟩

/-- **Native block without recursor at a given index count on `EnvModelNU`**
(exact drop-in for `EnvModelN.nativeAt` with the alias-former guard `halias`). -/
theorem EnvModelNU.nativeAt (V : Type w) [SetTheory V]
    {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nPd nIdx : Nat} {p₀ : NativeParts md}
    {R : NativeFam md → Prop} (h : EnvModelNU V μ env R)
    (hdp : nativePartsAt? nPd nIdx block = some p₀)
    {isRec : Bool} {cvS cvTa : ConstantVal md} {caps : IndCaps md} {p₁ : InductiveShape md}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr md)} {trest : Expr md} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ rulesJ env p₀.toInductiveShape (fun p₁ => Ix.Kernel.nativeCapsAt p₁ isRec)
      ⟨.indInfo cvS caps :: env.consts⟩ cvTa p₁)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩
      ⟨.indInfo cvS caps :: env.consts⟩
      p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large cvTa p.ctors ctorsA
      sortss)
    (hK : Ix.Kernel.classifyFixKinds (m := Ix.Kernel.CheckM md) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : Ix.Kernel.nativeCaps p = Ix.Kernel.nativeCapsAt p₁ isRec)
    (hopT2 : Ix.Kernel.openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩ true false p.resSort p.nP
      (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA
      p.kinds = true)
    (hFR : FormerReadJ ⟨.indInfo cvS caps :: env.consts⟩ p cvTa ctorsA)
    (hTbl : Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
        (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) = .ok env₂)
    (halias : AliasFormerGuard p.nP p.nIdx p.resSort cvS cvTa) :
    EnvModelNU V μ env₂ (fun f => R f ∨ f = ⟨p, cvS, cvTa, ctorsA⟩) :=
  let ⟨_, hdp'⟩ := nativePartsAt?_parts hdp
  EnvModelNU.nativeCore V h hdp' hnd₀ hInd hp hCtors hK hcaps hopT2 hsorts hFOk hFR
    (Or.inr hTbl) halias

end NativeRegistration

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelNU.declRunJ_ofCons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelNU.declRunJ_ofCons

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelNU.basisStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelNU.basisStep

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelNU.late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelNU.late

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelNU.modeledBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelNU.modeledBlock

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelNU.modeledRecs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelNU.modeledRecs

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelNU.nativeCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelNU.nativeCore

/-- info: 'Ix.Kernel.Model.Uniform.EnvModelNU.nativeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvModelNU.nativeAt

end Ix.Kernel.Model.Uniform
