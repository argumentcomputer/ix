module

public import IxCK.Kernel.Model.FoldUJ
public import IxCK.Kernel.Model.StoreCompanionsU
public import IxCK.Kernel.Model.StoreRecShapeU
public import IxCK.Kernel.Model.StoreLate
public import IxCK.Kernel.Model.Inductives.NativeAt
public import IxCK.Kernel.Model.Inductives.DeclNativeRecLate
public import IxCK.Kernel.Model.Inductives.NativeLfp
import IxCK.Kernel.Model.Inductives.DeclNative
import IxCK.Kernel.Model.Inductives.BlockCover
import IxCK.Kernel.Model.Inductives.FixStageFormer
import IxCK.Kernel.Model.Inductives.FixStageTable
import IxCK.Kernel.Model.Inductives.FixCtorsLoop
import IxCK.Kernel.Model.Inductives.FixCtorCross
import IxCK.Kernel.Model.Inductives.FixData
import IxCK.Kernel.Model.Inductives.FixChainFacts
import IxCK.Kernel.Model.Inductives.FixAssemblyKit
import IxCK.Kernel.Model.Inductives.FixRealChains
import IxCK.Kernel.Model.Inductives.FixZeroField
import IxCK.Kernel.Model.Inductives.FixKit
import IxCK.Kernel.Model.Inductives.FormerZero
import IxCK.Kernel.Model.Inductives.SumStageFormer
import IxCK.Kernel.Model.Inductives.SumStageCtor
import IxCK.Kernel.Model.Inductives.SumData
import IxCK.Kernel.Model.Inductives.StructData
import IxCK.Kernel.Model.Annot.BitExtendTower
import IxCK.Kernel.Model.Annot.CanonCrest
import IxCK.Kernel.Verify.Inductives.FixParts

public section

/-!
# Coverage and uniform store invariants for direct native inductives and late recursors

Bridges the direct native no-recursor route and the standalone late-recursor route to the uniform
model invariant (`EnvModelUT`, `LfpCover`, `ThmValOk`, `EtaFamiliesClosed`) and uniform store
invariants (`RecKU`, `KCapCtors`, `StoreInv`, `ThmTyped`, `EtaTowers`, `TableBodies`, `RecShape`):

1. **Standalone late recursor (`DeclNativeRecLateRunJ`)**:
   * `declRecLateJ_cover` / `declRecLateJ_cover_empty`: transports `LfpCover mp ex`, `ThmValOk`,
     `ModelExt`, `NativeFamOk`, and `EtaFamiliesClosed` across a late recursor cons (yielding
     `EnvModelUT` when `ex = []`).
   * `declRecLateJ_recKU_kCap`: preserves `RecKU` and `KCapCtors` without needing `StoreInv`.

2. **1-member telescope-former native inductive with populated block metadata
   (`DeclNativeBlockNoRecRunJ`)**:
   * `nativeBlockCapsAt` / `nativeBlockCaps`: extends `nativeCapsAt` / `nativeCaps` with populated
     `all := [p.cvT.name]`, `ctors := p.ctors.map (·.1.name)`, `nparams := p.nP` while keeping
     every capability flag identical.
   * `declNativeBlockNoRecJ_core_cover` / `declNativeBlockNoRecJ_cover` /
     `declNativeBlockNoRecJ_cover_empty`: records the 1-member `nativeLfpDatum` via
     `EnvModelM.addLfp` and `LfpCover.addLfp` at the constructors' environment, then crosses the
     optional projection table cons, preserving `LfpCover`, `ThmValOk`, `ModelExt`, `NativeFamOk`,
     and `EtaFamiliesClosed` (yielding `EnvModelUT` when `ex = []`).
   * Store-fact preservation: `declNativeBlockNoRecRunJ_envExt`,
     `declNativeBlockNoRecRunJ_etaClosed`, `declNativeBlockNoRecJ_storeInv`,
     `declNativeBlockNoRecJ_thmTyped`, `declNativeBlockNoRecJ_recKU_kCap`,
     `declNativeBlockNoRecJ_etaTowers`, `declNativeBlockNoRecJ_tableBodies`,
     `declNativeBlockNoRecJ_recShape`, `declNativeBlockNoRecJ_storeFacts`.

3. **Alias-former / general `DeclNativeNoRecRunJ` (`nativeCapsAt`)**:
   * `declNativeNoRecJ_alias_cover`: transports `LfpCover mp ex` to
     `LfpCover mp₂ (p₀.cvT.name :: ex)` along with `ThmValOk`, `ModelExt`, `NativeFamOk`, and
     `EtaFamiliesClosed`.
   * `declNativeNoRecJ_recKU_kCap`: preserves `RecKU` and `KCapCtors`.
-/

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Open (StoreInv)
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Key LevelParam Level ConstantInfo ConstantVal RecRule
  RecFieldKind IndCaps InductiveShape NativeParts BinderMeta ProjTable
  EtaFamiliesClosed EnvExt openPisAtFvars projFnName projTableName)

universe w

variable {md : Ix.Kernel.Mode}

/-! ## Section 0: Shared model-extension and coverage-crossing helpers -/

section Helpers

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- A model extension keeps every stored key present. -/
theorem ModelExt.find_isSome {env₁ env₂ : Env md} {mp₁ : EnvModelM V μ env₁}
    {mp₂ : EnvModelM V μ env₂} (h : ModelExt mp₁ mp₂) :
    ∀ n, (env₁.find? n).isSome = true → (env₂.find? n).isSome = true := by
  induction h with
  | refl => exact fun _ hs => hs
  | step _ hfresh _ _ _ ih =>
    intro n hs
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (ih n hs)
    rw [Ix.Kernel.Env.find?_cons_of_fresh hfresh hci]
    rfl
  | swap _ hsome _ _ _ ih => exact fun n hs => hsome n (ih n hs)

/-- A model extension keeps the leaf valuation on every key present in the base environment. -/
theorem ModelExt.acval_of_isSome {env₁ env₂ : Env md} {mp₁ : EnvModelM V μ env₁}
    {mp₂ : EnvModelM V μ env₂} (h : ModelExt mp₁ mp₂) :
    ∀ n, (env₁.find? n).isSome = true → mp₂.base2.acval n = mp₁.base2.acval n := by
  induction h with
  | refl => exact fun _ _ => rfl
  | @step env₂' mp₂' c₀ A mp₃' hprev hfresh _ _ hac ih =>
    intro n hs
    have hne : n ≠ c₀.name := by
      intro heq
      have hs' := hprev.find_isSome n hs
      rw [heq, hfresh] at hs'
      exact nomatch hs'
    rw [hac, acvalWith_ne hne, ih n hs]
  | swap _ _ _ _ hac ih =>
    intro n hs
    rw [hac, ih n hs]

/-- Re-packaging a model at the same environment and leaf valuation preserves `ModelExt`. -/
theorem ModelExt.of_base {env₁ env₂ : Env md} {mp₁ : EnvModelM V μ env₁}
    {mp₂ mp₂' : EnvModelM V μ env₂} (h : ModelExt mp₁ mp₂) (hb : mp₂'.base2 = mp₂.base2) :
    ModelExt mp₁ mp₂' :=
  ModelExt.swap h (fun _ hs => hs) (fun _ _ hm => hm) (fun _ _ _ => rfl) (by rw [hb])

/-- If every `.projInfo` entry in `new` targets structure `T`, then any new projection slot
present in `⟨new ++ env.consts⟩` that was absent in `env` must target `T`. -/
theorem findProj?_append_at {new : List (ConstantInfo md)} {env : Env md} {T : Key md}
    (hproj : ∀ c ∈ new, ∀ tbl, c = .projInfo tbl → tbl.structName = T)
    (sn : Key md) (j : Nat) (entry : Ix.Kernel.ProjEntry md)
    (h0 : env.findProj? sn j = none)
    (h1 : (⟨new ++ env.consts⟩ : Env md).findProj? sn j = some entry) : sn = T := by
  induction new with
  | nil =>
    rw [List.nil_append] at h1
    rw [h0] at h1
    exact nomatch h1
  | cons c rest ih =>
    by_cases hci : ∃ tbl, c = .projInfo tbl
    · obtain ⟨tbl, rfl⟩ := hci
      by_cases hsn : tbl.structName = sn
      · rw [← hsn]
        exact hproj _ List.mem_cons_self tbl rfl
      · have hne : (ConstantInfo.projInfo tbl).name ≠ projTableName sn := by
          show projTableName tbl.structName ≠ projTableName sn
          intro heq
          exact hsn (Ix.Kernel.projTableName_inj heq)
        have h1' : (⟨rest ++ env.consts⟩ : Env md).findProj? sn j = some entry := by
          obtain ⟨tbl', hf', hj', hent⟩ := Ix.Kernel.Env.findProj?_some h1
          change ({ consts := ConstantInfo.projInfo tbl :: (⟨rest ++ env.consts⟩ : Env md).consts } : Env md).find?
            (projTableName sn) = some (.projInfo tbl') at hf'
          rw [Ix.Kernel.Env.find?_cons, if_neg hne] at hf'
          rw [hent]
          exact Ix.Kernel.Env.findProj?_of_table hf' hj'
        exact ih (fun c' hc' => hproj c' (List.mem_cons_of_mem _ hc')) h1'
    · have h1' : (⟨rest ++ env.consts⟩ : Env md).findProj? sn j = some entry := by
        obtain ⟨tbl', hf', hj', hent⟩ := Ix.Kernel.Env.findProj?_some h1
        change ({ consts := c :: (⟨rest ++ env.consts⟩ : Env md).consts } : Env md).find?
          (projTableName sn) = some (.projInfo tbl') at hf'
        have hne : c.name ≠ projTableName sn := by
          intro heq
          rw [Ix.Kernel.Env.find?_cons, if_pos heq] at hf'
          exact hci ⟨tbl', Option.some.inj hf'⟩
        rw [Ix.Kernel.Env.find?_cons, if_neg hne] at hf'
        rw [hent]
        exact Ix.Kernel.Env.findProj?_of_table hf' hj'
      exact ih (fun c' hc' => hproj c' (List.mem_cons_of_mem _ hc')) h1'

/-- `piBinders.2` commutes with `instantiateLevelParams`. -/
private theorem piBinders_snd_instantiateLevelParams (lps : List LevelParam) (us : List Level) :
    ∀ e : Expr md,
      (e.instantiateLevelParams lps us).piBinders.2 =
        e.piBinders.2.instantiateLevelParams lps us
  | .forallE _ b _ => by
    simp only [Expr.instantiateLevelParams, Expr.piBinders]
    exact piBinders_snd_instantiateLevelParams lps us b
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _
  | .lit _ | .proj _ _ _ => rfl

/-- If `e.piBinders.2` is neither a sort nor a bound variable, the same holds after
`instantiate1`. -/
private theorem piBinders_snd_instantiate1 (a : Expr md) :
    ∀ (e : Expr md) (k : Nat),
      (∀ s, e.piBinders.2 ≠ .sort s) →
      (∀ i, e.piBinders.2 ≠ .bvar i) →
      (∀ s, (e.instantiate1 a k).piBinders.2 ≠ .sort s) ∧
      (∀ i, (e.instantiate1 a k).piBinders.2 ≠ .bvar i)
  | .forallE _ b _, k, hns, hnb => by
    simp only [Expr.instantiate1, Expr.piBinders] at hns hnb ⊢
    exact piBinders_snd_instantiate1 a b (k + 1) hns hnb
  | .bvar j, _, _, hnb => absurd rfl (hnb j)
  | .sort s, _, hns, _ => absurd rfl (hns s)
  | .fvar _ _, _, _, _ | .const _ _, _, _, _ | .app _ _, _, _, _ | .lam _ _ _, _, _, _
  | .letE _ _ _ _, _, _, _ | .lit _, _, _, _ | .proj _ _ _, _, _, _ =>
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- If `e.piBinders.2` is neither a sort nor a bound variable, the same holds after
`instPisWith`. -/
private theorem piBinders_snd_instPisWith :
    ∀ (ds : List (Expr md)) (e ty : Expr md),
      Ix.Kernel.instPisWith ds e = some ty →
      (∀ s, e.piBinders.2 ≠ .sort s) →
      (∀ i, e.piBinders.2 ≠ .bvar i) →
      (∀ s, ty.piBinders.2 ≠ .sort s) ∧ (∀ i, ty.piBinders.2 ≠ .bvar i)
  | [], e, ty, h, hns, hnb => by
    obtain rfl := Option.some.inj h
    exact ⟨hns, hnb⟩
  | a :: ds, .forallE _ b _, ty, h, hns, hnb => by
    simp only [Ix.Kernel.instPisWith] at h
    simp only [Expr.piBinders] at hns hnb
    have ⟨hns', hnb'⟩ := piBinders_snd_instantiate1 a b 0 hns hnb
    exact piBinders_snd_instPisWith ds (b.instantiate1 a 0) ty h hns' hnb'
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _ _, _, h, _, _ | _ :: _, .sort _, _, h, _, _
  | _ :: _, .const _ _, _, h, _, _ | _ :: _, .app _ _, _, h, _, _ | _ :: _, .lam _ _ _, _, h, _, _
  | _ :: _, .letE _ _ _ _, _, h, _, _ | _ :: _, .lit _, _, h, _, _ | _ :: _, .proj _ _ _, _, h, _, _ =>
    nomatch h

/-- Pure syntactic criterion for `¬ cv.HasInstSort`: if the body of `cv.type` after stripping all
leading `Π` binders is neither `.sort _` nor `.bvar _`, no level/argument instantiation can turn it
into a sort. -/
theorem not_hasInstSort_of_piBinders_head {cv : ConstantVal md}
    (hns : ∀ s, cv.type.piBinders.2 ≠ .sort s)
    (hnb : ∀ i, cv.type.piBinders.2 ≠ .bvar i) :
    ¬ cv.HasInstSort := by
  rintro ⟨us, ds, ty, s, hinst, hty⟩
  have hns' : ∀ s', (cv.type.instantiateLevelParams cv.levelParams us).piBinders.2 ≠ .sort s' := by
    rw [piBinders_snd_instantiateLevelParams]
    cases h : cv.type.piBinders.2 with
    | sort u => exact absurd h (hns u)
    | _ => intro s' heq; exact nomatch heq
  have hnb' : ∀ i, (cv.type.instantiateLevelParams cv.levelParams us).piBinders.2 ≠ .bvar i := by
    rw [piBinders_snd_instantiateLevelParams]
    cases h : cv.type.piBinders.2 with
    | bvar j => exact absurd h (hnb j)
    | _ => intro i heq; exact nomatch heq
  exact (piBinders_snd_instPisWith ds _ ty hinst hns' hnb').1 s hty

/-- **Coverage across an extension that may also cons a projection table at `T`**, provided
no stored constant in `env` mentions `.proj T _`. -/
theorem lfpCover_append_at {env env' : Env md} {new : List (ConstantInfo md)} {T : Key md}
    (mp : EnvModelM V μ env) (mpX : EnvModelM V μ env') {ex ex' : List (Key md)}
    (henv : env'.consts = new ++ env.consts)
    (hfwd : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    (hproj : ∀ c ∈ new, ∀ tbl, c = .projInfo tbl → tbl.structName = T)
    (hnp : ∀ j, NoProjEnv env T j)
    (hag : ∀ n, (env.find? n).isSome = true → mpX.base2.acval n = mp.base2.acval n)
    (hex : ∀ n ∈ ex, n ∈ ex')
    (hex' : ∀ n ∈ ex', n ∈ ex ∨ env.find? n = none)
    (hind : ∀ c ∈ new, ∀ cv caps, c = .indInfo cv caps → cv.HasInstSort → c.name ∈ ex')
    (hhead : ∀ c ∈ new, ∀ C, (ctorEntry C c).isSome = true →
      C ∈ ex ∨ env.find? C = none ∨
        ∃ cv caps, env.find? C = some (.indInfo cv caps) ∧ caps.all = []) :
    ∃ mk : EnvModelM V μ env', mk.base2 = mpX.base2 ∧ mk.lfpBlocks = mp.lfpBlocks ∧
      (LfpCover mp ex → LfpCover mk ex') := by
  obtain ⟨cs⟩ := env'
  simp only at henv
  subst henv
  have hbound := Ix.Kernel.Semantics.envWF_constsBound mp.base2.wf
  have hden : ∀ (ψ : LevelParam → Nat) (d : Nat) (e : Expr md), ConstsBound env e →
      (∀ j, Expr.NoProjAt T j e) →
      ∀ {ea : AnnotTerm}, denoteMeta mp.base2.acval env ψ d e = some ea →
        denoteMeta mpX.base2.acval ⟨new ++ env.consts⟩ ψ d e = some ea := by
    intro ψ d e hcb hno ea h
    refine denoteMeta_envExtend_mono_at (T := T) (fun hf => hfwd _ _ hf)
      ⟨natLitSupported_mono_of_keep hfwd, strLitSupported_mono_of_keep hfwd⟩
      (findProj?_append_at hproj) d e hcb hno ?_
    rw [denoteMeta_acval_congr (env := env) hag]
    exact h
  have hcanonNoProj : ∀ {ty A : Expr md}, (∀ j, Expr.NoProjAt T j ty) → CanonOf ty A →
      ∀ j, Expr.NoProjAt T j A := by
    intro ty A hno hA j
    let dummyTbl : ProjTable md := ⟨T, [], 0, T, 0, .zero, #[], [], 0⟩
    have hcr : ConsCrossAt (.projInfo dummyTbl) ty := fun tbl heq i => by
      obtain rfl := ConstantInfo.projInfo.inj heq
      exact hno i
    exact canonOf_consCrossAt hcr hA dummyTbl rfl j
  have hok := mp.lfp_ok_transport (acval' := mpX.base2.acval)
    (fun n ci hf _ => hfwd n ci hf) (fun n _ hf _ => hag n (by rw [hf]; rfl))
    (fun _ _ _ hf ψ _ hta =>
      have hm := Ix.Kernel.Semantics.Env.find?_mem hf
      hden ψ 0 _ (hbound _ hm).1 (fun j => (hnp j).type _ hm) hta)
    (fun _ _ _ _ hf ψ _ hta =>
      have hm := Ix.Kernel.Semantics.Env.find?_mem hf
      hden ψ 0 _ (hbound _ hm).1 (fun j => (hnp j).type _ hm) hta)
    (fun _ _ hf _ _ hA ψ d _ hta =>
      have hm := Ix.Kernel.Semantics.Env.find?_mem hf
      hden ψ d _ (canonOf_constsBound (hbound _ hm).1 hA)
        (hcanonNoProj (fun j => (hnp j).type _ hm) hA) hta)
  refine ⟨{ mpX with lfpBlocks := mp.lfpBlocks, lfp_ok := hok }, rfl, rfl, fun hc => ?_⟩
  refine hc.ext rfl hfwd ?_ hex' ?_
  · intro n cv caps hf hs hn _
    rw [find?_append] at hf
    cases hnew : new.find? (·.name == n) with
    | some c =>
      rw [hnew] at hf
      obtain rfl := Option.some.inj hf
      have hmem := List.mem_of_find?_eq_some hnew
      have hname : (ConstantInfo.indInfo cv caps).name = n := by
        simpa using List.find?_some hnew
      exact absurd (hname ▸ hind _ hmem cv caps rfl hs) hn
    | none =>
      rw [hnew] at hf
      exact ⟨hf, fun h' => hn (hex n h')⟩
  · intro C hC hCex hall
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hC
    refine nestContainer_congr (by rw [hfwd _ _ hci, hci]) fun n => ?_
    simp only [ctorLook]
    cases hn : env.find? n with
    | some c => rw [hfwd _ _ hn]
    | none =>
      rw [find?_append, hn, Option.or_none]
      cases hnew : new.find? (·.name == n) with
      | none => rfl
      | some c =>
        have hmem := List.mem_of_find?_eq_some hnew
        simp only [Option.bind_some, Option.bind_none]
        cases hent : ctorEntry C c with
        | none => rfl
        | some _ =>
          rcases hhead c hmem C (by rw [hent]; rfl) with h' | h' | ⟨cv, caps, hf, hnil⟩
          · exact absurd h' hCex
          · rw [h'] at hci; exact nomatch hci
          · exact absurd hnil (hall cv caps hf)

end Helpers

/-! ## Section 1: Standalone late recursor (`DeclNativeRecLateRunJ`) -/

section RecLate

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **Standalone late recursor preserves coverage, theorem values, family data, and η-closure**,
at an arbitrary exemption list `ex`. -/
theorem declRecLateJ_cover {env env₂ : Env md} {ex : List (Key md)}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp ex)
    (hE : EtaFamiliesClosed env) {fam : NativeFam md} (hfam : NativeFamOk mp fam)
    {cvR : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (h : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧ LfpCover mp₂ ex ∧ ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      EtaFamiliesClosed env₂ := by
  obtain ⟨mp₃, hext₃⟩ := declNativeRecLateJ V judgeFrames_rulesJ
    (fun m => judgeSound_rulesJ_of m) (fun m φ => sortClaim_rulesJ_of m φ) mp hE hfam h
  have hExtEnv := declNativeRecLateRunJ_envExt h
  have hE₂ := declNativeRecLateRunJ_etaClosed hE h
  obtain ⟨elim, large, pR, cvRa, rhss, -, -, -, -, -, -, -, -, -, henv⟩ := h
  obtain ⟨mp₂, hb₂, -, hcov₂⟩ := lfpCover_append mp mp₃
    (new := [.recInfo cvRa pR.majorIdx pR.rulePrefix
      (Ix.Kernel.sumRules env.find? cvRa.name pR.nP pR.majorIdx pR.rulePrefix cvRa.type
        fam.ctorsA rhss)])
    (by rw [henv]; rfl)
    (fun _ _ hf => hExtEnv.find hf)
    (fun c hc tbl heq => by
      obtain rfl := List.mem_singleton.mp hc
      exact nomatch heq)
    hext₃.acval_of_isSome
    (fun _ hx => hx)
    (fun _ hx => Or.inl hx)
    (fun c hc _ _ heq => by
      obtain rfl := List.mem_singleton.mp hc
      exact nomatch heq)
    (fun c hc _ hce => by
      obtain rfl := List.mem_singleton.mp hc
      exact nomatch hce)
  have hext : ModelExt mp mp₂ := hext₃.of_base hb₂
  exact ⟨mp₂, hT.of_ext hext, hcov₂ hcov, hext, fun _ hf => hf.ext hext, hE₂⟩

/-- Specialization of `declRecLateJ_cover` at `ex = []`, preserving `EnvModelUT`. -/
theorem declRecLateJ_cover_empty {env env₂ : Env md}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp [])
    (hE : EtaFamiliesClosed env) {fam : NativeFam md} (hfam : NativeFamOk mp fam)
    {cvR : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (h : DeclNativeRecLateRunJ rulesJ env fam cvR mI rP rules env₂) :
    EnvModelUT V μ env₂ := by
  obtain ⟨mp₂, hT₂, hcov₂, -, -, hE₂⟩ := declRecLateJ_cover mp hT hcov hE hfam h
  exact ⟨⟨mp₂, hT₂, hcov₂⟩, hE₂⟩

/-- **Standalone late recursor preserves `RecKU` and `KCapCtors`** (model-free, no `StoreInv`
needed). -/
theorem declRecLateJ_recKU_kCap {J : Judgements md} {env env₂ : Env md}
    {fam : NativeFam md} {cvR : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (h : DeclNativeRecLateRunJ J env fam cvR mI rP rules env₂)
    (hKU : RecKU env) (hKCap : KCapCtors env) :
    RecKU env₂ ∧ KCapCtors env₂ := by
  have hext := declNativeRecLateRunJ_envExt h
  refine ⟨recKU_step hKU hext.find ?_,
    kCapCtors_step hKCap (nativeRecLate_newSat (fun _ _ _ _ _ _ heq => nomatch heq) h)⟩
  obtain ⟨_, _, pR, cvRa, rhss, hpR, -, -, -, -, hst, -, -, hRec, henv⟩ := h
  obtain ⟨hfT, hctor, -, -⟩ := hst.atRec hpR
  intro n cv mI' rP' rules' hf hn0
  rw [henv, Ix.Kernel.Env.find?_cons] at hf
  split at hf
  · obtain ⟨-, -, -, hrules⟩ := ConstantInfo.recInfo.inj (Option.some.inj hf)
    subst hrules
    refine ⟨fun r hr hk => ?_, fun _ r hr hk => ?_⟩
    · have hk0 : Ix.Kernel.recRuleKOf env.find? r.ctor = true := by
        rw [← (Ix.Kernel.sumRules_bits hr).1]; exact hk
      rw [hk, recRuleKOf_true_mono hext.find hk0]
    · have hk0 : Ix.Kernel.recRuleKOf env.find? r.ctor = true := by
        rw [← (Ix.Kernel.sumRules_bits hr).1]; exact hk
      obtain ⟨j, cA, rhs, hj, -, rfl⟩ := Ix.Kernel.sumRules_getElem? hr
      obtain ⟨hfC, -, cbs, es, hres, -⟩ := hctor j cA hj
      have hk0' : Ix.Kernel.recRuleKOf env.find? cA.1.name = true := hk0
      obtain ⟨cvj, cnP, T, us, cvT, caps, hcj, hhead, hfT', hK⟩ := Ix.Kernel.recRuleKOf_inv hk0'
      rw [hfC] at hcj
      obtain ⟨rfl, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hcj)
      rw [family_of_residual hres] at hhead
      injection hhead with hTe _
      subst hTe
      rw [hfT] at hfT'
      obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT')
      obtain ⟨c, hc⟩ := nativeCapsAt_ruleK hK
      have hlen : fam.ctorsA.length ≤ 1 := by
        rw [hst.lenA]
        have hc' : fam.p.ctors = [c] := hc
        simp [hc']
      exact eq_singleton_of_length_le_one (Nat.le_trans sumRules_length_le hlen) hr
  · rw [hn0] at hf
    exact nomatch hf

end RecLate

/-! ## Section 2: 1-member telescope-former native inductive with populated block metadata -/

/-- Capability record for a 1-member direct native inductive with populated block metadata
(`all`, `ctors`, `nparams`), agreeing with `nativeCapsAt` on all reduction/capability flags. -/
@[expose] def nativeBlockCapsAt (p : InductiveShape md) (isRec : Bool) : IndCaps md :=
  { Ix.Kernel.nativeCapsAt p isRec with
    all := [p.cvT.name]
    ctors := p.ctors.map (·.1.name)
    nparams := p.nP }

/-- Capability record at a completed `NativeParts` with populated block metadata. -/
@[expose] def nativeBlockCaps (p : NativeParts md) : IndCaps md :=
  nativeBlockCapsAt p.toInductiveShape (Ix.Kernel.nativeIsRec p.kinds)

@[simp] theorem nativeBlockCapsAt_eta (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).eta = (Ix.Kernel.nativeCapsAt p isRec).eta := rfl
@[simp] theorem nativeBlockCapsAt_etaCtor (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).etaCtor = (Ix.Kernel.nativeCapsAt p isRec).etaCtor := rfl
@[simp] theorem nativeBlockCapsAt_etaParams (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).etaParams = (Ix.Kernel.nativeCapsAt p isRec).etaParams := rfl
@[simp] theorem nativeBlockCapsAt_etaFields (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).etaFields = (Ix.Kernel.nativeCapsAt p isRec).etaFields := rfl
@[simp] theorem nativeBlockCapsAt_unitlike (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).unitlike = (Ix.Kernel.nativeCapsAt p isRec).unitlike := rfl
@[simp] theorem nativeBlockCapsAt_unitParams (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).unitParams = (Ix.Kernel.nativeCapsAt p isRec).unitParams := rfl
@[simp] theorem nativeBlockCapsAt_ruleK (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).ruleK = (Ix.Kernel.nativeCapsAt p isRec).ruleK := rfl
@[simp] theorem nativeBlockCapsAt_sortZ (p : InductiveShape md) (isRec : Bool) :
    (nativeBlockCapsAt p isRec).sortZ = (Ix.Kernel.nativeCapsAt p isRec).sortZ := rfl

theorem nativeBlockCaps_eq (p : NativeParts md) :
    nativeBlockCaps p =
      { Ix.Kernel.nativeCaps p with
        all := [p.cvT.name]
        ctors := p.ctors.map (·.1.name)
        nparams := p.nP } := rfl

theorem nativeBlockCaps_single {p : NativeParts md} {c : ConstantVal md × Nat}
    (hc : p.ctors = [c]) :
    nativeBlockCaps p =
      { Ix.Kernel.nativeCaps p with
        all := [p.cvT.name]
        ctors := [c.1.name]
        nparams := p.nP } := by
  simp [nativeBlockCaps_eq, hc]

/-- **1-member telescope-former native inductive without recursors, with populated block metadata**:
identical to `DeclNativeNoRecRunJ` except using `nativeBlockCapsAt` and storing the telescope
former `cvTa` directly (`cvS = cvTa`). -/
@[expose] def DeclNativeBlockNoRecRunJ (J : Judgements md) (env : Env md) (p₀ : NativeParts md)
    (env₂ : Env md) : Prop :=
  (p₀.ctors.map (·.1.name)).Nodup ∧
  ∃ (isRec : Bool) (env₁ : Env md) (cvTa : ConstantVal md) (p₁ : InductiveShape md)
    (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat))
    (sortss : List (List Level)) (kinds : List (List RecFieldKind))
    (tfvs : List (Expr md)) (trest : Expr md) (isorts : List Level),
    SumIndRunJ J env p₀.toInductiveShape (fun p₁ => nativeBlockCapsAt p₁ isRec) env₁ cvTa p₁ ∧
    env₁ = ⟨.indInfo cvTa (nativeBlockCapsAt p₁ isRec) :: env.consts⟩ ∧
    p = (p₀.complete p₁).withKinds kinds ∧
    SumCtorsRunJ J env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large
      cvTa p.ctors ctorsA sortss ∧
    Ix.Kernel.classifyFixKinds (m := Ix.Kernel.CheckM md) p.cvT.name p.cvT.levelParams p.nP p.nIdx
      ctorsA = .ok kinds ∧
    nativeBlockCaps p = nativeBlockCapsAt p₁ isRec ∧
    openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest) ∧
    FieldSortsJ J env₁ true false p.resSort p.nP (tfvs.drop p.nP) [] p.nIdx isorts ∧
    Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA p.kinds = true ∧
    Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
      (Ix.Kernel.consSumCtors p.nP ctorsA env₁) = .ok env₂

section NativeBlock

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- `EtaLaw` and `UnitLaw` only depend on the 8 capability/reduction fields, so they agree
between `nativeBlockCaps p` and `nativeCaps p`. -/
private theorem capsLawsAt_nativeBlock {env : Env md} (m : EnvModel V env)
    (p : NativeParts md) (cvTa : ConstantVal md)
    (h : CapsLawsAt m p.cvT.name cvTa (Ix.Kernel.nativeCaps p)) :
    CapsLawsAt m p.cvT.name cvTa (nativeBlockCaps p) :=
  ⟨fun he hfam φ' => h.1 he hfam φ', fun hu φ' => h.2 hu φ'⟩

private theorem indCapsWF_nativeBlock {p : NativeParts md} {cvTa : ConstantVal md}
    (h : Ix.Kernel.IndCapsWF (.indInfo cvTa (Ix.Kernel.nativeCaps p))) :
    Ix.Kernel.IndCapsWF (.indInfo cvTa (nativeBlockCaps p)) :=
  Ix.Kernel.IndCapsWF.of_caps
    (fun hu => (h cvTa (Ix.Kernel.nativeCaps p) rfl).1 hu)
    (fun he => (h cvTa (Ix.Kernel.nativeCaps p) rfl).2 he)

private theorem levelParam_nodup_to_list : ∀ {l : List LevelParam},
    Ix.Kernel.LevelParam.nodup l = true → l.Nodup
  | [], _ => .nil
  | a :: as, h => by
    simp only [Ix.Kernel.LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : a ∉ as := by
      intro hmem
      have hct : as.contains a = true := List.contains_iff_mem.mpr hmem
      rw [h.1] at hct
      exact nomatch hct
    exact List.nodup_cons.mpr ⟨hnot, levelParam_nodup_to_list h.2⟩

/-- Real constructor field chains agree with the fixed-point family's X-chains. -/
private theorem declNativeBlockNoRecJ_real_chains {env envI : Env md}
    {mpI₀_base : EnvModel V envI} {mpI : EnvModelM V μ envI}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ksF : Nat → List RecFieldKind}
    {idxF₀ idxF : Nat → List (Expr md)}
    {dsF₀ dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF₀ esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {srcsF₀ srcsF : Nat → List (Option Nat)}
    {fvsPF₀ fvsPF xFvsF₀ xFvsF : Nat → List (Expr md)}
    {xrestF₀ xrestF : Nat → Expr md}
    {eissF₀ eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF₀ tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    (hlenIds : ∀ ψ, (((ppsAll ψ).drop p.nP).map (·.2.2)).length = p.nIdx)
    (hlenPps : ∀ ψ, (ppsAll ψ).length = p.nP + (((ppsAll ψ).drop p.nP).map (·.2.2)).length)
    (hIdx : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      IdxOk (uAV ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)) ∧
        FieldsValid ρp (((ppsAll ψ).drop p.nP).map (·.2.2)))
    (hcf₀ : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      FixCtorDataI mpI₀_base env p.cvT.name p.cvT.levelParams cA.1 p.nP cA.2 p.nIdx p.resSort
        p.isProp p.large (idxF₀ j) (dsF₀ j) (esF₀ j) (srcsF₀ j) (ksF j) (fvsPF₀ j) (xFvsF₀ j)
        (xrestF₀ j) (eissF₀ j) (tssF₀ j))
    (hcf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      FixCtorDataI mpI.base2 env p.cvT.name p.cvT.levelParams cA.1 p.nP cA.2 p.nIdx p.resSort
        p.isProp p.large (idxF j) (dsF j) (esF j) (srcsF j) (ksF j) (fvsPF j) (xFvsF j)
        (xrestF j) (eissF j) (tssF j))
    (hident : ∀ j cA, ctorsA[j]? = some cA →
      idxF j = idxF₀ j ∧ (∀ ψ, esF j ψ = esF₀ j ψ) ∧ (∀ ψ, eissF j ψ = eissF₀ j ψ) ∧
      (∀ ψ, tssF j ψ = tssF₀ j ψ) ∧
      ∀ ψ i, i < cA.2 → (ksF j).getD i .ordinary ≠ .recursive →
        (ksF j).getD i .ordinary ≠ .reflexive →
        ((dsF j ψ).getD (p.nP + i) default).2.2 = ((dsF₀ j ψ).getD (p.nP + i) default).2.2)
    (hleafT_I : ∀ ψ, mpI.base2.acval p.cvT.name ψ
      = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) (((ppsAll ψ).drop p.nP).map (·.2.2))
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
    (hleafClosed : ∀ ψ, Term.bvarsBelow 0 (nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ)
      (((ppsAll ψ).drop p.nP).map (·.2.2)) (rssOfK ksF ctorsA.length)
      (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
      (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
      (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
      (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))).erase)
    (hC₀ : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (ksF j) (tssF₀ j ψ) (((dsF₀ j ψ).drop p.nP).map (·.2.2)) (eissF₀ j ψ) (esF₀ j ψ))
    (hC : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (ksF j) (tssF j ψ) (((dsF j ψ).drop p.nP).map (·.2.2)) (eissF j ψ) (esF j ψ))
    (hX₀ : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))) :
    ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainsRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
          (((ppsAll ψ).drop p.nP).map (·.2.2)).length (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
        (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)) := by
  intro ψ ρp hρp
  have hlenFss₀ : (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)).length
      = ctorsA.length := by rw [fssOfR_length, fixCtorDataList_length]
  have hlenEss₀ : (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)).length
      = ctorsA.length := by rw [essOfR_length, fixCtorDataList_length]
  have hlenFss : (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).length
      = ctorsA.length := by rw [fssOfR_length, fixCtorDataList_length]
  refine ⟨by rw [hlenFss₀, hlenFss], by rw [hlenEss₀, hlenFss], fun j hj => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · rw [hlenFss] at hj
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    rw [essOfR_fixCtorDataList_getD hjA, hlenIds]; exact (hcf₀ j cA hjA).lenE ψ
  · rw [hlenFss] at hj
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    rw [fssOfR_fixCtorDataList_getD hjA, fssOfR_fixCtorDataList_getD hjA]
    simp [(hcf₀ j cA hjA).len ψ, (hcf j cA hjA).len ψ]
  · rw [hlenFss] at hj
    obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    rw [rssOfK_getD hj, eissOfR_fixCtorDataList_getD hjA, tlssOfR_fixCtorDataList_getD hjA,
      fssOfR_fixCtorDataList_getD hjA, fssOfR_fixCtorDataList_getD hjA]
    have hC₀j := hC₀ j cA hjA ψ ρp hρp
    have hCj := hC j cA hjA ψ ρp hρp
    have hlenD := (hcf j cA hjA).len ψ
    have hlenD₀ := (hcf₀ j cA hjA).len ψ
    refine chainRealI_of (hIdx ψ ρp hρp).1 hC₀j (by simp [hlenD]) (fun i hi => hCj.nb i hi)
      (fun i hi hnr => ?_) (fun i hi hr as as' hlenA hrel hsp' => ?_)
    · rw [drop_map_getD hlenD hi, drop_map_getD hlenD₀ hi]
      exact (hident j cA hjA).2.2.2.2 ψ i hi
        (fun hk => hnr ⟨Nat.le_add_right _ _, Or.inl (by rwa [Nat.add_sub_cancel_left])⟩)
        (fun hk => hnr ⟨Nat.le_add_right _ _, Or.inr (by rwa [Nat.add_sub_cancel_left])⟩)
    · have hnbT : ∀ k d, ((tssF₀ j ψ).getD i [])[k]? = some d →
          NoBVar (exclP (fun q => recAt p.nP (ksF j) q ∧ q < p.nP + as.length)
            (p.nP + as.length + k)) d.2.2 := by rw [hlenA]; exact hC₀j.nbT i hi hr
      have hnbE : ∀ E ∈ (eissF₀ j ψ).getD i [],
          NoBVar (exclP (fun q => recAt p.nP (ksF j) q ∧ q < p.nP + as.length)
            (p.nP + as.length + ((tssF₀ j ψ).getD i []).length)) E := by
        rw [hlenA]; exact hC₀j.nbE i hi hr
      have hfitS : SlotFit (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
          ((tssF₀ j ψ).getD i []) ((eissF₀ j ψ).getD i []) as :=
        slotFit_congr_shadow hrel hnbT hnbE ((hC₀j.gr i hi as' hsp').2.2 hr)
      have hk := hr.2; rw [Nat.add_sub_cancel_left] at hk
      rcases hk with hk | hk
      · have hnone := (hcf₀ j cA hjA).tssNone ψ i (by rw [hk]; intro h; cases h)
        rw [drop_map_getD hlenD hi, (hcf j cA hjA).recEntry ψ i hk hi, hleafT_I ψ,
          (hident j cA hjA).2.2.1 ψ, hnone, slotSet_nil]
        rw [hnone] at hfitS
        obtain ⟨-, hspE⟩ := SlotFit.fin hfitS
        have := fixLeafApp (nP := p.nP) (hlenPps ψ) (hX₀ ψ ρp hρp) hρp
          (A := nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ)
            (((ppsAll ψ).drop p.nP).map (·.2.2)) (rssOfK ksF ctorsA.length)
            (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
            (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
            (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
            (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
          (fun σ => interp_closed V (hleafClosed ψ) σ _) (as := as)
          (Eis := (eissF₀ j ψ).getD i []) hspE
        rwa [hlenA] at this
      · rw [drop_map_getD hlenD hi, (hcf j cA hjA).reflEntry ψ i hk hi, hleafT_I ψ,
          (hident j cA hjA).2.2.1 ψ, (hident j cA hjA).2.2.2.1 ψ]
        unfold slotSet
        refine Ix.Kernel.Semantics.interp_mkPisAV_piTele (v := p.resSort.eval ψ) (acc := [])
          (fun d hd => (hcf₀ j cA hjA).tssBits ψ i d hd) ?_
        intro bs hsp
        rw [List.nil_append, ← consList_append]
        obtain ⟨-, hspE⟩ := hfitS.2.2 bs hsp
        have hlenAB : (as ++ bs).length = i + ((tssF₀ j ψ).getD i []).length := by
          rw [List.length_append, hlenA, hsp.length_eq, List.length_map]
        have := fixLeafApp (nP := p.nP) (hlenPps ψ) (hX₀ ψ ρp hρp) hρp
          (A := nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ)
            (((ppsAll ψ).drop p.nP).map (·.2.2)) (rssOfK ksF ctorsA.length)
            (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
            (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
            (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
            (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
          (fun σ => interp_closed V (hleafClosed ψ) σ _) (as := as ++ bs)
          (Eis := (eissF₀ j ψ).getD i []) hspE
        rwa [hlenAB, ← Nat.add_assoc] at this

/-- Steps A and B: transport `LfpCover` from `env` to the constructors' environment `envC` and
record the 1-member `nativeLfpDatum`, removing `p.cvT.name` from the exemptions. -/
private theorem declNativeBlockNoRecJ_lfp_cover {env envI envC : Env md} {ex : List (Key md)}
    {p : NativeParts md} {cvTa : ConstantVal md} {ctorsA : List (ConstantVal md × Nat)}
    {bsT : List (Expr md × BinderMeta)}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ksF : Nat → List RecFieldKind}
    {idxF₀ idxF : Nat → List (Expr md)}
    {dsF₀ dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF₀ esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {srcsF₀ srcsF : Nat → List (Option Nat)}
    {fvsPF₀ fvsPF xFvsF₀ xFvsF : Nat → List (Expr md)}
    {xrestF₀ xrestF : Nat → Expr md}
    {eissF₀ eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF₀ tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    {mpI₀_base : EnvModel V envI}
    (hIeq : envI = ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩)
    (hCeq : envC = Ix.Kernel.consSumCtors p.nP ctorsA envI)
    (mp : EnvModelM V μ env) (hcov : LfpCover mp ex)
    (mpC₀ : EnvModelM V μ envC) (hextIC₀ : ModelExt mp mpC₀)
    (hTname : cvTa.name = p.cvT.name) (hlpsT : cvTa.levelParams = p.cvT.levelParams)
    (hndTa : cvTa.levelParams.Nodup) (hTfresh : env.find? cvTa.name = none)
    (hTfresh' : env.find? p.cvT.name = none)
    (hstripT : cvTa.type.stripPis (p.nP + p.nIdx) = some (bsT, .sort p.resSort))
    (hctorsNamesEq : ctorsA.map (·.1.name) = p.ctors.map (·.1.name))
    (hfreshC_I : ∀ c ∈ ctorsA, envI.find? c.1.name = none)
    (hfT_C : envC.find? p.cvT.name = some (.indInfo cvTa (nativeBlockCaps p)))
    (hFD : FormerData mp.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll)
    (hFD_C : FormerData mpC₀.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll)
    (hcf₀ : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      FixCtorDataI mpI₀_base env p.cvT.name p.cvT.levelParams cA.1 p.nP cA.2 p.nIdx p.resSort
        p.isProp p.large (idxF₀ j) (dsF₀ j) (esF₀ j) (srcsF₀ j) (ksF j) (fvsPF₀ j) (xFvsF₀ j)
        (xrestF₀ j) (eissF₀ j) (tssF₀ j))
    (hcf_C : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      FixCtorFactsAt mpC₀.base2 env p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp
        p.large idxF dsF esF srcsF ksF fvsPF xFvsF xrestF eissF tssF j cA)
    (hident : ∀ j cA, ctorsA[j]? = some cA →
      idxF j = idxF₀ j ∧ (∀ ψ, esF j ψ = esF₀ j ψ) ∧ (∀ ψ, eissF j ψ = eissF₀ j ψ) ∧
      (∀ ψ, tssF j ψ = tssF₀ j ψ) ∧
      ∀ ψ i, i < cA.2 → (ksF j).getD i .ordinary ≠ .recursive →
        (ksF j).getD i .ordinary ≠ .reflexive →
        ((dsF j ψ).getD (p.nP + i) default).2.2 = ((dsF₀ j ψ).getD (p.nP + i) default).2.2)
    (hlenIds : ∀ ψ, (((ppsAll ψ).drop p.nP).map (·.2.2)).length = p.nIdx)
    (hC₀ : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (ksF j) (tssF₀ j ψ) (((dsF₀ j ψ).drop p.nP).map (·.2.2)) (eissF₀ j ψ) (esF₀ j ψ))
    (hX₀ : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
    (hreal : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainsRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
          (((ppsAll ψ).drop p.nP).map (·.2.2)).length (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
        (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
    (hframes : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ ↔
          Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ) ∧
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ →
          FieldsOkB (p.resSort.eval ψ) ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          FieldsValid ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          (∀ bs : List V, SpineFit ρ (((dsF j ψ).drop p.nP).map (·.2.2)) bs →
            (∀ E ∈ esF j ψ, WellDenotedV V (consList bs ρ) E) ∧
            SpineFit ρ (((ppsAll ψ).drop p.nP).map (·.2.2)) (idxValsAt ρ (esF j ψ) bs))))
    (hleafT_C : ∀ ψ, mpC₀.base2.acval p.cvT.name ψ
      = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) (((ppsAll ψ).drop p.nP).map (·.2.2))
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
    (hleafC_C : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA → ∀ ψ,
      mpC₀.base2.acval cA.1.name ψ
      = sumMkAV (p.resSort.eval ψ) j (dsF j ψ) (((dsF j ψ).drop p.nP).map (·.2.2))
          (uChains (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)))) :
    ∃ mpC : EnvModelM V μ envC,
      mpC.base2 = mpC₀.base2 ∧
      LfpCover mpC (ex.filter (· ≠ p.cvT.name)) ∧
      ModelExt mp mpC := by
  have hfwdC : ∀ n ci, env.find? n = some ci → envC.find? n = some ci := by
    intro n ci hf
    have h1 : envI.find? n = some ci := by
      rw [hIeq]; exact Ix.Kernel.Env.find?_cons_of_fresh hTfresh hf
    have hnot : n ∉ ctorsA.map (·.1.name) := by
      intro hm
      obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hm
      have hfr := hfreshC_I c hc
      rw [hcn, h1] at hfr
      exact nomatch hfr
    rw [hCeq, consSumCtors_find?_of_not_mem hnot]
    exact h1
  have henvC_consts : envC.consts
      = ((ctorsA.map fun c => ConstantInfo.ctorInfo c.1 p.nP c.2).reverse ++
          [.indInfo cvTa (nativeBlockCaps p)]) ++ env.consts := by
    rw [hCeq, consSumCtors_consts, hIeq]
    simp [List.append_assoc]
  obtain ⟨mpC₁, hbC₁, -, hcovC₁⟩ := lfpCover_append mp mpC₀ (ex' := p.cvT.name :: ex)
    henvC_consts hfwdC
    (fun c hc tbl heq => by
      rcases List.mem_append.mp hc with h1 | h1
      · obtain ⟨cA, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
      · obtain rfl := List.mem_singleton.mp h1; exact nomatch heq)
    hextIC₀.acval_of_isSome
    (fun _ hx => List.mem_cons_of_mem _ hx)
    (fun n hn => by
      rcases List.mem_cons.mp hn with rfl | hx
      · exact Or.inr hTfresh'
      · exact Or.inl hx)
    (fun c hc cv caps heq => by
      rcases List.mem_append.mp hc with h1 | h1
      · obtain ⟨cA, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
      · obtain rfl := List.mem_singleton.mp h1
        show cvTa.name ∈ p.cvT.name :: ex
        rw [hTname]; exact List.mem_cons_self)
    (fun c hc C hce => by
      rcases List.mem_append.mp hc with h1 | h1
      · obtain ⟨cA, hcA, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
        obtain ⟨cbs, es, hstripC, -⟩ := (hcf_C j cA hj).2.2.resid
        have hCT : C = p.cvT.name :=
          ctorEntry_head rfl hstripC (by rw [Expr.getAppFn_mkAppN]; rfl) hce
        exact Or.inr (Or.inl (hCT ▸ hTfresh'))
      · obtain rfl := List.mem_singleton.mp h1
        exact nomatch hce)
  let Fss₀ : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  let Ess₀ : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  let Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm)) :=
    fun ψ => eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  let Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm))) :=
    fun ψ => tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  have hlenFss₀ : ∀ ψ, (Fss₀ ψ).length = ctorsA.length := fun ψ => by
    show (fssOfR _ _).length = _; rw [fssOfR_length, fixCtorDataList_length]
  have hlenFs₀ : ∀ ψ j cA, ctorsA[j]? = some cA → ((Fss₀ ψ).getD j []).length = cA.2 := by
    intro ψ j cA hj
    show ((fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)).getD j []).length = cA.2
    rw [fssOfR_fixCtorDataList_getD hj]; simp [(hcf₀ j cA hj).len ψ]
  let D := nativeLfpDatum (V := V) p.cvT.name p.nP p.nIdx p.resSort ppsAll uAV ctorsA ksF
    Tlss₀ Eiss₀ Fss₀ Ess₀
  have hclause : LfpClause mpC₁.base2.acval D := by
    rw [hbC₁]
    refine nativeLfp_clause (dsF := dsF) (esF := esF) (hFD.len) hlenFss₀
      (fun ψ j cA hj => by rw [essOfR_fixCtorDataList_getD hj, (hident j cA hj).2.1 ψ])
      hlenFs₀ (fun j cA hj ψ => (hcf_C j cA hj).2.2.len ψ)
      (fun j cA hj ψ => (hcf_C j cA hj).2.2.lenE ψ)
      (fun j cA hj ψ i hi hr => by
        rw [eissOfR_fixCtorDataList_getD hj]
        have hlt : i < (ksF j).length := by rw [(hcf₀ j cA hj).ksLen]; exact hi
        have hr' : (rsOf (ksF j)).getD i false = true := by
          rwa [rssOfK_getD (List.getElem?_eq_some_iff.mp hj).1] at hr
        rcases (rsOf_getD_iff hlt).mp hr' with hk | hk
        · exact (hcf₀ j cA hj).eisLen ψ i hk hi
        · exact (hcf₀ j cA hj).eisLenRefl ψ i hk hi)
      (fun ψ j cA hj i d hd => by
        rw [tlssOfR_fixCtorDataList_getD hj] at hd
        exact (hcf₀ j cA hj).tssBits ψ i d hd)
      (fun j cA hj ψ ρp hsat => by
        rw [tlssOfR_fixCtorDataList_getD hj, fssOfR_fixCtorDataList_getD hj,
          eissOfR_fixCtorDataList_getD hj, essOfR_fixCtorDataList_getD hj]
        exact hC₀ j cA hj ψ ρp hsat)
      hX₀
      (fun ψ ρp hsat => by
        have hr := hreal ψ ρp hsat
        rw [hlenIds ψ] at hr
        show ChainsRealI _ _ _ _ _ _ _ _ _ _ _
        rw [← fssOfR_fixCtorDataList (dsF := dsF) (esF := esF) (ksF := ksF) (eissF := eissF)
          (tssF := tssF)]
        exact hr)
      (fun j cA hj => ⟨(hframes j cA hj).1, fun ψ ρ hsat =>
        ⟨((hframes j cA hj).2 ψ ρ hsat).1, fun bs hsp => (((hframes j cA hj).2 ψ ρ hsat).2.2 bs hsp).2⟩⟩)
      hleafT_C
      (fun j cA hj ψ => by
        have hl := hleafC_C j cA hj ψ
        rwa [fssOfR_fixCtorDataList] at hl)
  have hstored : LfpStored envC D :=
    nativeLfp_stored hfT_C (fun j cA hj => (hcf_C j cA hj).1)
  have hreads : LfpReads mpC₁.base2.acval envC D := by
    rw [hbC₁]; exact nativeLfp_reads hfT_C hFD_C
  have hctorReads : LfpCtorReads mpC₁.base2.acval envC D := by
    rw [hbC₁]
    exact nativeLfp_ctorReads hTfresh' hfT_C hlpsT ⟨bsT, hstripT⟩ hFD_C
      (fun j cA hj => ⟨(hcf_C j cA hj).1, (hcf_C j cA hj).2.1, (hcf_C j cA hj).2.2⟩)
      (fun ψ j cA hj i hi hk => by
        rw [fssOfR_fixCtorDataList_getD hj, drop_map_getD ((hcf₀ j cA hj).len ψ) hi]
        exact ((hident j cA hj).2.2.2.2 ψ i hi (by rw [hk]; decide) (by rw [hk]; decide)).symm)
      hlenFs₀
      (fun ψ j cA hj => by rw [essOfR_fixCtorDataList_getD hj, (hident j cA hj).2.1 ψ])
      (fun ψ j cA hj => by rw [eissOfR_fixCtorDataList_getD hj, (hident j cA hj).2.2.1 ψ])
      (fun ψ j cA hj => by rw [tlssOfR_fixCtorDataList_getD hj, (hident j cA hj).2.2.2.1 ψ])
      (fun j cA hj ψ ρ hsat => ((hframes j cA hj).1 ψ ρ).mp hsat)
  have hown : LfpOwn envC D :=
    nativeLfp_own hfT_C hndTa (by show p.ctors.map (·.1.name) = _; rw [hctorsNamesEq]) rfl hFD.len
      (fun j cA hj => ⟨(hcf_C j cA hj).1, (hcf_C j cA hj).2.1, (hcf_C j cA hj).2.2.resid⟩)
  let mpC : EnvModelM V μ envC := mpC₁.addLfp D hclause hstored hreads hctorReads
  have hcovC : LfpCover mpC (ex.filter (· ≠ p.cvT.name)) := by
    have hcov' := (hcovC₁ hcov).addLfp D hclause hstored hreads hctorReads
      (nodup_one p.cvT.name) rfl
      (lfpAll_one rfl rfl hfT_C fun cv caps heq => by
        obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj heq; rfl)
      hown rfl
    have hfilt : (p.cvT.name :: ex).filter (· ∉ D.names) = ex.filter (· ≠ p.cvT.name) := by
      simp [D, nativeLfpDatum]
    rwa [hfilt] at hcov'
  exact ⟨mpC, hbC₁, by simpa using hcovC, hextIC₀.of_base hbC₁⟩

/-- Six-part frame bundle for `NativeFamAt` at the constructors' environment. -/
private theorem declNativeBlockNoRecJ_framesR {env envI : Env md}
    {mpI : EnvModelM V μ envI} {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {ksF : Nat → List RecFieldKind}
    {idxF₀ idxF : Nat → List (Expr md)}
    {dsF₀ dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF₀ esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {srcsF : Nat → List (Option Nat)}
    {fvsPF xFvsF : Nat → List (Expr md)}
    {xrestF : Nat → Expr md}
    {eissF₀ eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF₀ tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    (hlenIds : ∀ ψ, (((ppsAll ψ).drop p.nP).map (·.2.2)).length = p.nIdx)
    (hcf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      FixCtorDataI mpI.base2 env p.cvT.name p.cvT.levelParams cA.1 p.nP cA.2 p.nIdx p.resSort
        p.isProp p.large (idxF j) (dsF j) (esF j) (srcsF j) (ksF j) (fvsPF j) (xFvsF j)
        (xrestF j) (eissF j) (tssF j))
    (hident : ∀ j cA, ctorsA[j]? = some cA →
      idxF j = idxF₀ j ∧ (∀ ψ, esF j ψ = esF₀ j ψ) ∧ (∀ ψ, eissF j ψ = eissF₀ j ψ) ∧
      (∀ ψ, tssF j ψ = tssF₀ j ψ) ∧
      ∀ ψ i, i < cA.2 → (ksF j).getD i .ordinary ≠ .recursive →
        (ksF j).getD i .ordinary ≠ .reflexive →
        ((dsF j ψ).getD (p.nP + i) default).2.2 = ((dsF₀ j ψ).getD (p.nP + i) default).2.2)
    (hEss : ∀ ψ, essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
      = essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
    (hTlss : ∀ ψ, tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
      = tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
    (hEiss : ∀ ψ, eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
      = eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
    (hX₀ : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
    (hreal : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainsRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
          (((ppsAll ψ).drop p.nP).map (·.2.2)).length (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
        (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)))
    (hframes : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ ↔
          Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ) ∧
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ →
          FieldsOkB (p.resSort.eval ψ) ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          FieldsValid ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          (∀ bs : List V, SpineFit ρ (((dsF j ψ).drop p.nP).map (·.2.2)) bs →
            (∀ E ∈ esF j ψ, WellDenotedV V (consList bs ρ) E) ∧
            SpineFit ρ (((ppsAll ψ).drop p.nP).map (·.2.2)) (idxValsAt ρ (esF j ψ) bs)))) :
    ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) ∧
      ChainsRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)) p.nIdx
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
          (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)))
        (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0))
        (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) ∧
      (∀ j, j < ctorsA.length →
        FieldsOkB (p.resSort.eval ψ) ρp
          ((fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []) ∧
        ∀ bs : List V, SpineFit ρp
            ((fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []) bs →
          (∀ E ∈ (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j [],
            WellDenoted V (consList bs ρp) E) ∧
          SpineFit ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
            (idxValsAt ρp ((essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []) bs)) ∧
      SumFieldsValid ρp (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) ∧
      (∀ j, j < ctorsA.length →
        ∀ i ∈ recIdx ((rssOfK ksF ctorsA.length).getD j [])
          ((fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []).length,
        ∀ fs : List V, SpineFit ρp
          ((fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []) fs →
        FieldsValid (consList (fs.take i) ρp)
          ((((tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []).getD i []).map
            (·.2.2)) ∧
        ∀ bs : List V, SpineFit (consList (fs.take i) ρp)
          ((((tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []).getD i []).map
            (·.2.2)) bs →
        ∀ E ∈ ((eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []).getD i [],
          AnnotValid V (consList bs (consList (fs.take i) ρp)) E) ∧
      (∀ j, j < ctorsA.length →
        ∀ bs : List V, SpineFit ρp
          ((fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []) bs →
        ∀ E ∈ (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j [],
          AnnotValid V (consList bs ρp) E) := by
  intro ψ ρp hρp
  rw [hEiss ψ, hEss ψ, hTlss ψ]
  refine ⟨hX₀ ψ ρp hρp, by rw [← hlenIds ψ]; exact hreal ψ ρp hρp, fun j hj => ?_,
    fun Fs hFs => ?_, fun j hj i hi fs hsp => ?_, fun j hj bs hsp E hE => ?_⟩
  · obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    rw [fssOfR_fixCtorDataList_getD hjA, essOfR_fixCtorDataList_getD hjA, ← (hident j cA hjA).2.1 ψ]
    have hf := (hframes j cA hjA).2 ψ ρp (((hframes j cA hjA).1 ψ ρp).mp hρp)
    exact ⟨hf.1, fun bs hsp => ⟨fun E hE => ((hf.2.2 bs hsp).1 E hE).1, (hf.2.2 bs hsp).2⟩⟩
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hFs
    rw [fssOfR_getElem?, fixCtorDataList_getElem?] at hj
    cases hjA : ctorsA[j]? with
    | none => rw [hjA] at hj; exact nomatch hj
    | some cA =>
      rw [hjA] at hj; obtain rfl := Option.some.inj hj; rw [Nat.zero_add]
      exact ((hframes j cA hjA).2 ψ ρp (((hframes j cA hjA).1 ψ ρp).mp hρp)).2.1
  · obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    rw [tlssOfR_fixCtorDataList_getD hjA, eissOfR_fixCtorDataList_getD hjA,
      ← (hident j cA hjA).2.2.1 ψ, ← (hident j cA hjA).2.2.2.1 ψ]
    have hlenFs : ((fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)).getD j []).length
        = cA.2 := by rw [fssOfR_fixCtorDataList_getD hjA]; simp [(hcf j cA hjA).len ψ]
    rw [rssOfK_getD hj, hlenFs, ← (hcf j cA hjA).ksLen, recIdx_rsOf, mem_recIdxOf] at hi
    obtain ⟨hilt, hk⟩ := hi
    rw [fssOfR_fixCtorDataList_getD hjA] at hsp
    have hf := (hframes j cA hjA).2 ψ ρp (((hframes j cA hjA).1 ψ ρp).mp hρp)
    have hlenD := (hcf j cA hjA).len ψ
    have hi' : i < cA.2 := by rw [← (hcf j cA hjA).ksLen]; exact hilt
    have hv := fieldsValid_getD hf.2.1 (j := i) (by simp [hlenD]; exact hi')
      (spineFit_take hsp (by simp [hlenD]; omega))
    rw [drop_map_getD hlenD hi'] at hv
    rcases hk with hk | hk
    · rw [(hcf j cA hjA).recEntry ψ i hk hi'] at hv
      rw [(hcf j cA hjA).tssNone ψ i (by rw [hk]; intro h; cases h)]
      obtain ⟨-, hargs⟩ := AnnotValid.mkAppN_inv hv
      refine ⟨trivial, fun bs hbs E hE => ?_⟩
      cases bs with
      | nil => simpa using hargs E (List.mem_append_right _ hE)
      | cons _ _ => exact hbs.elim
    · rw [(hcf j cA hjA).reflEntry ψ i hk hi'] at hv
      obtain ⟨hTV, hB⟩ := AnnotValid_mkPisAV_inv hv
      refine ⟨hTV, fun bs hbs E hE => ?_⟩
      obtain ⟨-, hargs⟩ := AnnotValid.mkAppN_inv (hB bs hbs)
      exact hargs E (List.mem_append_right _ hE)
  · obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
    rw [essOfR_fixCtorDataList_getD hjA, ← (hident j cA hjA).2.1 ψ] at hE
    rw [fssOfR_fixCtorDataList_getD hjA] at hsp
    have hf := (hframes j cA hjA).2 ψ ρp (((hframes j cA hjA).1 ψ ρp).mp hρp)
    exact ((hf.2.2 bs hsp).1 E hE).2

/-- Step C: optional projection-table stage (`checkNativeTable`) carrying `LfpCover`,
`ThmValOk`, `ModelExt`, and `NativeFamOk`. -/
private theorem declNativeBlockNoRecJ_table_cover {J : Judgements md}
    (hI : JudgeInv J)
    {env envI envC env₂ : Env md} {exC : List (Key md)}
    {p : NativeParts md} {cvTa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    {bsT : List (Expr md × BinderMeta)}
    {ppsAll : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {uAV : (LevelParam → Nat) → Nat} {Fss₀ : (LevelParam → Nat) → List (List AnnotTerm)}
    {idxF : Nat → List (Expr md)}
    {dsF : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)}
    {esF : Nat → (LevelParam → Nat) → List AnnotTerm}
    {srcsF : Nat → List (Option Nat)} {ksF : Nat → List RecFieldKind}
    {fvsPF xFvsF : Nat → List (Expr md)} {xrestF : Nat → Expr md}
    {eissF : Nat → (LevelParam → Nat) → List (List AnnotTerm)}
    {tssF : Nat → (LevelParam → Nat) → List (List (Nat × Nat × AnnotTerm))}
    (hIeq : envI = ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩)
    (hCeq : envC = Ix.Kernel.consSumCtors p.nP ctorsA envI)
    (hTbl : Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss envC = .ok env₂)
    (mp : EnvModelM V μ env) (hT : ThmValOk mp)
    (mpC : EnvModelM V μ envC) (hcovC : LfpCover mpC exC)
    (hextIC : ModelExt mp mpC) (hfamC : NativeFamOk mpC ⟨p, cvTa, cvTa, ctorsA⟩)
    (hProp : p.isProp = (Level.isEquiv p.resSort .zero == some true))
    (hClps : ∀ c ∈ p.ctors, c.1.levelParams = p.cvT.levelParams ∧
      Ix.Kernel.reservedBasisNames.contains c.1.name = false)
    (hresT : Ix.Kernel.reservedBasisNames.contains p.cvT.name = false)
    (hTshape : p.cvT.name.isProjFnShape = false)
    (hlenA : ctorsA.length = p.ctors.length)
    (hnFc : ∀ (j : Nat) (cA c : ConstantVal md × Nat), ctorsA[j]? = some cA →
      p.ctors[j]? = some c → cA.2 = c.2)
    (hrunOf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∃ c : ConstantVal md × Nat, p.ctors[j]? = some c ∧
      cA.1.name = c.1.name ∧ cA.1.levelParams = p.cvT.levelParams ∧
      envI.find? cA.1.name = none ∧
      cA.1.type.constsResolve envI = true ∧
      cA.1.name.isProjFnShape = false ∧
      ∃ sorts : List Level, sortss[j]? = some sorts ∧
      SumCtorRunJ J envI envI p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp
        p.large c.1 cA.2 cvTa cA.1 sorts)
    (hfT_C : envC.find? p.cvT.name = some (.indInfo cvTa (nativeBlockCaps p)))
    (hlpsT : cvTa.levelParams = p.cvT.levelParams)
    (hTfresh' : env.find? p.cvT.name = none)
    (htrT : cvTa.type.constsResolve env = true)
    (hstripT : cvTa.type.stripPis (p.nP + p.nIdx) = some (bsT, .sort p.resSort))
    (hFD_C : FormerData mpC.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll)
    (hcf_C : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      FixCtorFactsAt mpC.base2 env p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp
        p.large idxF dsF esF srcsF ksF fvsPF xFvsF xrestF eissF tssF j cA)
    (hleafT_C' : ∀ ψ, mpC.base2.acval p.cvT.name ψ
      = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) (((ppsAll ψ).drop p.nP).map (·.2.2))
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) (Fss₀ ψ)
          (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)))
    (hleafC_C : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA → ∀ ψ,
      mpC.base2.acval cA.1.name ψ
      = sumMkAV (p.resSort.eval ψ) j (dsF j ψ) (((dsF j ψ).drop p.nP).map (·.2.2))
          (uChains (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))))
    (hframes : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ ↔
          Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ) ∧
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ →
          FieldsOkB (p.resSort.eval ψ) ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          FieldsValid ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          (∀ bs : List V, SpineFit ρ (((dsF j ψ).drop p.nP).map (·.2.2)) bs →
            (∀ E ∈ esF j ψ, WellDenotedV V (consList bs ρ) E) ∧
            SpineFit ρ (((ppsAll ψ).drop p.nP).map (·.2.2)) (idxValsAt ρ (esF j ψ) bs))))
    (hsortsOf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∃ sorts : List Level, sortss[j]? = some sorts ∧ sorts.length = cA.2 ∧
      (∀ k, k < cA.2 → p.isProp = false → ∀ φ : LevelParam → Nat,
        Level.eval φ (sorts.getD k .zero) ≤ Level.eval φ p.resSort) ∧
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ →
        (p.isProp = false →
          FieldsBound (p.resSort.eval ψ) ρ (((dsF j ψ).drop p.nP).map (·.2.2))) ∧
        ∀ k, k < cA.2 → ∀ as : List V,
          SpineFit ρ ((((dsF j ψ).drop p.nP).map (·.2.2)).take k) as →
          interp V (consList as ρ) ((((dsF j ψ).drop p.nP).map (·.2.2)).getD k default)
            ∈ˢ (univ ((sorts.getD k .zero).eval ψ) : V)))
    (hXR : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) (Fss₀ ψ)
        (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) ∧
      ChainsRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2)) p.nIdx
          (rssOfK ksF ctorsA.length)
          (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) (Fss₀ ψ)
          (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)))
        (uAV ψ) (p.resSort.eval ψ) ρp (((ppsAll ψ).drop p.nP).map (·.2.2))
        (rssOfK ksF ctorsA.length)
        (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) (Fss₀ ψ)
        (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
        (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧
      LfpCover mp₂ exC ∧
      ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      NativeFamOk mp₂ ⟨p, cvTa, cvTa, ctorsA⟩ := by
  unfold Ix.Kernel.checkNativeTable at hTbl
  split at hTbl
  · next cA sorts =>
    split at hTbl
    · next hnIdx =>
      have hnIdx' : p.nIdx = 0 := beq_iff_eq.mp hnIdx
      obtain ⟨c, hc, hCname, hlpsC, -, -, hCshape, sorts', hsj, hCtor⟩ := hrunOf 0 cA rfl
      obtain rfl : sorts = sorts' := Option.some.inj hsj
      have hc' : p.ctors = [c] := by
        rw [List.length_singleton] at hlenA
        obtain ⟨c', hc''⟩ := List.length_eq_one_iff.mp hlenA.symm
        rw [hc''] at hc ⊢
        obtain rfl := Option.some.inj hc; rfl
      have hnFc' : cA.2 = c.2 := hnFc 0 cA c rfl hc
      have hresC : Ix.Kernel.reservedBasisNames.contains cA.1.name = false := by
        rw [hCname]; exact (hClps c (by rw [hc']; exact List.mem_singleton_self _)).2
      have hcapsR := Ix.Kernel.nativeCaps_single (p := p) hc'
      have hcapsEta : (nativeBlockCaps p).eta = true →
          (Level.isEquiv p.resSort .zero == some true) = false ∧
          (nativeBlockCaps p).etaCtor = some cA.1.name ∧
          (nativeBlockCaps p).etaParams = p.nP ∧
          (nativeBlockCaps p).etaFields = cA.2 := by
        intro he
        change (Ix.Kernel.nativeCaps p).eta = true at he
        rw [hcapsR] at he
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at he
        refine ⟨by rw [← hProp]; exact he.1.2, ?_, ?_, ?_⟩
        · show (Ix.Kernel.nativeCaps p).etaCtor = _; rw [hcapsR, hCname]
        · show (Ix.Kernel.nativeCaps p).etaParams = _; rw [hcapsR]
        · show (Ix.Kernel.nativeCaps p).etaFields = _; rw [hcapsR, hnFc']
      have hfC_C : envC.find? cA.1.name = some (.ctorInfo cA.1 p.nP cA.2) := (hcf_C 0 cA rfl).1
      obtain ⟨_, hccvC⟩ := Ix.Kernel.Semantics.SumCtorRunJ.check hCtor
      obtain ⟨-, ⟨cbs, es, hstrip, hes⟩, -⟩ := id hCtor
      have hstripC : (cA.1.type.stripPis (p.nP + cA.2)).isSome = true := by rw [hstrip]; rfl
      have hes0 : es = [] := List.eq_nil_of_length_eq_zero (by rw [hes, hnIdx'])
      have hresultC : ∃ bs, cA.1.type.stripPis (p.nP + cA.2) = some (bs,
          Expr.mkAppN (.const p.cvT.name (p.cvT.levelParams.map .param))
            ((List.range p.nP).map fun k => .bvar (cA.2 + p.nP - 1 - k))) :=
        ⟨cbs, by rw [hstrip, hes0, List.append_nil]; rfl⟩
      have hsortT : ∃ bs, cvTa.type.stripPis p.nP = some (bs, .sort p.resSort) := by
        have h := hstripT; rw [hnIdx', Nat.add_zero] at h; exact ⟨bsT, h⟩
      obtain ⟨bodies, -, -, -, hfreshTblC, henv₂⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
      have hfreshTbl₁ : envI.find? (projTableName p.cvT.name) = none := by
        have h1 := hfreshTblC
        rw [hCeq] at h1
        exact Ix.Kernel.consSumCtors_find?_none h1
      obtain ⟨typeC, ⟨-, -, -, -, -, hnfC, hannC, -, -, stypeC, -, hinfC, -⟩, htyC⟩ := id hccvC
      have hnpT : ∀ j, Expr.NoProjAt p.cvT.name j cvTa.type :=
        fun j => Ix.Kernel.Expr.noProjAt_of_constsResolve hTfresh' _ htrT
      have hnpC : ∀ j, Expr.NoProjAt p.cvT.name j cA.1.type := by
        intro j
        have : cA.1.type = typeC := by rw [htyC]
        rw [this]
        exact hI.annot_noProjAt hannC ⟨stypeC, hinfC⟩ hnfC
          (Ix.Kernel.Env.findProj?_none_of_fresh hfreshTbl₁ j)
      have hnpC_C : ∀ j, NoProjEnv envC p.cvT.name j := by
        intro j
        have h0 : NoProjEnv env p.cvT.name j := noProjEnv_of_fresh mp.base2.wf hTfresh' j
        have h1 : NoProjEnv envI p.cvT.name j := by
          rw [hIeq]
          exact h0.cons (c₀ := .indInfo cvTa (nativeBlockCaps p))
            (NoProjHead.ofType (hnpT j) (fun _ _ _ h => nomatch h)
              (fun _ _ _ _ h => nomatch h) (fun _ h => nomatch h))
        rw [hCeq]
        exact noProjEnv_consSumCtors h1 (fun c' hc' => by
          obtain rfl := List.mem_singleton.mp hc'; exact hnpC j)
      have hFD₃ : FormerData mpC.base2 cvTa p.nP p.resSort ppsAll := by
        have := hFD_C; rwa [hnIdx', Nat.add_zero] at this
      have hCD_C := (hcf_C 0 cA rfl).2.2
      have hEsNil : ∀ ψ, esF 0 ψ = [] := fun ψ =>
        List.eq_nil_of_length_eq_zero (by rw [hCD_C.lenE, hnIdx'])
      have hlenP : ∀ ψ, (ppsAll ψ).length = p.nP := fun ψ => by rw [hFD_C.len ψ, hnIdx', Nat.add_zero]
      have hIds0 : ∀ ψ, ((ppsAll ψ).drop p.nP).map (·.2.2) = [] := fun ψ => by
        rw [List.drop_of_length_le (Nat.le_of_eq (hlenP ψ))]; rfl
      have hTake : ∀ ψ, (ppsAll ψ).take p.nP = ppsAll ψ :=
        fun ψ => List.take_of_length_le (Nat.le_of_eq (hlenP ψ))
      have hFssEq : ∀ ψ, fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0)
          = [((dsF 0 ψ).drop p.nP).map (·.2.2)] := fun _ => rfl
      have hEssEq : ∀ ψ, essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0) = [[]] := by
        intro ψ; show [esF 0 ψ] = [[]]; rw [hEsNil]
      have hleafT₃ : ∀ ψ, mpC.base2.acval p.cvT.name ψ
          = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) [] (rssOfK ksF [cA].length)
              (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0))
              (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0)) (Fss₀ ψ)
              (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0)) := by
        intro ψ; rw [hleafT_C' ψ, hIds0 ψ]
      have hleafC₃ : ∀ ψ, mpC.base2.acval cA.1.name ψ
          = sumMkAV (p.resSort.eval ψ) 0 (dsF 0 ψ) (((dsF 0 ψ).drop p.nP).map (·.2.2))
              (uChains [((dsF 0 ψ).drop p.nP).map (·.2.2)]) := by
        intro ψ; rw [hleafC_C 0 cA rfl ψ, hFssEq ψ]
      have hfoldAt : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (ts : List V),
          SpineFit ρ ((ppsAll ψ).map (·.2.2)) ts →
          ts.foldl SetTheory.app (interp V ρ
              (nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) [] (rssOfK ksF [cA].length)
                (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0))
                (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0)) (Fss₀ ψ)
                (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0))))
            = sumSet (p.resSort.eval ψ) (sumFibre (p.resSort.eval ψ) (consList ts ρ)
                [((dsF 0 ψ).drop p.nP).map (·.2.2) ++ [idxEqAV []]]) := by
        intro ψ ρ ts hsp
        have hρ' : Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse (consList ts ρ) := by
          rw [hTake]
          have := sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) hsp
          rwa [List.append_nil] at this
        obtain ⟨hX, hreal'⟩ := hXR ψ (consList ts ρ) hρ'
        rw [hIds0 ψ] at hX hreal'
        rw [hnIdx'] at hreal'
        have hsh : shiftE ([] : List AnnotTerm).length 0 (consList ts ρ) = consList ts ρ :=
          shiftE_zero_zero _
        have hfr' : Ix.Kernel.Semantics.frameIdx ([] : List AnnotTerm).length (consList ts ρ) = [] := rfl
        have hbase : FixBaseI (uAV ψ) (p.resSort.eval ψ) (consList ts ρ) [] (rssOfK ksF [cA].length)
            (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0))
            (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0)) (Fss₀ ψ)
            (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ [cA] 0)) :=
          ⟨by rw [hsh]; exact hX.hI, by rw [hsh]; exact hX.hok, by rw [hsh, hfr']; trivial⟩
        rw [nativeTyAVI_fold hsp hbase, hsh, hfr', fixFamI_app_eq_sum hX hreal' (is := []) trivial,
          consList_nil, hFssEq ψ, hEssEq ψ]
        show sumSet _ (sumFibre _ _ (rChains 0 0 [_] [[]])) = _
        rw [rChains_single_nil]
      obtain ⟨sorts₂, hsj₂, -, hleq, hmemS⟩ := hsortsOf 0 cA rfl
      obtain rfl : sorts = sorts₂ := Option.some.inj (hsj.symm.trans hsj₂)
      obtain ⟨mp₂₀, hextTbl⟩ := stageFixTable mpC hTbl hfT_C hcapsEta hlpsT hfC_C hlpsC hstripC
        hresultC hsortT hProp hTshape hCshape hresT hresC hnpC_C
        hFD₃ hCD_C.read hCD_C.len hCD_C.below hleq hleafT₃ hleafC₃
        hfoldAt (fun ψ ρ => by rw [← hTake ψ]; exact (hframes 0 cA rfl).1 ψ ρ)
        (fun ψ ρ hρ => ⟨((hframes 0 cA rfl).2 ψ ρ hρ).1, ((hframes 0 cA rfl).2 ψ ρ hρ).2.1⟩)
        (fun ψ ρ hρ => (hmemS ψ ρ hρ).1) (fun ψ ρ hρ => (hmemS ψ ρ hρ).2)
      have hextC₂₀ : ModelExt mpC mp₂₀ := hextTbl fun cv v hm _ => by
        rw [hCeq] at hm
        have hm' := thmInfo_mem_consSumCtors hm
        rw [hIeq] at hm'
        rcases List.mem_cons.mp hm' with h0 | h0
        · exact nomatch h0
        · exact Ix.Kernel.Expr.noProjAt_of_constsResolve hTfresh' _ (hT.resolve cv v h0)
      let tbl : ProjTable md := ⟨p.cvT.name, p.cvT.levelParams, p.nP, cA.1.name, cA.2, p.resSort,
        bodies, Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩
      obtain ⟨mp₂, hb₂, -, hcov₂⟩ := lfpCover_append_at (T := p.cvT.name) mpC mp₂₀
        (new := [.projInfo tbl])
        (by rw [henv₂]; rfl)
        (fun n ci hf => by rw [henv₂]; exact Ix.Kernel.Env.find?_cons_of_fresh hfreshTblC hf)
        (fun c' hc' tbl' heq => by
          obtain rfl := List.mem_singleton.mp hc'
          obtain rfl := ConstantInfo.projInfo.inj heq; rfl)
        hnpC_C hextC₂₀.acval_of_isSome
        (fun _ hx => hx) (fun _ hx => Or.inl hx)
        (fun c' hc' _ _ heq _ => by obtain rfl := List.mem_singleton.mp hc'; exact nomatch heq)
        (fun c' hc' _ hce => by obtain rfl := List.mem_singleton.mp hc'; exact nomatch hce)
      have hextC₂ : ModelExt mpC mp₂ := hextC₂₀.of_base hb₂
      have hext : ModelExt mp mp₂ := hextIC.trans hextC₂
      exact ⟨mp₂, hT.of_ext hext, hcov₂ hcovC, hext, fun _ hf => hf.ext hext, hfamC.ext hextC₂⟩
    · obtain rfl := Except.ok.inj hTbl
      exact ⟨mpC, hT.of_ext hextIC, hcovC, hextIC, fun _ hf => hf.ext hextIC, hfamC⟩
  · obtain rfl := Except.ok.inj hTbl
    exact ⟨mpC, hT.of_ext hextIC, hcovC, hextIC, fun _ hf => hf.ext hextIC, hfamC⟩

/-- **Core model and coverage step for a 1-member telescope-former native inductive with populated
block metadata**: records the 1-member `LfpDatum` via `EnvModelM.addLfp` at the constructors'
environment and carries `LfpCover` across the optional projection table cons. -/
theorem declNativeBlockNoRecJ_core_cover {J : Judgements md}
    (hfr : ∀ e : Env md, JudgeFrames J e)
    (hJ : ∀ {e : Env md} (m : EnvModelM V μ e), JudgeSound J m.base2)
    (hI : JudgeInv J)
    (hS : ∀ {e : Env md} (m : EnvModelM V μ e) ψ, SortClaimJ J m.base2 ψ)
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nPd : Nat} {p₀ : NativeParts md}
    {ex : List (Key md)}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp ex)
    (hE : EtaFamiliesClosed env)
    (hdp : Ix.Kernel.nativeParts? nPd block = some p₀)
    {isRec : Bool} {env₁ : Env md} {cvTa : ConstantVal md} {p₁ : InductiveShape md}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr md)} {trest : Expr md} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ J env p₀.toInductiveShape (fun p₁ => nativeBlockCapsAt p₁ isRec) env₁ cvTa p₁)
    (henv₁ : env₁ = ⟨.indInfo cvTa (nativeBlockCapsAt p₁ isRec) :: env.consts⟩)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ J env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort
      p.isProp p.large cvTa p.ctors ctorsA sortss)
    (hK : Ix.Kernel.classifyFixKinds (m := Ix.Kernel.CheckM md) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : nativeBlockCaps p = nativeBlockCapsAt p₁ isRec)
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ J env₁ true false p.resSort p.nP (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA
      p.kinds = true)
    (hTbl : Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
      (Ix.Kernel.consSumCtors p.nP ctorsA env₁) = .ok env₂) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧
      LfpCover mp₂ (ex.filter (· ≠ p.cvT.name)) ∧
      ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      NativeFamOk mp₂ ⟨p, cvTa, cvTa, ctorsA⟩ := by
  subst hp
  obtain ⟨hshape, -⟩ := Ix.Kernel.nativeParts?_inv hdp
  obtain ⟨-, hClps₀, hresT₀, -⟩ := Ix.Kernel.nativeShape?_inv hshape
  obtain ⟨cvT, s, hTname₀₀, hTlps₀₀, hccvT, rfl, ⟨cvS, henv₁S, hSt⟩, bsT, hstripT₀⟩ := hInd.shape
  have hcvSTa : cvTa = cvS :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁.symm.trans henv₁S))).1).1
  cases hcvSTa
  subst henv₁
  try dsimp only at hCtors hK hTbl hFOk hsorts hopT2 hcaps
  rw [← hcaps] at hCtors hsorts hTbl
  have hlenK₀ : kinds.length = p₀.ctors.length := by
    obtain ⟨-, -, -, hlK⟩ := Ix.Kernel.classifyFixKinds_inv hK
    obtain ⟨hlP, -, -⟩ := id hCtors
    rw [hlK, hlP]; simp [Ix.Kernel.NativeParts.withKinds]
  have hpT : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).cvT = p₀.cvT := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpC : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).ctors = p₀.ctors := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpK : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).kinds = kinds := rfl
  have hpP : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nP = p₀.nP := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpI : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nIdx = p₀.nIdx := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpS : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).resSort = s := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpProp : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).isProp
      = (Level.isEquiv ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).resSort
          .zero == some true) := by simp [Ix.Kernel.NativeParts.withKinds]
  generalize hp : (p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds = p at hCtors hTbl hFOk hsorts hopT2 hpT hpC hpK hpP hpI hpS hpProp
  have hProp : p.isProp = (Level.isEquiv p.resSort .zero == some true) := hpProp
  have hnd : (p.ctors.map (·.1.name)).Nodup := by rw [hpC]; exact hnd₀
  have hlenK : p.kinds.length = p.ctors.length := by rw [hpK, hpC]; exact hlenK₀
  have hClps : ∀ c ∈ p.ctors, c.1.levelParams = p.cvT.levelParams ∧
      Ix.Kernel.reservedBasisNames.contains c.1.name = false := by rw [hpC, hpT]; exact hClps₀
  have hresT : Ix.Kernel.reservedBasisNames.contains p.cvT.name = false := by
    rw [hpT]; exact hresT₀
  have hTname₀ : cvT.name = p.cvT.name := by rw [hpT]; exact hTname₀₀
  have hTlps₀ : cvT.levelParams = p.cvT.levelParams := by rw [hpT]; exact hTlps₀₀
  have hstripT : cvTa.type.stripPis (p.nP + p.nIdx) = some (bsT, .sort p.resSort) := by
    rw [hpP, hpI, hpS]; exact hstripT₀
  obtain ⟨hfindT, -, hpshapeT, hndT, -, -, typeT, -, -, -, -, htrT, -, -, htyT⟩ := hccvT.inv
  have hTname : cvTa.name = p.cvT.name := by rw [htyT]; exact hTname₀
  have hlpsT : cvTa.levelParams = p.cvT.levelParams := by rw [htyT]; exact hTlps₀
  have hTtype : cvTa.type = typeT := by rw [htyT]
  have hndTa : cvTa.levelParams.Nodup := by rw [htyT]; exact levelParam_nodup_to_list hndT
  obtain ⟨ppsAll, hFD⟩ := formerDataJ (hJ mp) hI hccvT hstripT
  have hTfresh : env.find? cvTa.name = none := by rw [hTname, ← hTname₀]; exact hfindT
  have hTfresh' : env.find? p.cvT.name = none := by rw [← hTname₀]; exact hfindT
  have hcbT : ConstsBound env cvTa.type :=
    constsBound_of_constsResolve _ (by rw [hTtype]; exact htrT)
  have hZall : FormerZeroSrcAll p.cvT.name p.nP p.nIdx p.resSort cvTa cvTa ctorsA :=
    Or.inl ⟨rfl, bsT, hstripT⟩
  have hfT_I : (⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ : Env md).find?
      p.cvT.name = some (.indInfo cvTa (nativeBlockCaps p)) := by
    rw [← hTname]; exact Ix.Kernel.Env.find?_cons_self _ _
  have hProp' : p.isProp = true → (Level.isEquiv p.resSort .zero == some true) = true :=
    fun h => by rw [← hProp]; exact h
  have hE_I : Ix.Kernel.EtaFamiliesClosedExcept
      ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ p.cvT.name :=
    (hE.except _).cons hTfresh (fun cv caps heq _ => Or.inr (by
      obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj heq
      exact hTname))
  -- Constructor runs
  obtain ⟨hlenA, hlenS, hall⟩ := id hCtors
  have hrunOf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∃ c : ConstantVal md × Nat, p.ctors[j]? = some c ∧
      cA.1.name = c.1.name ∧ cA.1.levelParams = p.cvT.levelParams ∧
      (⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ : Env md).find? cA.1.name = none ∧
      cA.1.type.constsResolve ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ = true ∧
      cA.1.name.isProjFnShape = false ∧
      ∃ sorts : List Level, sortss[j]? = some sorts ∧
      SumCtorRunJ J
        ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩
        ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩
        p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large c.1 cA.2 cvTa
        cA.1 sorts := by
    intro j cA hj
    have hjl : j < p.ctors.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨hnF, sorts, hsj, hCtor⟩ := hall j (p.ctors[j]) cA (List.getElem?_eq_getElem hjl) hj
    rw [← hnF] at hCtor
    obtain ⟨_, hccvC⟩ := hCtor.check
    obtain ⟨hfindC, -, hpshapeC, -, -, -, typeC, -, -, -, -, htrC, -, -, htyC⟩ := hccvC.inv
    refine ⟨p.ctors[j], List.getElem?_eq_getElem hjl, by rw [htyC], ?_, ?_, ?_,
      by rw [htyC]; exact hpshapeC, sorts, hsj, hCtor⟩
    · rw [htyC]; exact (hClps _ (List.getElem_mem hjl)).1
    · show Env.find? _ cA.1.name = none; rw [htyC]; exact hfindC
    · show Expr.constsResolve _ cA.1.type = true; rw [htyC]; exact htrC
  have hrunOf' : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∃ (c : ConstantVal md × Nat) (sorts : List Level),
        SumCtorRunJ J
          ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩
          ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩
          p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp p.large c.1 cA.2 cvTa
          cA.1 sorts := by
    intro j cA hj
    obtain ⟨c, -, -, -, -, -, -, sorts, -, hCtor⟩ := hrunOf j cA hj
    exact ⟨c, sorts, hCtor⟩
  have hctorsNamesEq : ctorsA.map (·.1.name) = p.ctors.map (·.1.name) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases hi : ctorsA[i]? with
    | none =>
      have : p.ctors[i]? = none := by rw [List.getElem?_eq_none_iff] at hi ⊢; omega
      rw [this]
    | some cA =>
      obtain ⟨c, hc, hname, -⟩ := hrunOf i cA hi
      rw [hc]; simp [hname]
  have hndA : (ctorsA.map (·.1.name)).Nodup := by rw [hctorsNamesEq]; exact hnd
  have hlenK' : p.kinds.length = ctorsA.length := by rw [hlenK, hlenA]
  let ksF : Nat → List RecFieldKind := fun j => p.kinds.getD j []
  have hks : ∀ i, i < ctorsA.length → p.kinds[i]? = some (ksF i) := by
    intro i hi
    show p.kinds[i]? = some (p.kinds.getD i [])
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  let rss : List (List Bool) := rssOfK ksF ctorsA.length
  have hrss : ∀ j, j < ctorsA.length → rss.getD j [] = rsOf (ksF j) := fun j hj => rssOfK_getD hj
  let Ids : (LevelParam → Nat) → List AnnotTerm := fun ψ => ((ppsAll ψ).drop p.nP).map (·.2.2)
  have hlenIds : ∀ ψ, (Ids ψ).length = p.nIdx := by intro ψ; simp [Ids, hFD.len ψ]
  have hlenPps : ∀ ψ, (ppsAll ψ).length = p.nP + (Ids ψ).length := by
    intro ψ; rw [hlenIds, hFD.len ψ]
  have hIdsBelow : ∀ ψ, FieldsBelow p.nP (Ids ψ) := by
    intro ψ
    have := (DomsBelow.drop p.nP (hFD.below ψ)).fields
    rwa [Nat.zero_add] at this
  let uAV : (LevelParam → Nat) → Nat := fun ψ => idxUniv (restrictΨ p.cvT.levelParams ψ) isorts
  have hUparams : ∀ ψ₁ ψ₂ : LevelParam → Nat, (∀ q ∈ p.cvT.levelParams, ψ₁ q = ψ₂ q) →
      uAV ψ₁ = uAV ψ₂ := by
    intro ψ₁ ψ₂ hφ
    show idxUniv (restrictΨ p.cvT.levelParams ψ₁) isorts = idxUniv (restrictΨ p.cvT.levelParams ψ₂) isorts
    rw [restrictΨ_congr hφ]
  have hppsR : ∀ ψ, ppsAll (restrictΨ p.cvT.levelParams ψ) = ppsAll ψ := by
    intro ψ
    exact (hFD.params _ _ fun q hq => restrictΨ_agree _ _ q (by rw [← hlpsT]; exact hq)).1
  have hnFc : ∀ (j : Nat) (cA c : ConstantVal md × Nat), ctorsA[j]? = some cA →
      p.ctors[j]? = some c → cA.2 = c.2 :=
    fun j cA c hj hc => (hall j c cA hc hj).1
  have hnFc1 : ∀ cA c, ctorsA = [cA] → p.ctors = [c] → cA.2 = c.2 :=
    fun cA c hA hc => hnFc 0 cA c (by rw [hA]; rfl) (by rw [hc]; rfl)
  have hfreshFamC : (Ix.Kernel.nativeCaps p).unitlike = false →
      (Ix.Kernel.nativeCaps p).eta = true →
      (Ix.Kernel.consSumCtors p.nP ctorsA
        ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ : Env md).find?
        (projFnName p.cvT.name 0) = none :=
    fun hU he => fixTableFamFree hTbl hlenA hlenS hnFc1 hU he
  have hfreshFam₁ : (Ix.Kernel.nativeCaps p).unitlike = false →
      (Ix.Kernel.nativeCaps p).eta = true →
      (⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ : Env md).find?
        (projFnName p.cvT.name 0) = none :=
    fun hU he => Ix.Kernel.consSumCtors_find?_none (hfreshFamC hU he)
  have hunitOf : (Ix.Kernel.nativeCaps p).unitlike = true →
      ∃ c, p.ctors = [c] ∧ p.nIdx = 0 ∧ c.2 = 0 := by
    intro hu
    unfold Ix.Kernel.nativeCaps Ix.Kernel.nativeCapsAt at hu
    split at hu
    · next c hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hu
      exact ⟨c, hc, hu.1, hu.2⟩
    · exact nomatch hu
  have hunitParams : ∀ ψ, (Ix.Kernel.nativeCaps p).unitlike = true →
      (Ix.Kernel.nativeCaps p).unitParams = (ppsAll ψ).length := by
    intro ψ hu
    obtain ⟨c, hc, hI, -⟩ := hunitOf hu
    rw [Ix.Kernel.nativeCaps_single hc]
    show p.nP = (ppsAll ψ).length
    rw [hFD.len ψ, hI, Nat.add_zero]
  have hetaOf : (Ix.Kernel.nativeCaps p).eta = true → ∃ c, p.ctors = [c] := by
    intro he
    unfold Ix.Kernel.nativeCaps Ix.Kernel.nativeCapsAt at he
    split at he
    · next c hc => exact ⟨c, hc⟩
    · exact nomatch he
  have hetaFresh : ∀ {env' : Env md} (m' : EnvModel V env'),
      (∀ c, p.ctors = [c] → env'.find? c.1.name = none) →
      (Ix.Kernel.nativeCaps p).eta = true →
      Ix.Kernel.EtaFamilyStored env' p.cvT.name (Ix.Kernel.nativeCaps p) →
      ∀ φ', EtaLaw m' φ' p.cvT.name cvTa (Ix.Kernel.nativeCaps p) := by
    intro env' m' hfrC he hfam φ'
    exfalso
    obtain ⟨c, hc⟩ := hetaOf he
    obtain ⟨C, hCe, -, ⟨cvC, cnP, cnF, hf⟩, -⟩ := hfam
    rw [Ix.Kernel.nativeCaps_single hc] at hCe
    obtain rfl : c.1.name = C := Option.some.inj hCe
    have hf' : env'.find? c.1.name = some (.ctorInfo cvC cnP cnF) := hf
    rw [hfrC c hc] at hf'
    exact nomatch hf'
  have hfrC₁ : ∀ c, p.ctors = [c] →
      (⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ : Env md).find? c.1.name = none := by
    intro c hc
    obtain ⟨cA, hA⟩ := List.length_eq_one_iff.mp (by rw [hlenA, hc]; rfl : ctorsA.length = 1)
    obtain ⟨c', hc', hCname, -, hfresh, -, -, -, -, -⟩ := hrunOf 0 cA (by rw [hA]; rfl)
    have hcc : c = c' := by rw [hc] at hc'; simpa using hc'
    subst hcc
    rw [← hCname]; exact hfresh
  have hcapsLaws₀ : ∀ {env' : Env md} (m' : EnvModel V env'),
      (∀ c, p.ctors = [c] → env'.find? c.1.name = none) →
      FormerData m' cvTa (p.nP + p.nIdx) p.resSort ppsAll →
      (∀ ψ, m'.acval p.cvT.name ψ = sumTyAV (p.resSort.eval ψ) (ppsAll ψ) []) →
      CapsLawsAt m' p.cvT.name cvTa (nativeBlockCaps p) :=
    fun m' hfrC hFD' hleaf => capsLawsAt_nativeBlock m' p cvTa
      ⟨hetaFresh m' hfrC, fun hu _ => fixEmptyUnitLaw hleaf hFD'.read hFD'.okTy (fun ψ => hunitParams ψ hu)⟩
  have hicwT : Ix.Kernel.IndCapsWF (.indInfo cvTa (nativeBlockCaps p)) := by
    have hsome : (cvTa.type.stripPis (p.nP + p.nIdx)).isSome = true := by rw [hstripT]; rfl
    refine indCapsWF_nativeBlock (Ix.Kernel.IndCapsWF.of_caps ?_ ?_)
    · intro hu
      rw [(Ix.Kernel.nativeCaps_arity p).1 hu]
      exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right _ _) hsome
    · intro he
      rw [(Ix.Kernel.nativeCaps_arity p).2 he]
      exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right _ _) hsome
  -- Dummy former stage
  obtain ⟨mpI₀, hacI₀⟩ : ∃ mpI₀ : EnvModelM V μ ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩,
      mpI₀.base2.acval = acvalWith mp.base2.acval cvTa.name
        (fun ψ => sumTyAV (p.resSort.eval ψ) (ppsAll ψ) ([] : List (List AnnotTerm))) :=
    stageSumFormerJ mp hE (hfr env) hccvT hTname₀ hFD (fun _ => []) (fun _ _ _ => rfl)
      (fun _ _ h => nomatch h) (fun _ _ _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
      (nativeBlockCaps p) hicwT
      (fun m₂ hac => by
        rw [hTname]
        exact hcapsLaws₀ m₂ hfrC₁
          (hFD.cross (c₀ := .indInfo cvTa (nativeBlockCaps p)) hTfresh
            (ConsCrossAt.ofNtc fun _ h => nomatch h) hcbT m₂ hac)
          (fun ψ => by rw [hac, ← hTname]; exact congrFun acvalWith_self ψ))
  have hFD_I₀ : FormerData mpI₀.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll :=
    hFD.cross (c₀ := .indInfo cvTa (nativeBlockCaps p)) hTfresh
      (ConsCrossAt.ofNtc fun _ h => nomatch h) hcbT mpI₀.base2 hacI₀
  have hleafT₀ : ∀ ψ, ∃ B, mpI₀.base2.acval p.cvT.name ψ
      = mkLamsC (p.resSort.eval ψ + 1) (ppsAll ψ) B := by
    intro ψ
    rw [hacI₀, ← hTname, acvalWith_self]
    exact ⟨_, rfl⟩
  have hIdx : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      IdxOk (uAV ψ) ρp (Ids ψ) ∧ FieldsValid ρp (Ids ψ) := by
    intro ψ ρp hρp
    refine ⟨?_, idxValid_of mpI₀ hopT2 hFD_I₀ ψ ρp hρp⟩
    have := idxOkJ (hS mpI₀) hopT2 hsorts hFD_I₀ (restrictΨ p.cvT.levelParams ψ) ρp
      (by rw [hppsR]; exact hρp)
    rw [hppsR] at this
    exact this
  -- Constructors' data at dummy former
  obtain ⟨idxF₀, dsF₀, esF₀, srcsF₀, fvsPF₀, xFvsF₀, xrestF₀, eissF₀, tssF₀, hcf₀⟩ :=
    fixCtorFunsJ (hJ mpI₀) hI (hS mpI₀) hfT_I hlpsT hZall hFOk hrunOf'
  let Fss₀ : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => fssOfR p.nP (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  let Ess₀ : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => essOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  let Eiss₀ : (LevelParam → Nat) → List (List (List AnnotTerm)) :=
    fun ψ => eissOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  let Tlss₀ : (LevelParam → Nat) → List (List (List (Nat × Nat × AnnotTerm))) :=
    fun ψ => tlssOfR (fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ ctorsA 0)
  have hFss₀D : ∀ ψ j cA, ctorsA[j]? = some cA →
      (Fss₀ ψ).getD j [] = ((dsF₀ j ψ).drop p.nP).map (·.2.2) :=
    fun ψ j cA hj => fssOfR_fixCtorDataList_getD hj
  have hEss₀D : ∀ ψ j cA, ctorsA[j]? = some cA → (Ess₀ ψ).getD j [] = esF₀ j ψ :=
    fun ψ j cA hj => essOfR_fixCtorDataList_getD hj
  have hEiss₀D : ∀ ψ j cA, ctorsA[j]? = some cA → (Eiss₀ ψ).getD j [] = eissF₀ j ψ :=
    fun ψ j cA hj => eissOfR_fixCtorDataList_getD hj
  have hTlss₀D : ∀ ψ j cA, ctorsA[j]? = some cA → (Tlss₀ ψ).getD j [] = tssF₀ j ψ :=
    fun ψ j cA hj => tlssOfR_fixCtorDataList_getD hj
  have hlenFss₀ : ∀ ψ, (Fss₀ ψ).length = ctorsA.length := by
    intro ψ; show (fssOfR _ _).length = _; rw [fssOfR_length, fixCtorDataList_length]
  have hlenEss₀ : ∀ ψ, (Ess₀ ψ).length = ctorsA.length := by
    intro ψ; show (essOfR _).length = _; rw [essOfR_length, fixCtorDataList_length]
  have hlenFs₀ : ∀ ψ j cA, ctorsA[j]? = some cA → ((Fss₀ ψ).getD j []).length = cA.2 := by
    intro ψ j cA hj; rw [hFss₀D ψ j cA hj]; simp [(hcf₀ j cA hj).len ψ]
  have hksLen : ∀ j cA, ctorsA[j]? = some cA → (ksF j).length = cA.2 :=
    fun j cA hj => (hcf₀ j cA hj).ksLen
  have hC₀ : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp (Ids ψ) (ksF j) (tssF₀ j ψ)
        (((dsF₀ j ψ).drop p.nP).map (·.2.2)) (eissF₀ j ψ) (esF₀ j ψ) ∧
      ChainValidFacts p.nP cA.2 ρp (ksF j) (tssF₀ j ψ) (((dsF₀ j ψ).drop p.nP).map (·.2.2))
        (eissF₀ j ψ) (esF₀ j ψ) := by
    intro j cA hj ψ ρp hρp
    obtain ⟨c, -, -, -, -, -, -, _, -, hCtor⟩ := hrunOf j cA hj
    exact ⟨fixChainFactsJ (hJ mpI₀) hI (hS mpI₀) hCtor hProp' hFD_I₀ hleafT₀ (hcf₀ j cA hj) (uAV ψ) ψ ρp hρp,
      fixChainValidFactsJ (hJ mpI₀) hI (hS mpI₀) hCtor hProp' hFD_I₀ hleafT₀ (hcf₀ j cA hj) ψ ρp hρp⟩
  have hX₀ : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      XChainsOk (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ) ∧
      ∀ X, X ∈ˢ lfpFamSpace V (p.resSort.eval ψ) (idxSet (uAV ψ) ρp (Ids ψ)) →
        ∀ t, t ∈ˢ idxSet (uAV ψ) ρp (Ids ψ) →
        SumFieldsValid (cons t (cons X ρp))
          (chainsXI (uAV ψ) (Ids ψ) (Ids ψ).length rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ)) := by
    intro ψ ρp hρp
    refine xChainsOk_of (nP := p.nP) (hIdx ψ ρp hρp).1 (hIdx ψ ρp hρp).2 (hlenFss₀ ψ) hrss ?_ ?_
    · intro j hj
      obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
      rw [hlenFs₀ ψ j cA hjA, hFss₀D ψ j cA hjA, hEss₀D ψ j cA hjA, hEiss₀D ψ j cA hjA,
        hTlss₀D ψ j cA hjA]
      exact (hC₀ j cA hjA ψ ρp hρp).1
    · intro j hj
      obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
      rw [hlenFs₀ ψ j cA hjA, hFss₀D ψ j cA hjA, hEss₀D ψ j cA hjA, hEiss₀D ψ j cA hjA,
        hTlss₀D ψ j cA hjA]
      exact (hC₀ j cA hjA ψ ρp hρp).2
  let leafT : (LevelParam → Nat) → AnnotTerm := fun ψ =>
    nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) (Ids ψ) rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ)
  have hzero : (Ix.Kernel.nativeCaps p).unitlike = true →
      ∃ (c cA : ConstantVal md × Nat), p.ctors = [c] ∧ ctorsA = [cA] ∧ ctorsA[0]? = some cA ∧
        p.nIdx = 0 ∧ c.2 = 0 ∧ cA.2 = 0 ∧
        (∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (ts : List V),
          SpineFit ρ ((ppsAll ψ).map (·.2.2)) ts →
          ts.foldl SetTheory.app (interp V ρ
              (nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) [] rss (Tlss₀ ψ) (Eiss₀ ψ)
                (Fss₀ ψ) (Ess₀ ψ)))
            = sumSet (p.resSort.eval ψ) (sumFibre (p.resSort.eval ψ) (consList ts ρ)
                [[] ++ [idxEqAV []]])) ∧
        ∀ ψ, Ids ψ = [] := by
    intro hu
    obtain ⟨c, hc, hI, hz⟩ := hunitOf hu
    obtain ⟨cA, hA⟩ := List.length_eq_one_iff.mp (by rw [hlenA, hc]; rfl : ctorsA.length = 1)
    have h0 : ctorsA[0]? = some cA := by rw [hA]; rfl
    have hzA : cA.2 = 0 := by rw [hnFc 0 cA c h0 (by rw [hc]; rfl)]; exact hz
    have hIds0 : ∀ ψ, Ids ψ = [] := fun ψ => List.length_eq_zero_iff.mp (by rw [hlenIds, hI])
    have hFss0 : ∀ ψ, Fss₀ ψ = [[]] := by
      intro ψ
      obtain ⟨Fs, hFs⟩ := List.length_eq_one_iff.mp (by rw [hlenFss₀, hA]; rfl : (Fss₀ ψ).length = 1)
      have := hlenFs₀ ψ 0 cA h0
      rw [hFs, hzA] at this
      simp only [List.getD_cons_zero] at this
      rw [hFs, List.length_eq_zero_iff.mp this]
    have hEss0 : ∀ ψ, Ess₀ ψ = [[]] := by
      intro ψ
      obtain ⟨Es, hEs⟩ := List.length_eq_one_iff.mp (by rw [hlenEss₀, hA]; rfl : (Ess₀ ψ).length = 1)
      have hE0 : Es = esF₀ 0 ψ := by have := hEss₀D ψ 0 cA h0; rwa [hEs] at this
      have hlen : (esF₀ 0 ψ).length = 0 := by have := (hcf₀ 0 cA h0).lenE ψ; rwa [hI] at this
      rw [hEs, hE0, List.length_eq_zero_iff.mp hlen]
    refine ⟨c, cA, hc, hA, h0, hI, hz, hzA, ?_, hIds0⟩
    intro ψ ρ ts hsp
    have hlenP : (ppsAll ψ).length = p.nP := by rw [hFD.len ψ, hI, Nat.add_zero]
    have hρp : Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse (consList ts ρ) := by
      rw [List.take_of_length_le (Nat.le_of_eq hlenP)]
      simpa using sat_of_spineFit (Sat_nil V ρ) hsp
    have hX := (hX₀ ψ (consList ts ρ) hρp).1
    rw [hIds0] at hX
    refine fixFoldSingle (Fs := []) hlenP (hEss0 ψ) hsp hX ?_
    rw [hFss0, hEss0]; exact chainsRealI_zero
  have hunitFix : ∀ {env' : Env md} (m' : EnvModel V env'),
      FormerData m' cvTa (p.nP + p.nIdx) p.resSort ppsAll →
      (∀ ψ, m'.acval p.cvT.name ψ = leafT ψ) →
      (Ix.Kernel.nativeCaps p).unitlike = true →
      ∀ φ', UnitLaw m' φ' p.cvT.name cvTa (Ix.Kernel.nativeCaps p) := by
    intro env' m' hFD' hleaf hu φ'
    obtain ⟨c, cA, hc, hA, h0, hI, hz, hzA, hfoldZ, hIds0⟩ := hzero hu
    have hleaf' : ∀ ψ, m'.acval p.cvT.name ψ
        = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) [] rss (Tlss₀ ψ) (Eiss₀ ψ)
            (Fss₀ ψ) (Ess₀ ψ) := by
      intro ψ; rw [hleaf ψ]; show nativeTyAVI _ _ _ (Ids ψ) _ _ _ _ _ = _; rw [hIds0]
    exact fixFibreUnitLaw (u := uAV) (w := fun ψ => p.resSort.eval ψ) (rss := rss)
      (tlss := Tlss₀) (eiss := Eiss₀) (Fss₀ := Fss₀) (Ess := Ess₀) hleaf' hfoldZ hFD'.read
      hFD'.okTy (fun ψ => hunitParams ψ hu)
  have hcapsLawsF : ∀ {env' : Env md} (m' : EnvModel V env'),
      (∀ c, p.ctors = [c] → env'.find? c.1.name = none) →
      FormerData m' cvTa (p.nP + p.nIdx) p.resSort ppsAll →
      (∀ ψ, m'.acval p.cvT.name ψ = leafT ψ) →
      CapsLawsAt m' p.cvT.name cvTa (nativeBlockCaps p) :=
    fun m' hfrC hFD' hleaf => capsLawsAt_nativeBlock m' p cvTa
      ⟨hetaFresh m' hfrC, hunitFix m' hFD' hleaf⟩
  -- Real former stage
  have hlpsA : ∀ cA ∈ ctorsA, cA.1.levelParams = p.cvT.levelParams := by
    intro cA hcA
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
    obtain ⟨-, -, -, hlps, -, -, -, -, -, -⟩ := hrunOf j cA hj
    exact hlps
  have hcds₀Params : ∀ ψ₁ ψ₂ : LevelParam → Nat, (∀ q ∈ cvTa.levelParams, ψ₁ q = ψ₂ q) →
      fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ₁ ctorsA 0
        = fixCtorDataList dsF₀ esF₀ ksF eissF₀ tssF₀ ψ₂ ctorsA 0 := by
    intro ψ₁ ψ₂ hφ
    refine fixCtorDataList_congr ctorsA 0 fun i hi => ?_
    rw [Nat.zero_add]
    obtain ⟨cAi, hi'⟩ : ∃ cAi, ctorsA[i]? = some cAi := ⟨_, List.getElem?_eq_getElem hi⟩
    have hlpsi := hlpsA cAi (List.mem_of_getElem? hi')
    have hφ' : ∀ q ∈ cAi.1.levelParams, ψ₁ q = ψ₂ q := fun q hq =>
      hφ q (by rw [hlpsT, ← hlpsi]; exact hq)
    obtain ⟨h1, h2⟩ := (hcf₀ i cAi hi').params ψ₁ ψ₂ hφ'
    exact ⟨h1, h2, (hcf₀ i cAi hi').eissParams ψ₁ ψ₂ hφ', (hcf₀ i cAi hi').tssParams ψ₁ ψ₂ hφ'⟩
  obtain ⟨mpI, hacI⟩ : ∃ mpI : EnvModelM V μ ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩,
      mpI.base2.acval = acvalWith mp.base2.acval cvTa.name
        (fun ψ => nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ)
          (((ppsAll ψ).drop p.nP).map (·.2.2)) rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ)) :=
    stageFixFormerJ mp hE (hfr env) hccvT hTname₀ hFD uAV rss Tlss₀ Eiss₀ Fss₀ Ess₀
      (fun ψ₁ ψ₂ hφ => by
        refine ⟨hUparams ψ₁ ψ₂ (fun q hq => hφ q (by rw [hlpsT]; exact hq)), ?_, ?_, ?_, ?_⟩
        · show tlssOfR _ = tlssOfR _; rw [hcds₀Params ψ₁ ψ₂ hφ]
        · show eissOfR _ = eissOfR _; rw [hcds₀Params ψ₁ ψ₂ hφ]
        · show fssOfR _ _ = fssOfR _ _; rw [hcds₀Params ψ₁ ψ₂ hφ]
        · show essOfR _ = essOfR _; rw [hcds₀Params ψ₁ ψ₂ hφ])
      (fun ψ => by
        refine chainsXI_below_of (n := ctorsA.length) (hIdsBelow ψ) (hlenFss₀ ψ) ?_ ?_ ?_ ?_ ?_
        · intro j hj i
          obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
          rw [hTlss₀D ψ j cA hjA]; exact (hcf₀ j cA hjA).tssBelow ψ i
        · intro j hj i E hE
          obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
          rw [hEiss₀D ψ j cA hjA] at hE; rw [hTlss₀D ψ j cA hjA]
          exact (hcf₀ j cA hjA).eissBelow ψ i E hE
        · intro j hj
          obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
          rw [hFss₀D ψ j cA hjA]
          have := (DomsBelow.drop p.nP ((hcf₀ j cA hjA).below ψ)).fields
          rwa [Nat.zero_add] at this
        · intro j hj
          obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
          rw [hEss₀D ψ j cA hjA]; exact (hcf₀ j cA hjA).lenE ψ
        · intro j hj E hE
          obtain ⟨cA, hjA⟩ : ∃ cA, ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hj⟩
          rw [hEss₀D ψ j cA hjA] at hE; rw [hlenFs₀ ψ j cA hjA]
          exact (hcf₀ j cA hjA).belowE ψ E hE)
      hIdx (fun ψ ρp hρp => (hX₀ ψ ρp hρp).1) (fun ψ ρp hρp => (hX₀ ψ ρp hρp).2)
      (nativeBlockCaps p) hicwT
      (fun m₂ hac => by
        rw [hTname]
        exact hcapsLawsF m₂ hfrC₁
          (hFD.cross (c₀ := .indInfo cvTa (nativeBlockCaps p)) hTfresh
            (ConsCrossAt.ofNtc fun _ h => nomatch h) hcbT m₂ hac)
          (fun ψ => by rw [hac, ← hTname]; exact congrFun acvalWith_self ψ))
  have hacI' : mpI.base2.acval = acvalWith mp.base2.acval p.cvT.name
      (fun ψ => nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) (Ids ψ) rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ)
        (Ess₀ ψ)) := by rw [hacI, hTname]
  have hacI₀' : mpI₀.base2.acval = acvalWith mp.base2.acval p.cvT.name
      (fun ψ => sumTyAV (p.resSort.eval ψ) (ppsAll ψ) []) := by rw [hacI₀, hTname]
  have hleafT_I : ∀ ψ, mpI.base2.acval p.cvT.name ψ
      = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) (Ids ψ) rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ)
          (Ess₀ ψ) := fun ψ => by rw [hacI', acvalWith_self]
  have hleafT_I' : ∀ ψ, ∃ B, mpI.base2.acval p.cvT.name ψ
      = mkLamsC (p.resSort.eval ψ + 1) (ppsAll ψ) B := fun ψ => by rw [hleafT_I ψ]; exact ⟨_, rfl⟩
  have hleafClosed : ∀ ψ, Term.bvarsBelow 0 (nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ)
      (Ids ψ) rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ) (Ess₀ ψ)).erase := by
    intro ψ
    have := mpI.base2.cval_closedL p.cvT.name ψ
    rwa [hleafT_I ψ] at this
  have hFD_I : FormerData mpI.base2 cvTa (p.nP + p.nIdx) p.resSort ppsAll :=
    hFD.cross (c₀ := .indInfo cvTa (nativeBlockCaps p)) hTfresh
      (ConsCrossAt.ofNtc fun _ h => nomatch h) hcbT mpI.base2 hacI
  -- Constructors' data at real former
  obtain ⟨idxF, dsF, esF, srcsF, fvsPF, xFvsF, xrestF, eissF, tssF, hcf⟩ :=
    fixCtorFunsJ (hJ mpI) hI (hS mpI) hfT_I hlpsT hZall hFOk hrunOf'
  have hident : ∀ j cA, ctorsA[j]? = some cA →
      idxF j = idxF₀ j ∧ (∀ ψ, esF j ψ = esF₀ j ψ) ∧ (∀ ψ, eissF j ψ = eissF₀ j ψ) ∧
      (∀ ψ, tssF j ψ = tssF₀ j ψ) ∧
      ∀ ψ i, i < cA.2 → (ksF j).getD i .ordinary ≠ .recursive →
        (ksF j).getD i .ordinary ≠ .reflexive →
        ((dsF j ψ).getD (p.nP + i) default).2.2 = ((dsF₀ j ψ).getD (p.nP + i) default).2.2 := by
    intro j cA hj
    obtain ⟨h1, -, -, -, h5, h6, h7, h8⟩ := fixCtorDataI_ident hacI' hacI₀' hTfresh'
      (by rw [← hTname₀]; exact hpshapeT) (hcf j cA hj) (hcf₀ j cA hj)
    exact ⟨h1, h5, h6, h7, h8⟩
  have hEss : ∀ ψ, essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0) = Ess₀ ψ := by
    intro ψ
    refine essOfR_fixCtorDataList_congr ctorsA 0 fun i hi => ?_
    rw [Nat.zero_add]
    obtain ⟨cAi, hi'⟩ : ∃ cAi, ctorsA[i]? = some cAi := ⟨_, List.getElem?_eq_getElem hi⟩
    exact (hident i cAi hi').2.1 ψ
  have hTlss : ∀ ψ, tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0) = Tlss₀ ψ := by
    intro ψ
    refine tlssOfR_fixCtorDataList_congr ctorsA 0 fun i hi => ?_
    rw [Nat.zero_add]
    obtain ⟨cAi, hi'⟩ : ∃ cAi, ctorsA[i]? = some cAi := ⟨_, List.getElem?_eq_getElem hi⟩
    exact (hident i cAi hi').2.2.2.1 ψ
  have hEiss : ∀ ψ, eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0) = Eiss₀ ψ := by
    intro ψ
    refine eissOfR_fixCtorDataList_congr ctorsA 0 fun i hi => ?_
    rw [Nat.zero_add]
    obtain ⟨cAi, hi'⟩ : ∃ cAi, ctorsA[i]? = some cAi := ⟨_, List.getElem?_eq_getElem hi⟩
    exact (hident i cAi hi').2.2.1 ψ
  let Fss : (LevelParam → Nat) → List (List AnnotTerm) :=
    fun ψ => fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)
  have hFssD : ∀ ψ j cA, ctorsA[j]? = some cA →
      (Fss ψ).getD j [] = ((dsF j ψ).drop p.nP).map (·.2.2) :=
    fun ψ j cA hj => fssOfR_fixCtorDataList_getD hj
  have hlenFss : ∀ ψ, (Fss ψ).length = ctorsA.length := by
    intro ψ; show (fssOfR _ _).length = _; rw [fssOfR_length, fixCtorDataList_length]
  have hlenFs : ∀ ψ j cA, ctorsA[j]? = some cA → ((Fss ψ).getD j []).length = cA.2 := by
    intro ψ j cA hj; rw [hFssD ψ j cA hj]; simp [(hcf j cA hj).len ψ]
  have hframes : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ ↔
          Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ) ∧
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ →
          FieldsOkB (p.resSort.eval ψ) ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          FieldsValid ρ (((dsF j ψ).drop p.nP).map (·.2.2)) ∧
          (∀ bs : List V, SpineFit ρ (((dsF j ψ).drop p.nP).map (·.2.2)) bs →
            (∀ E ∈ esF j ψ, WellDenotedV V (consList bs ρ) E) ∧
            SpineFit ρ (Ids ψ) (idxValsAt ρ (esF j ψ) bs))) := by
    intro j cA hj
    obtain ⟨c, -, -, -, -, -, -, _, -, hCtor⟩ := hrunOf j cA hj
    obtain ⟨hiff, hfields, -⟩ := ctorFramesGenJ (hJ mpI) (hS mpI) hCtor hProp' hFD_I
      (hcf j cA hj).toCtorDataI hleafT_I'
    exact ⟨hiff, fun ψ ρ h => ⟨(hfields ψ ρ h).1, (hfields ψ ρ h).2.1, (hfields ψ ρ h).2.2.2⟩⟩
  have hsortsOf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∃ sorts : List Level, sortss[j]? = some sorts ∧ sorts.length = cA.2 ∧
      (∀ k, k < cA.2 → p.isProp = false → ∀ φ : LevelParam → Nat,
        Level.eval φ (sorts.getD k .zero) ≤ Level.eval φ p.resSort) ∧
      (∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
        Sat V (((dsF j ψ).take p.nP).map (·.2.2)).reverse ρ →
        (p.isProp = false →
          FieldsBound (p.resSort.eval ψ) ρ (((dsF j ψ).drop p.nP).map (·.2.2))) ∧
        ∀ k, k < cA.2 → ∀ as : List V,
          SpineFit ρ ((((dsF j ψ).drop p.nP).map (·.2.2)).take k) as →
          interp V (consList as ρ) ((((dsF j ψ).drop p.nP).map (·.2.2)).getD k default)
            ∈ˢ (univ ((sorts.getD k .zero).eval ψ) : V)) := by
    intro j cA hj
    obtain ⟨c, -, -, -, -, -, -, sorts, hsj, hCtor⟩ := hrunOf j cA hj
    obtain ⟨-, hfields, hlenS', hleq, hmem⟩ := ctorFramesGenJ (hJ mpI) (hS mpI) hCtor hProp' hFD_I
      (hcf j cA hj).toCtorDataI hleafT_I'
    exact ⟨sorts, hsj, hlenS', hleq, fun ψ ρ h => ⟨(hfields ψ ρ h).2.2.1, hmem ψ ρ h⟩⟩
  have hC : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainFacts (uAV ψ) (p.resSort.eval ψ) p.nP cA.2 ρp (Ids ψ) (ksF j) (tssF j ψ)
        (((dsF j ψ).drop p.nP).map (·.2.2)) (eissF j ψ) (esF j ψ) := by
    intro j cA hj ψ ρp hρp
    obtain ⟨c, -, -, -, -, -, -, _, -, hCtor⟩ := hrunOf j cA hj
    exact fixChainFactsJ (hJ mpI) hI (hS mpI) hCtor hProp' hFD_I hleafT_I' (hcf j cA hj) (uAV ψ) ψ ρp hρp
  have hreal : ∀ (ψ : LevelParam → Nat) (ρp : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρp →
      ChainsRealI (fixFamI (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) (Ids ψ).length rss (Tlss₀ ψ) (Eiss₀ ψ)
          (Fss₀ ψ) (Ess₀ ψ)) (uAV ψ) (p.resSort.eval ψ) ρp (Ids ψ) rss (Tlss₀ ψ) (Eiss₀ ψ) (Fss₀ ψ)
        (Fss ψ) (Ess₀ ψ) :=
    declNativeBlockNoRecJ_real_chains hlenIds hlenPps hIdx hcf₀ hcf hident hleafT_I hleafClosed
      (fun j cA hj ψ ρp hρp => (hC₀ j cA hj ψ ρp hρp).1) hC
      (fun ψ ρp hρp => (hX₀ ψ ρp hρp).1)
  -- Constructors' loop
  have hFssParams : ∀ ψ₁ ψ₂ : LevelParam → Nat, (∀ q ∈ p.cvT.levelParams, ψ₁ q = ψ₂ q) →
      fssOf p.nP (ctorDataList dsF esF ψ₁ ctorsA 0) = fssOf p.nP (ctorDataList dsF esF ψ₂ ctorsA 0) := by
    intro ψ₁ ψ₂ hφ
    have hcds : ctorDataList dsF esF ψ₁ ctorsA 0 = ctorDataList dsF esF ψ₂ ctorsA 0 := by
      refine ctorDataList_params fun i hi => ?_
      rw [Nat.zero_add]
      obtain ⟨cAi, hi'⟩ : ∃ cAi, ctorsA[i]? = some cAi := ⟨_, List.getElem?_eq_getElem hi⟩
      have hlpsi := hlpsA cAi (List.mem_of_getElem? hi')
      exact (hcf i cAi hi').params ψ₁ ψ₂ (fun q hq => hφ q (by rw [← hlpsi]; exact hq))
    rw [hcds]
  have hcdMem : ∀ ψ i cd, (ctorDataList dsF esF ψ ctorsA 0)[i]? = some cd →
      ∃ cA, ctorsA[i]? = some cA ∧ cd = (cA.1.name, cA.2, dsF i ψ, esF i ψ) := by
    intro ψ i cd hi
    rw [ctorDataList_getElem?, Nat.zero_add] at hi
    cases h : ctorsA[i]? with
    | none => rw [h] at hi; exact nomatch hi
    | some cA => rw [h] at hi; exact ⟨cA, rfl, (Option.some.inj hi).symm⟩
  have hFssBelow : ∀ ψ : LevelParam → Nat, ∀ Fs ∈ fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0),
      FieldsBelow p.nP Fs := by
    intro ψ Fs hFs
    obtain ⟨cd, hcdm, rfl⟩ := List.mem_map.mp hFs
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hcdm
    obtain ⟨cA, hiA, rfl⟩ := hcdMem ψ i cd hi
    have := (DomsBelow.drop p.nP ((hcf i cA hiA).below ψ)).fields
    rwa [Nat.zero_add] at this
  have hFssOkP : ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ →
      SumFieldsOkB (p.resSort.eval ψ) ρ (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0)) ∧
      SumFieldsValid ρ (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0)) := by
    intro ψ ρ hρ
    constructor
    · intro Fs hFs
      obtain ⟨cd, hcdm, rfl⟩ := List.mem_map.mp hFs
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hcdm
      obtain ⟨cA, hiA, rfl⟩ := hcdMem ψ i cd hi
      exact ((hframes i cA hiA).2 ψ ρ (((hframes i cA hiA).1 ψ ρ).mp hρ)).1
    · intro Fs hFs
      obtain ⟨cd, hcdm, rfl⟩ := List.mem_map.mp hFs
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hcdm
      obtain ⟨cA, hiA, rfl⟩ := hcdMem ψ i cd hi
      exact ((hframes i cA hiA).2 ψ ρ (((hframes i cA hiA).1 ψ ρ).mp hρ)).2.1
  have hfold : ∀ j cA, ctorsA[j]? = some cA → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
      Sat V (((ppsAll ψ).take p.nP).map (·.2.2)).reverse ρ →
      ∀ bs : List V, SpineFit ρ (((dsF j ψ).drop p.nP).map (·.2.2)) bs →
        interp V (consList bs ρ)
            (AnnotTerm.mkAppN (leafT ψ) (paramBvars p.nP cA.2 ++ esF j ψ))
          = sumSet (p.resSort.eval ψ) (sumFibre (p.resSort.eval ψ)
              (consList (idxValsAt ρ (esF j ψ) bs) ρ)
              (rChains p.nIdx p.nIdx (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0))
                (essOf (ctorDataList dsF esF ψ ctorsA 0)))) := by
    intro j cA hj ψ ρ hρ bs hsp
    have hlenB : bs.length = cA.2 := by rw [hsp.length_eq]; simp [(hcf j cA hj).len ψ]
    have hspE : SpineFit ρ (Ids ψ) ((esF j ψ).map (interp V (consList bs ρ))) :=
      (((hframes j cA hj).2 ψ ρ (((hframes j cA hj).1 ψ ρ).mp hρ)).2.2 bs hsp).2
    have hleaf := fixLeafApp (nP := p.nP) (hlenPps ψ) (hX₀ ψ ρ hρ).1 hρ
      (A := leafT ψ) (fun σ => interp_closed V (hleafClosed ψ) σ _) (as := bs) (Eis := esF j ψ) hspE
    rw [hlenB] at hleaf
    rw [paramBvars_eq_paramBvarsAt, hleaf,
      fixFamI_app_eq_sum (hX₀ ψ ρ hρ).1 (hreal ψ ρ hρ) hspE]
    show sumSet _ (sumFibre _ _ (rChains (Ids ψ).length (Ids ψ).length (Fss ψ) (Ess₀ ψ))) = _
    rw [hlenIds, ← hEss ψ]
    show sumSet _ (sumFibre _ _ (rChains _ _ (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
      (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)))) = _
    rw [fssOfR_fixCtorDataList, essOfR_fixCtorDataList]
    rfl
  have hcapsLaws : ∀ {env' : Env md} (m' : EnvModel V env'),
      ((Ix.Kernel.nativeCaps p).unitlike = false → (Ix.Kernel.nativeCaps p).eta = true →
        env'.find? (projFnName p.cvT.name 0) = none) →
      FormerData m' cvTa (p.nP + p.nIdx) p.resSort ppsAll →
      (∀ ψ, m'.acval p.cvT.name ψ = leafT ψ) →
      (∀ cA, ctorsA = [cA] → ∀ ψ, m'.acval cA.1.name ψ
        = sumMkAV (p.resSort.eval ψ) 0 (dsF 0 ψ) (((dsF 0 ψ).drop p.nP).map (·.2.2))
            (uChains (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0)))) →
      CapsLawsAt m' p.cvT.name cvTa (nativeBlockCaps p) := by
    intro env' m' hfr hFD' hleaf hC'
    refine capsLawsAt_nativeBlock m' p cvTa ?_
    by_cases hu : (Ix.Kernel.nativeCaps p).unitlike = true
    · refine ⟨fun _ _ φ' => ?_, hunitFix m' hFD' hleaf⟩
      obtain ⟨c, cA, hc, hA, h0, hI, hz, hzA, hfoldZ, hIds0⟩ := hzero hu
      have hleaf' : ∀ ψ, m'.acval p.cvT.name ψ
          = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) [] rss (Tlss₀ ψ) (Eiss₀ ψ)
              (Fss₀ ψ) (Ess₀ ψ) := by
        intro ψ; rw [hleaf ψ]; show nativeTyAVI _ _ _ (Ids ψ) _ _ _ _ _ = _; rw [hIds0]
      obtain ⟨c', hc', hCname, -, -, -, -, -, -, -⟩ := hrunOf 0 cA h0
      have hcc : c = c' := by rw [hc] at hc'; simpa using hc'
      subst hcc
      have hlenD : ∀ ψ, (dsF 0 ψ).length = p.nP := by
        intro ψ; rw [(hcf 0 cA h0).len ψ, hzA, Nat.add_zero]
      have hdrop : ∀ ψ, ((dsF 0 ψ).drop p.nP).map (·.2.2) = [] := by
        intro ψ; rw [List.drop_eq_nil_of_le (Nat.le_of_eq (hlenD ψ))]; rfl
      have hfss : ∀ ψ, fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0) = [[]] := by
        intro ψ
        obtain ⟨Fs, hFs⟩ := List.length_eq_one_iff.mp
          (by rw [fssOf_length, ctorDataList_length, hA]; rfl :
            (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0)).length = 1)
        have h0' : (fssOf p.nP (ctorDataList dsF esF ψ ctorsA 0))[0]?
            = some (((dsF 0 ψ).drop p.nP).map (·.2.2)) := by
          rw [fssOf_getElem?, ctorDataList_getElem?, h0, Nat.zero_add]; rfl
        rw [hFs, hdrop] at h0'
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0'
        rw [hFs, h0']
      have hleafC : ∀ C, (Ix.Kernel.nativeCaps p).etaCtor = some C → ∀ ψ, m'.acval C ψ
          = sumMkAV (p.resSort.eval ψ) 0 (dsF 0 ψ) [] (uChains [[]]) := by
        intro C hCe ψ
        rw [Ix.Kernel.nativeCaps_single hc] at hCe
        obtain rfl : c.1.name = C := Option.some.inj hCe
        rw [← hCname, hC' cA hA ψ, hdrop, hfss]
      refine fixFibreEtaLaw0 (u := uAV) (w := fun ψ => p.resSort.eval ψ) (rss := rss)
        (tlss := Tlss₀) (eiss := Eiss₀) (Fss₀ := Fss₀) (Ess := Ess₀) (ds := fun ψ => dsF 0 ψ)
        (by rw [Ix.Kernel.nativeCaps_single hc]; exact hz) hleaf' hfoldZ hleafC hFD'.read
        hFD'.okTy ?_
        (fun ψ => by rw [Ix.Kernel.nativeCaps_single hc]; show p.nP = _; rw [hFD.len ψ, hI, Nat.add_zero])
      intro ψ ρ as hsp
      have hl := hsp.length_eq
      refine (spineFit_iff_of_sat_iff (Ds₁ := (ppsAll ψ).map (·.2.2))
        (Ds₂ := (dsF 0 ψ).map (·.2.2))
        (by rw [List.length_map, List.length_map, hFD.len ψ, hI, Nat.add_zero, hlenD ψ])
        (fun ρ' => ?_) ρ as hl).mp hsp
      have := (hframes 0 cA h0).1 ψ ρ'
      rwa [List.take_of_length_le (by rw [hFD.len ψ, hI, Nat.add_zero]; exact Nat.le_refl _),
        List.take_of_length_le (Nat.le_of_eq (hlenD ψ))] at this
    · have hu' : (Ix.Kernel.nativeCaps p).unitlike = false := by simpa using hu
      exact fixCapsLawsAt_vacuous m' hu' (hfr hu')
  let Inv : ∀ {env' : Env md}, EnvModel V env' → Prop := fun {env'} m' =>
    env'.find? p.cvT.name = some (.indInfo cvTa (nativeBlockCaps p)) ∧
    ((Ix.Kernel.nativeCaps p).unitlike = false → (Ix.Kernel.nativeCaps p).eta = true →
      env'.find? (projFnName p.cvT.name 0) = none) ∧
    ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ConstsBound env' cA.1.type ∧ (∀ e ∈ idxF j, ConstsBound env' e) ∧
      FixCtorDataI m' env p.cvT.name p.cvT.levelParams cA.1 p.nP cA.2 p.nIdx p.resSort p.isProp
        p.large (idxF j) (dsF j) (esF j) (srcsF j) (ksF j) (fvsPF j) (xFvsF j) (xrestF j) (eissF j)
        (tssF j)
  have hInv : ∀ {env' : Env md} (m' : EnvModel V env') (cA : ConstantVal md × Nat)
      (A : (LevelParam → Nat) → AnnotTerm)
      (mC : EnvModel V ⟨.ctorInfo cA.1 p.nP cA.2 :: env'.consts⟩),
      cA ∈ ctorsA → env'.find? cA.1.name = none →
      mC.acval = acvalWith m'.acval cA.1.name A → Inv m' → Inv mC := by
    intro env' m' cA A mC hcA hfresh hac hinv
    have hTC : p.cvT.name ≠ cA.1.name := by
      intro h; have h1 := hinv.1; rw [h, hfresh] at h1; exact nomatch h1
    have hcross : ∀ e : Expr md, ConsCrossAt (.ctorInfo cA.1 p.nP cA.2) e :=
      fun _ => ConsCrossAt.ofNtc (fun _ h => nomatch h)
    refine ⟨Ix.Kernel.Env.find?_cons_of_fresh hfresh hinv.1, fun hU he => ?_, fun j cAj hj => ?_⟩
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
      obtain ⟨-, -, -, -, -, -, hpshape, -⟩ := hrunOf j cA hj
      rw [Ix.Kernel.Env.find?_cons, if_neg (fun h => by
        have h' : cA.1.name = projFnName p.cvT.name 0 := h
        have := projFnName_isProjFnShape p.cvT.name 0
        rw [← h', hpshape] at this
        exact nomatch this)]
      exact hinv.2.1 hU he
    obtain ⟨hcb, hcbI, hD⟩ := hinv.2.2 j cAj hj
    exact ⟨ConstsBound.cons _ hcb, fun e he => ConstsBound.cons _ (hcbI e he),
      hD.cross (c₀ := .ctorInfo cA.1 p.nP cA.2) hfresh hTC hcross hcb hcbI mC hac⟩
  have hidxRes_I : ∀ j cA, ctorsA[j]? = some cA → ∀ e ∈ idxF j,
      e.constsResolve ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ = true := by
    intro j cA hj e he
    obtain ⟨c, -, -, -, -, -, -, sorts, -, hCtor⟩ := hrunOf j cA hj
    obtain ⟨-, -, fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, -, -, hopF,
      -, -, hresIdx, -⟩ := hCtor
    obtain ⟨crest', hopP', hopF'⟩ := (hcf j cA hj).opens
    obtain ⟨-, hcrest⟩ := Prod.mk.inj (Option.some.inj (hopP.symm.trans hopP'))
    rw [← hcrest] at hopF'
    obtain ⟨-, hbody⟩ := Prod.mk.inj (Option.some.inj (hopF.symm.trans hopF'))
    have hlenP := openPisAtFvars_length p.nP hopP
    have hidx : idxF j = idxArgs := by
      rw [(hcf j cA hj).idxEq, ← hbody, Expr.getAppArgs_mkAppN]
      simp only [Expr.getAppArgs, List.nil_append]
      simpa only [hlenP] using List.drop_left (l₁ := fvsP) (l₂ := idxArgs)
    exact hresIdx e (by rwa [← hidx])
  have hinv₀ : Inv mpI.base2 := by
    refine ⟨hfT_I, hfreshFam₁, fun j cA hj => ?_⟩
    obtain ⟨-, -, -, -, -, htr, -, -, -, -⟩ := hrunOf j cA hj
    exact ⟨constsBound_of_constsResolve _ htr,
      fun e he => constsBound_of_constsResolve _ (hidxRes_I j cA hj e he),
      hcf j cA hj⟩
  let envI : Env md := ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩
  let envC : Env md := Ix.Kernel.consSumCtors p.nP ctorsA envI
  obtain ⟨mpC₀, hE_C, hfT_C, hFD_C, hleafT_C, hconsAll, hinvC, hextC₀⟩ :=
    ctorsLoopGenJ (hfr _) hCtors hndA hlpsT
    hlpsA hFssParams hFssBelow (fun j cA hj => (hframes j cA hj).1) hFssOkP
    (fun j cA hj ψ ρ hρ bs hsp => ((hframes j cA hj).2 ψ ρ hρ).2.2 bs hsp |>.2)
    Inv hInv (nativeBlockCaps p) leafT
    (fun m' k cA hk hinv hFD' hleaf' hleafC' => hcapsLaws m' hinv.2.1 hFD' hleaf'
      (fun cA' hA' ψ => by
        subst hA'
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact hleafC' ψ
        | succ k => exact absurd hk (by simp))) hfold
    ctorsA 0 _ mpI (fun i => by rw [Nat.zero_add]) (Nat.zero_add _) hE_I hfT_I hFD_I hleafT_I
    (fun i cA hi _ => absurd hi (Nat.not_lt_zero _))
    (fun i cA _ hi => by
      obtain ⟨-, -, -, -, hfresh, htr, -, -, -, -⟩ := hrunOf i cA hi
      exact ⟨hfresh, htr, fun e he => hidxRes_I i cA hi e he,
        (hcf i cA hi).toCtorDataI⟩)
    hinv₀
  have hcf_C : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      FixCtorFactsAt mpC₀.base2 env p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort p.isProp
        p.large idxF dsF esF srcsF ksF fvsPF xFvsF xrestF eissF tssF j cA := by
    intro j cA hj
    obtain ⟨⟨hfind, hlps, -⟩, -, -⟩ := hconsAll j cA (List.getElem?_eq_some_iff.mp hj).1 hj
    exact ⟨hfind, hlps, (hinvC.2.2 j cA hj).2.2⟩
  have hidxRes_C : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      ∀ e ∈ idxF j, e.constsResolve envC = true :=
    fun j cA hj => (hconsAll j cA (List.getElem?_eq_some_iff.mp hj).1 hj).2.1
  have hleafC_C : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA → ∀ ψ,
      mpC₀.base2.acval cA.1.name ψ
      = sumMkAV (p.resSort.eval ψ) j (dsF j ψ) (((dsF j ψ).drop p.nP).map (·.2.2))
          (uChains (fssOfR p.nP (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))) := by
    intro j cA hj ψ
    rw [fssOfR_fixCtorDataList]
    exact (hconsAll j cA (List.getElem?_eq_some_iff.mp hj).1 hj).2.2 ψ
  have hleafT_C' : ∀ ψ, mpC₀.base2.acval p.cvT.name ψ
      = nativeTyAVI (uAV ψ) (p.resSort.eval ψ) (ppsAll ψ) (Ids ψ) rss
          (tlssOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0))
          (eissOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) (Fss₀ ψ)
          (essOfR (fixCtorDataList dsF esF ksF eissF tssF ψ ctorsA 0)) := by
    intro ψ; rw [hEiss ψ, hEss ψ, hTlss ψ]; exact hleafT_C ψ
  have hextIC₀ : ModelExt mp mpC₀ := (ModelExt.plain .refl hacI hTfresh).trans hextC₀
  -- Steps A and B: transport `mp`'s `lfpBlocks` across `env → envC` and record `nativeLfpDatum`
  obtain ⟨mpC, hbC, hcovC, hextIC⟩ := declNativeBlockNoRecJ_lfp_cover
    (mpI₀_base := mpI₀.base2) rfl rfl mp hcov mpC₀ hextIC₀ hTname hlpsT hndTa hTfresh hTfresh'
    hstripT hctorsNamesEq
    (fun c hc => by
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
      obtain ⟨-, -, -, -, hfresh, -⟩ := hrunOf j c hj
      exact hfresh)
    hfT_C hFD hFD_C hcf₀ hcf_C hident hlenIds
    (fun j cA hj ψ ρp hρp => (hC₀ j cA hj ψ ρp hρp).1)
    (fun ψ ρp hρp => (hX₀ ψ ρp hρp).1)
    hreal hframes hleafT_C hleafC_C
  -- Build `NativeFamAt` at `mpC`
  have hframesR := declNativeBlockNoRecJ_framesR hlenIds hcf hident hEss hTlss hEiss
    (fun ψ ρp hρp => (hX₀ ψ ρp hρp).1) hreal hframes
  have hfamC₀ : NativeFamAt mpC₀ p cvTa cvTa ctorsA env bsT ppsAll uAV Fss₀ idxF dsF esF srcsF ksF
      fvsPF xFvsF xrestF eissF tssF :=
    { resT := hresT
      lenA := hlenA
      lenK := hlenK'
      ks := hks
      stripT := hstripT
      lpsT := hlpsT
      lpsS := hlpsT
      lpsA := hlpsA
      uParams := hUparams
      boundT := Option.isSome_iff_exists.mpr ⟨_, hfT_C⟩
      boundC := fun cA hcA => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
        exact Option.isSome_iff_exists.mpr ⟨_, (hcf_C j cA hj).1⟩
      projT := (noProjFresh_of_check hI hccvT).mono fun n hn =>
        find?_none_of_cons (Ix.Kernel.consSumCtors_find?_none hn)
      projC := fun cA hcA => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
        obtain ⟨_, _, hCtor⟩ := hrunOf' j cA hj
        obtain ⟨_, hck⟩ := hCtor.check
        exact (noProjFresh_of_check hI hck).mono fun n hn =>
          Ix.Kernel.consSumCtors_find?_none hn
      resC := fun cA hcA => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
        exact (mpC₀.base2.wf _ (List.mem_of_find?_eq_some (hcf_C j cA hj).1)).2.2.1
      idxRes := hidxRes_C
      former := hFD_C
      ctor := fun j cA hj => (hcf_C j cA hj).2.2.small
      leafT := hleafT_C'
      leafC := hleafC_C
      paramsIff := fun j cA hj => (hframes j cA hj).1
      frames := hframesR
      fieldsBound := fun hpr j cA hj ψ ρ hρ => by
        obtain ⟨_, -, -, -, hb⟩ := hsortsOf j cA hj
        exact (hb ψ ρ hρ).1 hpr }
  have hfamC : NativeFamOk mpC ⟨p, cvTa, cvTa, ctorsA⟩ :=
    hfamC₀.ok.ext (ModelExt.refl.of_base hbC)
  -- Step C: projection table stage (`checkNativeTable`), carrying `LfpCover`
  exact declNativeBlockNoRecJ_table_cover hI rfl rfl hTbl mp hT mpC hcovC hextIC hfamC
    hProp hClps hresT (by rw [← hTname₀]; exact hpshapeT) hlenA hnFc hrunOf hfT_C hlpsT hTfresh'
    (by rw [hTtype]; exact htrT) hstripT (by rw [hbC]; exact hFD_C)
    (fun j cA hj => by rw [hbC]; exact hcf_C j cA hj)
    (fun ψ => by rw [hbC]; exact hleafT_C' ψ)
    (fun j cA hj ψ => by rw [hbC]; exact hleafC_C j cA hj ψ)
    hframes hsortsOf (fun ψ ρp hρp => ⟨(hframesR ψ ρp hρp).1, (hframesR ψ ρp hρp).2.1⟩)

/-- **Environment extension** for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecRunJ_envExt {J : Judgements md} {env env₂ : Env md}
    {p₀ : NativeParts md} (h : DeclNativeBlockNoRecRunJ J env p₀ env₂) : EnvExt env env₂ := by
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp,
    hCtors, -, -, -, -, -, hTbl⟩ := h
  obtain ⟨hTn, -, hfT, hTsh⟩ := hInd.former
  obtain ⟨cvTa₀, s, bs, cvS, hc₀, -, -, hSt, rfl, henv₁S⟩ := hInd
  have hcvEq : cvTa = cvS :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁.symm.trans henv₁S))).1).1
  cases hcvEq; subst hp; subst henv₁
  have hpT : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).cvT = p₀.cvT := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpC : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).ctors = p₀.ctors := by
    simp [Ix.Kernel.NativeParts.withKinds]
  generalize hp : (p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds = p at hCtors hTbl hpT hpC
  have hX₁ : EnvExt env ⟨.indInfo cvTa (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec)
      :: env.consts⟩ := by
    refine EnvExt.cons ?_ ?_
    · show env.find? cvTa.name = none
      rw [hTn]; exact hfT
    · intro T _ _ _
      show cvTa.name ≠ projTableName T
      rw [hTn]; exact ne_projTableName_of_shape hTsh T
  obtain ⟨hlen, -, hall⟩ := hCtors
  have hrunOf : ∀ c ∈ ctorsA,
      (⟨.indInfo cvTa (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩ : Env md).find?
        c.1.name = none ∧ c.1.name.isProjFnShape = false := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hj' : j < p.ctors.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨-, _, -, hrun⟩ := hall j p.ctors[j] c (List.getElem?_eq_getElem hj') hj
    obtain ⟨hCn, -, hfC, hshC⟩ := hrun.names
    rw [hCn]; exact ⟨hfC, hshC⟩
  have hnames : ctorsA.map (·.1.name) = p.ctors.map (·.1.name) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map]
      have hj : j < p.ctors.length := by simpa using h2
      obtain ⟨-, _, -, hrun⟩ := hall j p.ctors[j] ctorsA[j]
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (by omega))
      exact hrun.names.1
  have hX₂ := EnvExt.consSumCtors_over (nP := p.nP) hX₁ (fun c hc => (hrunOf c hc).1)
    (by rw [hnames, hpC]; exact hnd) (fun c hc => (hrunOf c hc).2)
  exact checkNativeTable_envExt_over hX₂ (by rw [hpT]; exact hfT) hTbl

/-- **`EtaFamiliesClosed` preservation** for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecRunJ_etaClosed {J : Judgements md} {env env₂ : Env md}
    {p₀ : NativeParts md} (hE : EtaFamiliesClosed env)
    (h : DeclNativeBlockNoRecRunJ J env p₀ env₂) : EtaFamiliesClosed env₂ := by
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp,
    hCtors, -, hcaps, -, -, -, hTbl⟩ := h
  obtain ⟨hTn, -, hfT, -⟩ := hInd.former
  obtain ⟨cvTa₀, s, bs, cvS, hc₀, -, -, hSt, rfl, henv₁S⟩ := hInd
  have hcvEq : cvTa = cvS :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁.symm.trans henv₁S))).1).1
  cases hcvEq; subst hp; subst henv₁
  try dsimp only at hCtors hTbl hcaps
  rw [← hcaps] at hCtors hTbl
  have hpT : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).cvT = p₀.cvT := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpC : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).ctors = p₀.ctors := by
    simp [Ix.Kernel.NativeParts.withKinds]
  generalize hp : (p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds = p at hCtors hTbl hpT hpC
  have hn : cvTa.name = p.cvT.name := by rw [hpT]; exact hTn
  replace hnd : (p.ctors.map (·.1.name)).Nodup := by rw [hpC]; exact hnd
  have hfreshT : env.find? cvTa.name = none := by rw [hTn]; exact hfT
  have hE₁ : Ix.Kernel.EtaFamiliesClosedExcept
      ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ p.cvT.name :=
    (hE.except p.cvT.name).cons hfreshT (fun cv caps heq _ => Or.inr (by
      obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj heq
      exact hn))
  obtain ⟨hlen, -, hall⟩ := hCtors
  have hnames : ctorsA.map (·.1.name) = p.ctors.map (·.1.name) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map]
      have hj : j < p.ctors.length := by simpa using h2
      obtain ⟨-, _, -, hrun⟩ := hall j p.ctors[j] ctorsA[j]
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (by omega))
      exact hrun.names.1
  have hfreshC : ∀ c ∈ ctorsA,
      (⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩ : Env md).find? c.1.name = none := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hj' : j < p.ctors.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨-, _, -, hrun⟩ := hall j p.ctors[j] c (List.getElem?_eq_getElem hj') hj
    obtain ⟨hCn, -, hfC, -⟩ := hrun.names
    rw [hCn]; exact hfC
  have hE₂ : Ix.Kernel.EtaFamiliesClosedExcept
      (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩)
      p.cvT.name :=
    consSumCtors_etaClosedExcept hE₁ hfreshC (by rw [hnames]; exact hnd)
  have hTnot : p.cvT.name ∉ ctorsA.map (·.1.name) := by
    intro hmem
    obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hmem
    have := hfreshC c hc
    rw [hcn, ← hn] at this
    exact nomatch this.symm.trans (Ix.Kernel.Env.find?_cons_self
      (ConstantInfo.indInfo cvTa (nativeBlockCaps p)) env)
  have hE₂' : EtaFamiliesClosed
      (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvTa (nativeBlockCaps p) :: env.consts⟩) := by
    refine hE₂.closed ?_
    intro cvT' caps hf he _
    rw [consSumCtors_find?_of_not_mem hTnot, ← hn] at hf
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj
      ((Ix.Kernel.Env.find?_cons_self
        (ConstantInfo.indInfo cvTa (nativeBlockCaps p)) env).symm.trans hf))
    simp only [nativeBlockCaps, nativeBlockCapsAt, Ix.Kernel.nativeCapsAt] at he ⊢
    revert he hlen hnames hall
    cases hcs : p.ctors with
    | nil => intro _ _ _ he; exact nomatch he
    | cons c cs =>
      cases cs with
      | cons _ _ => intro _ _ _ he; exact nomatch he
      | nil =>
        intro hlen hall hnames _
        match ctorsA, hlen, hnames, hall with
        | [cA], _, hnames, hall =>
          have hn' : cA.1.name = c.1.name := by simpa using hnames
          simp only [Ix.Kernel.consSumCtors]
          refine ⟨c.1.name, cA.1, rfl, ?_⟩
          show Env.find? ⟨.ctorInfo cA.1 p.nP cA.2 :: _⟩ c.1.name
            = some (.ctorInfo cA.1 p.nP c.2)
          have hnF : cA.2 = c.2 := (hall 0 c cA rfl rfl).1
          rw [← hn', ← hnF]
          exact Ix.Kernel.Env.find?_cons_self _ _
  exact checkNativeTable_etaClosed hTbl hE₂'

/-- **1-member telescope-former native inductive with populated block metadata preserves coverage,
theorem values, family data, and η-closure**, exposing `NativeFamOk mp₂ ⟨p, cvTa, cvTa, ctorsA⟩`
at an arbitrary exemption list `ex` (with `p₀.cvT.name ∉ ex`). -/
theorem declNativeBlockNoRecJ_cover_reg {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md} {ex : List (Key md)}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp ex)
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    {isRec : Bool} {env₁ : Env md} {cvTa : ConstantVal md} {p₁ : InductiveShape md}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr md)} {trest : Expr md} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ rulesJ env p₀.toInductiveShape (fun p₁ => nativeBlockCapsAt p₁ isRec)
      env₁ cvTa p₁)
    (henv₁ : env₁ = ⟨.indInfo cvTa (nativeBlockCapsAt p₁ isRec) :: env.consts⟩)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort
      p.isProp p.large cvTa p.ctors ctorsA sortss)
    (hK : Ix.Kernel.classifyFixKinds (m := Ix.Kernel.CheckM md) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : nativeBlockCaps p = nativeBlockCapsAt p₁ isRec)
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ env₁ true false p.resSort p.nP (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA
      p.kinds = true)
    (hTbl : Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
      (Ix.Kernel.consSumCtors p.nP ctorsA env₁) = .ok env₂)
    (hnotmem : p₀.cvT.name ∉ ex) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧ LfpCover mp₂ ex ∧ ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      NativeFamOk mp₂ ⟨p, cvTa, cvTa, ctorsA⟩ ∧
      EtaFamiliesClosed env₂ := by
  obtain ⟨_, hdp'⟩ := nativePartsAt?_parts hdp
  obtain ⟨mp₂, hT₂, hcov₂, hext, hfamKeep, hfamNew⟩ :=
    declNativeBlockNoRecJ_core_cover judgeFrames_rulesJ (fun m => judgeSound_rulesJ_of m)
      judgeInv_rulesJ (fun m φ => sortClaim_rulesJ_of m φ) mp hT hcov hE hdp'
      hnd₀ hInd henv₁ hp hCtors hK hcaps hopT2 hsorts hFOk hTbl
  have hpName : p.cvT.name = p₀.cvT.name := by
    rw [hp]; obtain ⟨_, s, -, -, -, rfl, -, -, -⟩ := hInd.shape
    simp [Ix.Kernel.NativeParts.withKinds]
  have hfilt : ex.filter (· ≠ p.cvT.name) = ex := by
    rw [hpName]
    exact List.filter_eq_self.mpr fun a ha => by
      simp only [decide_eq_true_eq]
      intro heq; exact hnotmem (heq ▸ ha)
  rw [hfilt] at hcov₂
  exact ⟨mp₂, hT₂, hcov₂, hext, hfamKeep, hfamNew,
    declNativeBlockNoRecRunJ_etaClosed hE
      ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
        hInd, henv₁, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl⟩⟩

/-- Specialization of `declNativeBlockNoRecJ_cover_reg` at `ex = []`, preserving `LfpCover mp₂ []`
and exposing `NativeFamOk mp₂ ⟨p, cvTa, cvTa, ctorsA⟩`. -/
theorem declNativeBlockNoRecJ_cover_empty_reg {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp [])
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    {isRec : Bool} {env₁ : Env md} {cvTa : ConstantVal md} {p₁ : InductiveShape md}
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)} {kinds : List (List RecFieldKind)}
    {tfvs : List (Expr md)} {trest : Expr md} {isorts : List Level}
    (hnd₀ : (p₀.ctors.map (·.1.name)).Nodup)
    (hInd : SumIndRunJ rulesJ env p₀.toInductiveShape (fun p₁ => nativeBlockCapsAt p₁ isRec)
      env₁ cvTa p₁)
    (henv₁ : env₁ = ⟨.indInfo cvTa (nativeBlockCapsAt p₁ isRec) :: env.consts⟩)
    (hp : p = (p₀.complete p₁).withKinds kinds)
    (hCtors : SumCtorsRunJ rulesJ env₁ env₁ p.cvT.name p.cvT.levelParams p.nP p.nIdx p.resSort
      p.isProp p.large cvTa p.ctors ctorsA sortss)
    (hK : Ix.Kernel.classifyFixKinds (m := Ix.Kernel.CheckM md) p.cvT.name p.cvT.levelParams
      p.nP p.nIdx ctorsA = .ok kinds)
    (hcaps : nativeBlockCaps p = nativeBlockCapsAt p₁ isRec)
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ env₁ true false p.resSort p.nP (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA
      p.kinds = true)
    (hTbl : Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
      (Ix.Kernel.consSumCtors p.nP ctorsA env₁) = .ok env₂) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧ LfpCover mp₂ [] ∧ ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      NativeFamOk mp₂ ⟨p, cvTa, cvTa, ctorsA⟩ ∧
      EtaFamiliesClosed env₂ :=
  declNativeBlockNoRecJ_cover_reg mp hT hcov hE hdp hnd₀ hInd henv₁ hp hCtors hK hcaps hopT2
    hsorts hFOk hTbl List.not_mem_nil

/-- **1-member telescope-former native inductive with populated block metadata preserves coverage,
theorem values, family data, and η-closure**, at an arbitrary exemption list `ex` (with
`p₀.cvT.name ∉ ex` so the exemption list is preserved identically). -/
theorem declNativeBlockNoRecJ_cover {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md} {ex : List (Key md)}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp ex)
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (h : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂)
    (hnotmem : p₀.cvT.name ∉ ex) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧ LfpCover mp₂ ex ∧ ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      EtaFamiliesClosed env₂ := by
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, henv₁, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl⟩ := h
  obtain ⟨mp₂, hT₂, hcov₂, hext, hfamKeep, -, hE₂⟩ :=
    declNativeBlockNoRecJ_cover_reg mp hT hcov hE hdp hnd₀ hInd henv₁ hp hCtors hK hcaps hopT2
      hsorts hFOk hTbl hnotmem
  exact ⟨mp₂, hT₂, hcov₂, hext, hfamKeep, hE₂⟩

/-- Specialization of `declNativeBlockNoRecJ_cover` at `ex = []`, preserving `EnvModelUT`. -/
theorem declNativeBlockNoRecJ_cover_empty {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp [])
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (h : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) :
    EnvModelUT V μ env₂ := by
  obtain ⟨mp₂, hT₂, hcov₂, -, -, hE₂⟩ :=
    declNativeBlockNoRecJ_cover mp hT hcov hE hdp h List.not_mem_nil
  exact ⟨⟨mp₂, hT₂, hcov₂⟩, hE₂⟩

/-- `NewSat` characterization for `DeclNativeBlockNoRecRunJ`. -/
theorem nativeBlockNoRec_newSat {J : Judgements md} {env env₂ : Env md} {p₀ : NativeParts md}
    {Q : ConstantInfo md → Prop}
    (hQi : ∀ cv caps, Q (.indInfo cv caps)) (hQc : ∀ cv a b, Q (.ctorInfo cv a b))
    (hQp : ∀ t, Q (.projInfo t))
    (hrun : DeclNativeBlockNoRecRunJ J env p₀ env₂) : NewSat env env₂ Q := by
  obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, -, -, -, -, -,
    -, -, hTbl⟩ := hrun
  subst henv₁
  exact (NewSat.cons (hQi _ _)).trans ((consSumCtors_newSat hQc).trans (nativeTable_newSat hQp hTbl))

/-- **`StoreInv` preservation** for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecJ_storeInv {J : Judgements md} (hfr : ∀ e : Env md, JudgeFrames J e)
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP nIdx : Nat} {p₀ : NativeParts md}
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (h : StoreInv env) (hrun : DeclNativeBlockNoRecRunJ J env p₀ env₂) : StoreInv env₂ := by
  obtain ⟨hClps₀, hresT₀⟩ := nativeRecog_at hdp
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp, hCtors,
    -, -, -, -, -, hTbl⟩ := hrun
  obtain ⟨cvT, s, hTname₀, hTlps₀, hccvT, rfl, ⟨cvS, henv₁S, -⟩, bsT, hstripT₀⟩ := hInd.shape
  have hcvSTa : cvS = cvTa :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁S.symm.trans henv₁))).1).1
  cases hcvSTa; subst hp
  have hpT : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).cvT = p₀.cvT := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpC : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).ctors = p₀.ctors := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpP : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nP = p₀.nP := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpI : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).nIdx = p₀.nIdx := by
    simp [Ix.Kernel.NativeParts.withKinds]
  have hpS : ((p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds).resSort = s := by
    simp [Ix.Kernel.NativeParts.withKinds]
  generalize hp' : (p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds = p at hCtors hTbl hpT hpC hpP hpI hpS
  have hstripT : cvTa.type.stripPis (p.nP + p.nIdx) = some (bsT, .sort p.resSort) := by
    rw [hpP, hpI, hpS]; exact hstripT₀
  have hTname : cvTa.name = p.cvT.name := by rw [hccvT.name_eq, hTname₀, ← hpT]
  have hlpsT : cvTa.levelParams = p.cvT.levelParams := by rw [hccvT.levelParams_eq, hTlps₀, ← hpT]
  have hTfresh : env.find? cvTa.name = none := by
    obtain ⟨hfindT, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hccvT.inv
    rw [hccvT.name_eq]; exact hfindT
  have hsome : (cvTa.type.stripPis (p₀.nP + p₀.nIdx)).isSome = true := by rw [hstripT₀]; rfl
  have hS₁ : StoreInv env₁ := by
    rw [henv₁]
    refine storeInv_consTyped h hTfresh (ConstantValCheckJ.typeWF (hfr env) hccvT)
      (fun _ _ _ heq => nomatch heq) (fun _ _ _ _ heq => nomatch heq)
      (fun _ heq => nomatch heq) (Ix.Kernel.IndCapsWF.of_caps ?_ ?_)
    · intro hu
      rw [nativeBlockCapsAt_unitParams, (nativeCapsAt_params _ isRec).1 hu, InductiveShape.withSort_nP]
      exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right _ _) hsome
    · intro he
      rw [nativeBlockCapsAt_etaParams, (nativeCapsAt_params _ isRec).2 he, InductiveShape.withSort_nP]
      exact Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right _ _) hsome
  have hfT₁ : env₁.find? p.cvT.name
      = some (.indInfo cvTa (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec)) := by
    rw [henv₁, ← hTname]; exact Ix.Kernel.Env.find?_cons_self _ _
  obtain ⟨hlen, -, hall⟩ := hCtors
  have hcf : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      env₁.find? cA.1.name = none ∧
      (cA.1.type.hasFvar = false ∧ cA.1.type.allLevelParamsDefined cA.1.levelParams = true ∧
        cA.1.type.constsResolve env₁ = true ∧ cA.1.type.looseBVarsBounded 0 = true) ∧
      cA.1.levelParams = p.cvT.levelParams ∧
      Ix.Kernel.reservedBasisNames.contains cA.1.name = false ∧
      ∃ cbs es, cA.1.type.stripPis (p.nP + cA.2) = some (cbs,
        Expr.mkAppN (.const p.cvT.name (p.cvT.levelParams.map .param))
          (Ix.Kernel.structPsAt cA.2 p.nP ++ es)) ∧
        es.length = p.nIdx := by
    intro j cA hj
    have hj' : j < p.ctors.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨hnF, sorts, -, hrunC⟩ := hall j p.ctors[j] cA (List.getElem?_eq_getElem hj') hj
    obtain ⟨hCn, hClp, hfC, -⟩ := hrunC.names
    obtain ⟨ty', hcc⟩ := hrunC.check
    obtain ⟨-, ⟨cbs, es, hstrip, hes⟩, -⟩ := hrunC
    have hmemC : p.ctors[j] ∈ p₀.ctors := by rw [← hpC]; exact List.getElem_mem hj'
    obtain ⟨hlp₀, hres₀⟩ := hClps₀ _ hmemC
    refine ⟨by rw [hCn]; exact hfC, ConstantValCheckJ.typeWF (hfr env₁) hcc, ?_,
      by rw [hCn]; exact hres₀, cbs, es, by rw [hnF]; exact hstrip, hes⟩
    rw [hClp, hlp₀, hpT]
  have hnames : ctorsA.map (·.1.name) = p.ctors.map (·.1.name) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map]
      have hj : j < p.ctors.length := by simpa using h2
      obtain ⟨-, _, -, hrunC⟩ := hall j p.ctors[j] ctorsA[j]
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (by omega))
      exact hrunC.names.1
  have hndA : (ctorsA.map (·.1.name)).Nodup := by rw [hnames, hpC]; exact hnd
  have hcfm : ∀ c ∈ ctorsA, env₁.find? c.1.name = none ∧
      (c.1.type.hasFvar = false ∧ c.1.type.allLevelParamsDefined c.1.levelParams = true ∧
        c.1.type.constsResolve env₁ = true ∧ c.1.type.looseBVarsBounded 0 = true) := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    obtain ⟨h1, h2, -⟩ := hcf j c hj
    exact ⟨h1, h2⟩
  have hTnot : p.cvT.name ∉ ctorsA.map (·.1.name) := by
    intro hm
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    have h1 := (hcfm c hc).1
    rw [he, hfT₁] at h1
    exact nomatch h1
  have hSC := storeInv_consSumCtors (nP := p.nP) hS₁ hndA (fun c hc => (hcfm c hc).1) (fun c hc => (hcfm c hc).2)
  refine storeInv_nativeTable hSC hTbl ?_
  intro cA hA hI
  obtain ⟨-, -, hlpC, hresC, cbs, es, hres, hes⟩ := hcf 0 cA (by simp [hA])
  have hfTC : (Ix.Kernel.consSumCtors p.nP ctorsA env₁).find? p.cvT.name
      = some (.indInfo cvTa (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec)) := by
    rw [consSumCtors_find?_of_not_mem hTnot]; exact hfT₁
  have hes0 : es = [] := List.eq_nil_of_length_eq_zero (by rw [hes, hI])
  rw [hI, Nat.add_zero] at hstripT
  refine ⟨by rw [hpT]; exact hresT₀, hresC, ⟨cvTa, _, hfTC, hlpsT, bsT, hstripT⟩,
    consSumCtors_find?_ctor hndA cA (by rw [hA]; exact List.mem_cons_self), hlpC, cbs, ?_⟩
  rw [hres, hes0, List.append_nil]; rfl

/-- **`ThmTyped` preservation** for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecJ_thmTyped {env env₂ : Env md} {p₀ : NativeParts md}
    (h : ThmTyped env) (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : ThmTyped env₂ :=
  thmTyped_step_noThm (declNativeBlockNoRecRunJ_envExt hrun) h
    (nativeBlockNoRec_newSat (fun _ _ _ _ heq => nomatch heq)
      (fun _ _ _ _ _ heq => nomatch heq) (fun _ _ _ heq => nomatch heq) hrun)

/-- **`RecKU` and `KCapCtors` preservation** for `DeclNativeBlockNoRecRunJ` (note `KCapCtors`
holds because `nativeBlockCapsAt` sets `ctors := p.ctors.map (·.1.name)` and `ruleK = true`
forces `p.ctors` to be a singleton). -/
theorem declNativeBlockNoRecJ_recKU_kCap {J : Judgements md} {env env₂ : Env md}
    {p₀ : NativeParts md}
    (hrun : DeclNativeBlockNoRecRunJ J env p₀ env₂)
    (hKU : RecKU env) (hKCap : KCapCtors env) :
    RecKU env₂ ∧ KCapCtors env₂ := by
  have hext := declNativeBlockNoRecRunJ_envExt hrun
  refine ⟨recKU_step_noRec hKU hext.find
      (nativeBlockNoRec_newSat (fun _ _ _ _ _ _ heq => nomatch heq)
        (fun _ _ _ _ _ _ _ heq => nomatch heq) (fun _ _ _ _ _ heq => nomatch heq) hrun),
    kCapCtors_step hKCap ?_⟩
  obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, -, -, -, -, -,
    -, -, hTbl⟩ := hrun
  subst henv₁
  refine (NewSat.cons ?_).trans ((consSumCtors_newSat (fun _ _ _ _ _ heq => nomatch heq)).trans
    (nativeTable_newSat (fun _ _ _ heq => nomatch heq) hTbl))
  intro cv caps heq hK
  obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj heq
  obtain ⟨c, hc⟩ := nativeCapsAt_ruleK hK
  show (p₁.ctors.map (·.1.name)).length ≤ 1
  simp [hc]

/-- **`EtaTowers` preservation** for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecJ_etaTowers {env env₂ : Env md} {p₀ : NativeParts md}
    (h : EtaTowers env) (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : EtaTowers env₂ := by
  refine etaTowers_step (declNativeBlockNoRecRunJ_envExt hrun) h ?_
  obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp, hCtors,
    -, -, -, -, -, hTbl⟩ := hrun
  obtain ⟨_, s, hTname₀, -, hccvT, rfl, ⟨cvS, henv₁S, -⟩, -, -⟩ := hInd.shape
  have hcvSTa : cvS = cvTa :=
    (ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts (henv₁S.symm.trans henv₁))).1).1
  cases hcvSTa
  intro T cvT caps hf hn he
  have hXno : NewSat env₁ (Ix.Kernel.consSumCtors p.nP ctorsA env₁) (fun x => ∀ cv caps, x ≠ .indInfo cv caps) :=
    consSumCtors_newSat (fun _ _ _ _ _ heq => nomatch heq)
  have hT₁ : env₁.find? T = some (.indInfo cvT caps) := by
    rcases (hXno.trans (nativeTable_newSat (Q := fun x => ∀ cv caps, x ≠ .indInfo cv caps)
        (fun _ _ _ heq => nomatch heq) hTbl)) _ _ hf with h1 | h1
    · exact h1
    · exact absurd rfl (h1 cvT caps)
  rw [henv₁, Ix.Kernel.Env.find?_cons] at hT₁
  split at hT₁
  · next hname =>
    obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hT₁)
    obtain ⟨c, hc, hI, hF⟩ := nativeCapsAt_eta he
    have hTname : cvTa.name = p.cvT.name := by
      rw [hccvT.name_eq, hTname₀, hp]; simp [Ix.Kernel.NativeParts.withKinds]
    have hTp : T = p.cvT.name := hname.symm.trans hTname
    have hc₀ : p₀.ctors = [c] := hc
    have hlen1 : ctorsA.length = 1 := by
      rw [hCtors.1, hp]; simp [Ix.Kernel.NativeParts.withKinds, hc₀]
    have hlenS1 : sortss.length = 1 := by rw [hCtors.2.1, ← hCtors.1, hlen1]
    obtain ⟨cA, hA⟩ := List.length_eq_one_iff.mp hlen1
    obtain ⟨sorts, hS'⟩ := List.length_eq_one_iff.mp hlenS1
    have hpI0 : p.nIdx = 0 := by rw [hp]; simpa [Ix.Kernel.NativeParts.withKinds] using hI
    have hcA2 : cA.2 = c.2 := by
      have hpc : p.ctors = [c] := by rw [hp]; simpa [Ix.Kernel.NativeParts.withKinds] using hc
      exact (hCtors.2.2 0 c cA (by rw [hpc]; rfl) (by rw [hA]; rfl)).1
    unfold Ix.Kernel.checkNativeTable at hTbl
    rw [hA, hS'] at hTbl
    simp only [hpI0, beq_self_eq_true, ↓reduceIte] at hTbl
    obtain ⟨bodies, -, hblen, -, -, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
    have hslots : (nativeBlockCapsAt (p₀.toInductiveShape.withSort s) isRec).etaFields = cA.2 := by
      show (Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec).etaFields = cA.2
      rw [hF, hcA2]
    rw [hTp, hslots]
    exact towerSlotsAll_table
  · rw [hn] at hT₁; exact nomatch hT₁

/-- **`TableBodies` preservation** for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecJ_tableBodies {env env₂ : Env md} {p₀ : NativeParts md}
    (h : TableBodies env)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : TableBodies env₂ := by
  refine tableBodies_step (declNativeBlockNoRecRunJ_envExt hrun).find h ?_
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, henv₁, hp, hCtors,
    -, -, -, -, -, hTbl⟩ := hrun
  have hXno : NewSat env (Ix.Kernel.consSumCtors p.nP ctorsA env₁) NotProj := by
    rw [henv₁]
    exact (NewSat.cons (fun _ heq => nomatch heq)).trans
      (consSumCtors_newSat (fun _ _ _ _ heq => nomatch heq))
  have hctorFind : ∀ (j : Nat) (cA : ConstantVal md × Nat), ctorsA[j]? = some cA →
      (Ix.Kernel.consSumCtors p.nP ctorsA env₁).find? cA.1.name = some (.ctorInfo cA.1 p.nP cA.2) := by
    obtain ⟨hlenA, -, hall⟩ := id hCtors
    have hndA : (ctorsA.map (·.1.name)).Nodup := by
      have hpC : p.ctors = p₀.ctors := by
        rw [hp]; obtain ⟨_, s, -, -, -, rfl, -, -, -⟩ := hInd.shape
        simp [Ix.Kernel.NativeParts.withKinds]
      have heq : ctorsA.map (·.1.name) = p.ctors.map (·.1.name) := by
        apply List.ext_getElem
        · simp [hlenA]
        · intro i h1 h2
          simp only [List.getElem_map]
          have hil : i < p.ctors.length := by simpa using h2
          obtain ⟨-, _, -, hrunC⟩ := hall i p.ctors[i] ctorsA[i]
            (List.getElem?_eq_getElem hil) (List.getElem?_eq_getElem (by omega))
          exact hrunC.names.1
      rw [heq, hpC]; exact hnd
    intro j cA hj
    exact consSumCtors_find?_ctor hndA cA (List.mem_of_getElem? hj)
  exact nativeTable_bodies hCtors hctorFind hXno hTbl

/-- **`RecShape` preservation** for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecJ_recShape {env env₂ : Env md} {p₀ : NativeParts md}
    (hS : StoreInv env) (hR : RecShape env)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂) : RecShape env₂ :=
  recShape_step_noRec hS hR (declNativeBlockNoRecRunJ_envExt hrun).find
    (nativeBlockNoRec_newSat (fun _ _ _ _ _ _ heq => nomatch heq)
      (fun _ _ _ _ _ _ _ heq => nomatch heq) (fun _ _ _ _ _ heq => nomatch heq) hrun)

/-- Bundled store-fact preservation for `DeclNativeBlockNoRecRunJ`. -/
theorem declNativeBlockNoRecJ_storeFacts {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md}
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (hrun : DeclNativeBlockNoRecRunJ rulesJ env p₀ env₂)
    (hS : StoreInv env) (hT : ThmTyped env) (hKU : RecKU env) (hKCap : KCapCtors env)
    (hE : EtaTowers env) (hB : TableBodies env) (hR : RecShape env) :
    StoreInv env₂ ∧ ThmTyped env₂ ∧ RecKU env₂ ∧ KCapCtors env₂ ∧
      EtaTowers env₂ ∧ TableBodies env₂ ∧ RecShape env₂ :=
  let ⟨hKU₂, hKCap₂⟩ := declNativeBlockNoRecJ_recKU_kCap hrun hKU hKCap
  ⟨declNativeBlockNoRecJ_storeInv judgeFrames_rulesJ hdp hS hrun,
    declNativeBlockNoRecJ_thmTyped hT hrun,
    hKU₂, hKCap₂,
    declNativeBlockNoRecJ_etaTowers hE hrun,
    declNativeBlockNoRecJ_tableBodies hB hrun,
    declNativeBlockNoRecJ_recShape hS hR hrun⟩

end NativeBlock

/-! ## Section 3: Alias-former / general `DeclNativeNoRecRunJ` (`nativeCapsAt`) -/

section NativeAlias

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-- **Alias-former / general `DeclNativeNoRecRunJ` preserves coverage without exempting
`p₀.cvT.name`** whenever `¬ cvS.HasInstSort`, exposing `NativeFamOk mp₂ ⟨p, cvS, cvTa, ctorsA⟩`
together with `ThmValOk`, `ModelExt`, and `EtaFamiliesClosed`. -/
theorem declNativeNoRecJ_alias_cover_reg {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md} {ex : List (Key md)}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp ex)
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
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
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩ true false p.resSort p.nP
      (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA
      p.kinds = true)
    (hTbl : Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
      (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) = .ok env₂)
    (hFR : FormerReadJ ⟨.indInfo cvS caps :: env.consts⟩ p cvTa ctorsA)
    (hns : ¬ cvS.HasInstSort) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧ LfpCover mp₂ ex ∧ ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      NativeFamOk mp₂ ⟨p, cvS, cvTa, ctorsA⟩ ∧
      EtaFamiliesClosed env₂ := by
  obtain ⟨_, hdp'⟩ := nativePartsAt?_parts hdp
  obtain ⟨mp₃, hcore⟩ := declNativeCoreJ judgeFrames_rulesJ (fun m => judgeSound_rulesJ_of m)
    judgeInv_rulesJ (fun m φ => sortClaim_rulesJ_of m φ) mp hE hdp' hnd₀ hInd hp hCtors hK hcaps
    hopT2 hsorts hFOk hFR (Or.inr hTbl)
  have hext₃ : ModelExt mp mp₃ := (hcore hT).1
  have hfam₃ : NativeFamOk mp₃ ⟨p, cvS, cvTa, ctorsA⟩ := (hcore hT).2 cvS caps rfl
  have hRun : DeclNativeNoRecRunJ rulesJ env p₀ env₂ :=
    ⟨hnd₀, isRec, ⟨.indInfo cvS caps :: env.consts⟩, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs,
      trest, isorts, hInd, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl, hFR⟩
  have hExtEnv := declNativeNoRecRunJ_envExt hRun
  obtain ⟨cvT, s, hTname₀, hTlps₀, hccvT, rfl, ⟨cvS', henv₁, hSt⟩, -, -⟩ := hInd.shape
  have hcvSS : cvS = cvS' ∧ caps = Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec :=
    ConstantInfo.indInfo.inj (List.cons.inj (congrArg Env.consts henv₁)).1
  obtain ⟨rfl, rfl⟩ := hcvSS
  have hTfresh : env.find? p₀.cvT.name = none := by
    obtain ⟨hfindT, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hccvT.inv
    rw [← hTname₀]; exact hfindT
  have hpName : p.cvT.name = p₀.cvT.name := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  -- Extract the exact list `new` of added constants (`env₂.consts = new ++ env.consts`)
  have hnew : ∃ new : List (ConstantInfo md),
      env₂.consts = new ++ env.consts ∧
      (∀ c ∈ new, ∀ tbl, c = .projInfo tbl → tbl.structName = p₀.cvT.name) ∧
      (∀ c ∈ new, ∀ cv caps', c = .indInfo cv caps' → cv = cvS) ∧
      (∀ c ∈ new, ∀ C, (ctorEntry C c).isSome = true → C = p₀.cvT.name) := by
    have hctorsHead : ∀ cA ∈ ctorsA, ∀ C, (ctorEntry C (.ctorInfo cA.1 p.nP cA.2)).isSome = true →
        C = p₀.cvT.name := by
      intro cA hcA C hce
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
      obtain ⟨hlenA, -, hall⟩ := hCtors
      have hjl : j < p.ctors.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
      obtain ⟨hnF, _, -, hCtor⟩ := hall j p.ctors[j] cA (List.getElem?_eq_getElem hjl) hj
      rw [← hnF] at hCtor
      obtain ⟨-, ⟨cbs, es, hstrip, -⟩, -⟩ := id hCtor
      have hC := ctorEntry_head rfl hstrip (by rw [Expr.getAppFn_mkAppN]; rfl) hce
      rw [hC, hpName]
    let baseNew : List (ConstantInfo md) :=
      (ctorsA.map fun c => ConstantInfo.ctorInfo c.1 p.nP c.2).reverse ++
        [.indInfo cvS (Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec)]
    have hbaseConsts : (Ix.Kernel.consSumCtors p.nP ctorsA
        ⟨.indInfo cvS (Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec) :: env.consts⟩).consts
        = baseNew ++ env.consts := by
      rw [consSumCtors_consts]
      simp [baseNew, List.append_assoc]
    unfold Ix.Kernel.checkNativeTable at hTbl
    split at hTbl
    · next cA sorts =>
      split at hTbl
      · next hnIdx =>
        obtain ⟨bodies, -, -, -, -, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
        let tbl : ProjTable md := ⟨p.cvT.name, p.cvT.levelParams, p.nP, cA.1.name, cA.2, p.resSort,
          bodies, Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts, 1⟩
        refine ⟨.projInfo tbl :: baseNew, by simp [hbaseConsts, tbl], ?_, ?_, ?_⟩
        · intro c hc tbl' heq
          rcases List.mem_cons.mp hc with rfl | hc
          · obtain rfl := ConstantInfo.projInfo.inj heq; exact hpName
          · rcases List.mem_append.mp hc with h1 | h1
            · obtain ⟨c', -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
            · obtain rfl := List.mem_singleton.mp h1; exact nomatch heq
        · intro c hc cv caps' heq
          rcases List.mem_cons.mp hc with rfl | hc
          · exact nomatch heq
          · rcases List.mem_append.mp hc with h1 | h1
            · obtain ⟨c', -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
            · obtain rfl := List.mem_singleton.mp h1
              exact (ConstantInfo.indInfo.inj heq).1.symm
        · intro c hc C hce
          rcases List.mem_cons.mp hc with rfl | hc
          · exact nomatch hce
          · rcases List.mem_append.mp hc with h1 | h1
            · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
              exact hctorsHead c' hc' C hce
            · obtain rfl := List.mem_singleton.mp h1; exact nomatch hce
      · obtain rfl := Except.ok.inj hTbl
        refine ⟨baseNew, hbaseConsts, ?_, ?_, ?_⟩
        · intro c hc tbl' heq
          rcases List.mem_append.mp hc with h1 | h1
          · obtain ⟨c', -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
          · obtain rfl := List.mem_singleton.mp h1; exact nomatch heq
        · intro c hc cv caps' heq
          rcases List.mem_append.mp hc with h1 | h1
          · obtain ⟨c', -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
          · obtain rfl := List.mem_singleton.mp h1
            exact (ConstantInfo.indInfo.inj heq).1.symm
        · intro c hc C hce
          rcases List.mem_append.mp hc with h1 | h1
          · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
            exact hctorsHead c' hc' C hce
          · obtain rfl := List.mem_singleton.mp h1; exact nomatch hce
    · obtain rfl := Except.ok.inj hTbl
      refine ⟨baseNew, hbaseConsts, ?_, ?_, ?_⟩
      · intro c hc tbl' heq
        rcases List.mem_append.mp hc with h1 | h1
        · obtain ⟨c', -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
        · obtain rfl := List.mem_singleton.mp h1; exact nomatch heq
      · intro c hc cv caps' heq
        rcases List.mem_append.mp hc with h1 | h1
        · obtain ⟨c', -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1); exact nomatch heq
        · obtain rfl := List.mem_singleton.mp h1
          exact (ConstantInfo.indInfo.inj heq).1.symm
      · intro c hc C hce
        rcases List.mem_append.mp hc with h1 | h1
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
          exact hctorsHead c' hc' C hce
        · obtain rfl := List.mem_singleton.mp h1; exact nomatch hce
  obtain ⟨new, hconsts, hproj, hind, hhead⟩ := hnew
  obtain ⟨mp₂, hb₂, -, hcov₂⟩ := lfpCover_append_at (T := p₀.cvT.name) mp mp₃
    (ex' := ex) hconsts (fun _ _ hf => hExtEnv.find hf) hproj
    (fun j => noProjEnv_of_fresh mp.base2.wf hTfresh j)
    hext₃.acval_of_isSome
    (fun _ hx => hx)
    (fun _ hx => Or.inl hx)
    (fun c hc cv caps' heq hs => absurd (hind c hc cv caps' heq ▸ hs) hns)
    (fun c hc C hce => Or.inr (Or.inl (hhead c hc C hce ▸ hTfresh)))
  have hext : ModelExt mp mp₂ := hext₃.of_base hb₂
  have hfam₂ : NativeFamOk mp₂ ⟨p, cvS, cvTa, ctorsA⟩ :=
    hfam₃.ext (ModelExt.refl.of_base hb₂)
  exact ⟨mp₂, hT.of_ext hext, hcov₂ hcov, hext, fun _ hf => hf.ext hext, hfam₂,
    declNativeNoRecRunJ_etaClosed hE hRun⟩

/-- Specialization of `declNativeNoRecJ_alias_cover_reg` at `ex = []`, preserving `LfpCover mp₂ []`
and exposing `NativeFamOk mp₂ ⟨p, cvS, cvTa, ctorsA⟩`. -/
theorem declNativeNoRecJ_alias_cover_empty_reg {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp [])
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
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
    (hopT2 : openPisAtFvars (p.nP + p.nIdx) cvTa.type 0 = some (tfvs, trest))
    (hsorts : FieldSortsJ rulesJ ⟨.indInfo cvS caps :: env.consts⟩ true false p.resSort p.nP
      (tfvs.drop p.nP) [] p.nIdx isorts)
    (hFOk : Ix.Kernel.nativeFieldsOk env p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA
      p.kinds = true)
    (hTbl : Ix.Kernel.checkNativeTable (m := Ix.Kernel.CheckM md) p ctorsA sortss
      (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) = .ok env₂)
    (hFR : FormerReadJ ⟨.indInfo cvS caps :: env.consts⟩ p cvTa ctorsA)
    (hns : ¬ cvS.HasInstSort) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧ LfpCover mp₂ [] ∧ ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      NativeFamOk mp₂ ⟨p, cvS, cvTa, ctorsA⟩ ∧
      EtaFamiliesClosed env₂ :=
  declNativeNoRecJ_alias_cover_reg mp hT hcov hE hdp hnd₀ hInd hp hCtors hK hcaps hopT2 hsorts
    hFOk hTbl hFR hns

/-- **Alias-former / general `DeclNativeNoRecRunJ` preserves coverage without exempting
`p₀.cvT.name`** when the stored former does not instantiate to a sort, together with `ThmValOk`,
`ModelExt`, `NativeFamOk`, and `EtaFamiliesClosed`. -/
theorem declNativeNoRecJ_alias_cover {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md} {ex : List (Key md)}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp ex)
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (h : DeclNativeNoRecRunJ rulesJ env p₀ env₂)
    (hns : ∀ cv caps, env₂.find? p₀.cvT.name = some (.indInfo cv caps) → ¬ cv.HasInstSort) :
    ∃ mp₂ : EnvModelM V μ env₂,
      ThmValOk mp₂ ∧ LfpCover mp₂ ex ∧ ModelExt mp mp₂ ∧
      (∀ f, NativeFamOk mp f → NativeFamOk mp₂ f) ∧
      EtaFamiliesClosed env₂ := by
  obtain ⟨hnd₀, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, hopT2, hsorts, hFOk, hTbl, hFR⟩ := h
  obtain ⟨hTn, -, hfT, hTsh⟩ := hInd.former
  obtain ⟨cvT, s, hTname₀, hTlps₀, hccvT, rfl, ⟨cvS, rfl, hSt⟩, -, -⟩ := hInd.shape
  have hpT : p.cvT = p₀.cvT := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hpC : p.ctors = p₀.ctors := by rw [hp]; simp [Ix.Kernel.NativeParts.withKinds]
  have hcvSName : cvS.name = p₀.cvT.name := by
    rcases hSt with rfl | ⟨hcS, -⟩
    · exact hTn
    · exact hcS.name_eq
  let caps := Ix.Kernel.nativeCapsAt (p₀.toInductiveShape.withSort s) isRec
  have hf1 : (⟨.indInfo cvS caps :: env.consts⟩ : Env md).find? p₀.cvT.name
      = some (.indInfo cvS caps) := by
    rw [Ix.Kernel.Env.find?_cons]
    exact if_pos hcvSName
  have hCtors' := hCtors
  obtain ⟨hlen, -, hall⟩ := hCtors'
  have hrunOf : ∀ c ∈ ctorsA,
      (⟨.indInfo cvS caps :: env.consts⟩ : Env md).find? c.1.name = none ∧
      c.1.name.isProjFnShape = false := by
    intro c hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hj' : j < p.ctors.length := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    obtain ⟨-, _, -, hrun⟩ := hall j p.ctors[j] c (List.getElem?_eq_getElem hj') hj
    obtain ⟨hCn, -, hfC, hshC⟩ := hrun.names
    rw [hCn]; exact ⟨hfC, hshC⟩
  have hnames : ctorsA.map (·.1.name) = p.ctors.map (·.1.name) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map]
      have hj : j < p.ctors.length := by simpa using h2
      obtain ⟨-, _, -, hrun⟩ := hall j p.ctors[j] ctorsA[j]
        (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (by omega))
      exact hrun.names.1
  have hX₂ : EnvExt ⟨.indInfo cvS caps :: env.consts⟩
      (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩) :=
    EnvExt.consSumCtors_over (nP := p.nP) (EnvExt.refl _) (fun c hc => (hrunOf c hc).1)
      (by rw [hnames, hpC]; exact hnd₀) (fun c hc => (hrunOf c hc).2)
  have hf2 : (Ix.Kernel.consSumCtors p.nP ctorsA ⟨.indInfo cvS caps :: env.consts⟩).find?
      p₀.cvT.name = some (.indInfo cvS caps) := hX₂.find hf1
  have hfS : env₂.find? p₀.cvT.name = some (.indInfo cvS caps) := by
    have hTbl' := hTbl
    unfold Ix.Kernel.checkNativeTable at hTbl'
    split at hTbl'
    · split at hTbl'
      · obtain ⟨bodies, -, -, -, -, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hTbl'
        rw [Ix.Kernel.Env.find?_cons]
        have hne : projTableName p.cvT.name ≠ p₀.cvT.name :=
          (ne_projTableName_of_shape hTsh p.cvT.name).symm
        exact (if_neg hne).trans hf2
      · obtain rfl := Except.ok.inj hTbl'; exact hf2
    · obtain rfl := Except.ok.inj hTbl'; exact hf2
  obtain ⟨mp₂, hT₂, hcov₂, hext, hfamKeep, -, hE₂⟩ :=
    declNativeNoRecJ_alias_cover_reg mp hT hcov hE hdp hnd₀ hInd hp hCtors hK hcaps hopT2 hsorts
      hFOk hTbl hFR (hns cvS caps hfS)
  exact ⟨mp₂, hT₂, hcov₂, hext, hfamKeep, hE₂⟩

/-- Specialization of `declNativeNoRecJ_alias_cover` at `ex = []`, preserving `EnvModelUT`. -/
theorem declNativeNoRecJ_alias_cover_empty {env env₂ : Env md} {block : List (ConstantInfo md)}
    {nP nIdx : Nat} {p₀ : NativeParts md}
    (mp : EnvModelM V μ env) (hT : ThmValOk mp) (hcov : LfpCover mp [])
    (hE : EtaFamiliesClosed env)
    (hdp : nativePartsAt? nP nIdx block = some p₀)
    (h : DeclNativeNoRecRunJ rulesJ env p₀ env₂)
    (hns : ∀ cv caps, env₂.find? p₀.cvT.name = some (.indInfo cv caps) → ¬ cv.HasInstSort) :
    EnvModelUT V μ env₂ := by
  obtain ⟨mp₂, hT₂, hcov₂, -, -, hE₂⟩ :=
    declNativeNoRecJ_alias_cover mp hT hcov hE hdp h hns
  exact ⟨⟨mp₂, hT₂, hcov₂⟩, hE₂⟩

/-- **`RecKU` and `KCapCtors` preservation** for `DeclNativeNoRecRunJ`. -/
theorem declNativeNoRecJ_recKU_kCap {J : Judgements md} {env env₂ : Env md}
    {p₀ : NativeParts md}
    (hrun : DeclNativeNoRecRunJ J env p₀ env₂)
    (hKU : RecKU env) (hKCap : KCapCtors env) :
    RecKU env₂ ∧ KCapCtors env₂ := by
  have hext := declNativeNoRecRunJ_envExt hrun
  refine ⟨recKU_step_noRec hKU hext.find
      (nativeNoRec_newSat (fun _ _ _ _ _ _ heq => nomatch heq)
        (fun _ _ _ _ _ _ _ heq => nomatch heq) (fun _ _ _ _ _ heq => nomatch heq) hrun),
    kCapCtors_step hKCap ?_⟩
  obtain ⟨-, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, -, -, -, hInd, -, -, -, -, -, -,
    -, hTbl, -⟩ := hrun
  obtain ⟨_, _, _, _, _, _, ⟨_, henv₁, _⟩, _, _⟩ := hInd.shape
  subst henv₁
  refine (NewSat.cons ?_).trans ((consSumCtors_newSat (fun _ _ _ _ _ heq => nomatch heq)).trans
    (nativeTable_newSat (fun _ _ _ heq => nomatch heq) hTbl))
  intro cv caps heq _
  obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj heq
  simp only [Ix.Kernel.nativeCapsAt]
  split <;> simp

end NativeAlias

end Ix.Kernel.Model
