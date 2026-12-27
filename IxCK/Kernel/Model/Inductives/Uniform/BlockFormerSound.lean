module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockChecked
public import IxCK.Kernel.Model.Inductives.Uniform.DeclBlockStep
public import IxCK.Kernel.Model.Inductives.Uniform.PosContKit
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Model.Inductives.StructRows
import IxCK.Kernel.Model.Inductives.StructCtorFrames
import IxCK.Kernel.Model.Inductives.SharedParams
import IxCK.Kernel.Model.Inductives.StructBits
import IxCK.Kernel.Model.Inductives.StructIntro
import IxCK.Kernel.Model.Inductives.FixTeleBound
import IxCK.Kernel.Model.Inductives.FixRecRead
import IxCK.Kernel.Model.Inductives.NativeJudge
import IxCK.Kernel.Model.JudgeRulesCore
import IxCK.Kernel.Model.DeclWeakenRules
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Semantics.Tower.SumWire

@[expose] public section

/-!
# Soundness of Stages 1–2 (member formers & constructors) for `UniformBlockProof` (`BlockFormerSound`)

Establishes `etaFamiliesClosed_checked` and `stageUniformFormersCtors_checked`:
given an `EnvModelU V μ env`, `EtaFamiliesClosed env`, and a checked uniform block proof
`UniformBlockProof rulesJW env spec env₂ w`:

1. **`etaFamiliesClosed_checked`**: proves `EtaFamiliesClosed env₂` across the full
   block installation (`env₂ = envAfterTables spec env`).
2. **Former telescope extraction & alias inversion**: reads every member former (direct
   or alias) at `env`, closes `LfpOwn.formerSort` for both direct and alias formers,
   proves ZFC `piSet` alias inversion (`piR_eq_piSet_inv`), and parameter equivalence
   across all `k` members (`formers_agree`).
3. **Dummy Stage-1 model & positivity accessibility**: installs temporary empty-fibre
   member leaves at `envAfterFormers spec env` (`u₁Dummy`), extracts `CompIdxsOk` from
   `formers_ok`, walks `PosTeleD` via `posTeleD_redJ_full` + `TeleSmallSat` (discharging
   both arms of `ctors_ok`), and closes `FitAcc` via `ctor_fitAcc_of_posTeleD` using
   `ContCoverAt.ofEnvModelUEx u₁Dummy`.
4. **Joint monotone operator & Brouwer-tree fixed point**: builds `stepBody` using
   `depCaseAV` + `SubstAV.substAV` + `sumBodyAV` + index equations, constructs the
   block's `LfpDatum` `D` with exact tagged-tower injections
   `D.inj ψ c j fs = injW (D.w ψ) j (if D.w ψ = 0 then pt else mkTower (fs ++ [pt]))`,
   and closes the fixed point via `fitAcc_of_per_ctor` → `fitAcc_lfpTuple_fixed`.
5. **Real Stages 1 & 2 & `LfpDatum` registration**: installs `uniformFormerBodyAV`
   former leaves (`env → envAfterFormers`) and `sumMkAV` constructor leaves
   (`envAfterFormers → envAfterCtors`), discharges `CapsLawsAt`, `LfpClause`,
   `LfpStored`, `LfpReads`, `LfpCtorReads`, and `LfpOwn`, and registers `D` via
   `EnvModelUEx.addLfpEx`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  IndCaps BinderMeta EnvExt)

universe w

/-! ## Section 1: `etaFamiliesClosed_checked`, `restrictLP`, and Stage 1–2 folds -/

section Stage12Kit

variable {md : Mode}

/-- Restrict a level-parameter valuation `ψ` to `lps` (zeroing parameters outside `lps`),
ensuring leaf functions depend strictly on `ψ` restricted to `lps`. -/
private def restrictLP (lps : List LevelParam) (ψ : LevelParam → Nat) : LevelParam → Nat :=
  fun p => if p ∈ lps then ψ p else 0

private theorem restrictLP_eq {lps : List LevelParam} {ψ₁ ψ₂ : LevelParam → Nat}
    (h : ∀ p ∈ lps, ψ₁ p = ψ₂ p) : restrictLP lps ψ₁ = restrictLP lps ψ₂ := by
  funext p
  unfold restrictLP
  split
  · next hp => exact h p hp
  · rfl

private theorem restrictLP_mem {lps : List LevelParam} (ψ : LevelParam → Nat) {p : LevelParam}
    (hp : p ∈ lps) : restrictLP lps ψ p = ψ p := by
  simp [restrictLP, hp]

private theorem level_eval_restrictLP {lps : List LevelParam} (ψ : LevelParam → Nat)
    {u : Level} (hu : u.allParamsDefined lps = true) :
    Level.eval (restrictLP lps ψ) u = Level.eval ψ u :=
  Level.eval_ext hu (fun _ hp => restrictLP_mem ψ hp)

private theorem denoteMeta_restrictLP {V : Type w} [SetTheory V] {env : Env md}
    (m : EnvModel V env) {lps : List LevelParam} (ψ : LevelParam → Nat) (d : Nat)
    {e : Expr md} (he : e.allLevelParamsDefined lps = true) :
    denoteMeta m.acval env (restrictLP lps ψ) d e = denoteMeta m.acval env ψ d e :=
  denoteMeta_params_ext m (fun _ hp => restrictLP_mem ψ hp) d e he

private theorem getD_eq_of_lt {α : Type _} [Inhabited α] {l : List α} {i : Nat} (hi : i < l.length) :
    l.getD i default = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem mem_mapIdx_iff {α β : Type _} (f : Nat → α → β) {l : List α} {y : β} :
    y ∈ l.mapIdx f ↔ ∃ (i : Nat) (hi : i < l.length), f i l[i] = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < l.length := by simpa [List.length_mapIdx] using hi
    exact ⟨i, hi', by simp [List.getElem_mapIdx]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa [List.length_mapIdx] using hi, by simp [List.getElem_mapIdx]⟩

private theorem mem_flatCtors_iff {spec : UniformBlockSpec md} {m j : Nat}
    {c : UniformCtorSpec md} :
    (m, j, c) ∈ spec.flatCtors ↔
      ∃ mem, spec.members[m]? = some mem ∧ mem.ctors[j]? = some c := by
  unfold UniformBlockSpec.flatCtors
  rw [List.mem_flatten]
  constructor
  · rintro ⟨row, hrow, hmem⟩
    obtain ⟨m', hm', rfl⟩ := (mem_mapIdx_iff _).mp hrow
    obtain ⟨j', hj', heq⟩ := (mem_mapIdx_iff _).mp hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact ⟨spec.members[m'], List.getElem?_eq_getElem hm', List.getElem?_eq_getElem hj'⟩
  · rintro ⟨mem, hm, hj⟩
    obtain ⟨hmLt, hmemEq⟩ := List.getElem?_eq_some_iff.mp hm
    obtain ⟨hjLt, hcEq⟩ := List.getElem?_eq_some_iff.mp hj
    refine ⟨mem.ctors.mapIdx fun j' c' => (m, j', c'), ?_, ?_⟩
    · exact (mem_mapIdx_iff _).mpr ⟨m, hmLt, by simp [hmemEq]⟩
    · exact (mem_mapIdx_iff _).mpr ⟨j, hjLt, by simp [hcEq]⟩

private theorem memberInfo_mem_blockInfos {spec : UniformBlockSpec md} {mem : UniformMemberSpec md}
    (hmem : mem ∈ spec.members) :
    UniformBlockSpec.memberInfo mem ∈ blockInfos spec :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem hmem)))

private theorem ctorInfo_mem_blockInfos {spec : UniformBlockSpec md}
    {e : Nat × Nat × UniformCtorSpec md} (he : e ∈ spec.flatCtors) :
    UniformBlockSpec.ctorInfo spec.nP e.2.2 ∈ blockInfos spec :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem he)))

private theorem flatCtors_names_nodup {spec : UniformBlockSpec md}
    (hnd : ((blockInfos spec).map ConstantInfo.name).Nodup) :
    (spec.flatCtors.map fun e => e.2.2.cv.name).Nodup := by
  unfold blockInfos at hnd
  simp only [List.map_append, List.nodup_append] at hnd
  simpa [List.map_map, Function.comp_def, UniformBlockSpec.ctorInfo,
    ConstantInfo.name, ConstantInfo.toConstantVal] using hnd.1.1.2.1

private theorem members_names_nodup {spec : UniformBlockSpec md}
    (hnd : ((blockInfos spec).map ConstantInfo.name).Nodup) :
    spec.memberNames.Nodup := by
  unfold blockInfos at hnd
  simp only [List.map_append, List.nodup_append] at hnd
  simpa [UniformBlockSpec.memberNames, List.map_map, Function.comp_def,
    UniformBlockSpec.memberInfo, ConstantInfo.name, ConstantInfo.toConstantVal] using hnd.1.1.1

private theorem formers_ctors_disjoint {spec : UniformBlockSpec md}
    (hnd : ((blockInfos spec).map ConstantInfo.name).Nodup)
    {mem : UniformMemberSpec md} (hmem : mem ∈ spec.members)
    {e : Nat × Nat × UniformCtorSpec md} (he : e ∈ spec.flatCtors) :
    mem.cv.name ≠ e.2.2.cv.name := by
  unfold blockInfos at hnd
  simp only [List.map_append, List.nodup_append] at hnd
  have h1 : mem.cv.name ∈ (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name := by
    rw [List.mem_map]
    exact ⟨UniformBlockSpec.memberInfo mem, List.mem_map_of_mem hmem, rfl⟩
  have h2 : e.2.2.cv.name ∈
      (spec.flatCtors.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2).map ConstantInfo.name := by
    rw [List.mem_map]
    exact ⟨UniformBlockSpec.ctorInfo spec.nP e.2.2, List.mem_map_of_mem he, rfl⟩
  exact hnd.1.1.2.2 mem.cv.name h1 e.2.2.cv.name h2

/-- **Exported Theorem 2**: every `UniformBlockProof rulesJW` preserves `EtaFamiliesClosed`. -/
theorem etaFamiliesClosed_checked
    {md : Mode} {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (hE : Ix.Kernel.EtaFamiliesClosed env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w) :
    Ix.Kernel.EtaFamiliesClosed env₂ := by
  have hExt : EnvExt env env₂ := UniformBlockChecked.envExt ⟨w, h⟩
  intro T cvT caps hf heta hres
  by_cases hmem : ∃ c ∈ blockInfos spec, c.name = T
  · obtain ⟨c, hc, hname⟩ := hmem
    have hfc : env₂.find? c.name = some c := by
      rw [h.env_eq, envAfterTables_eq_consInfos]
      exact consInfos_find?_mem env (blockInfos spec) h.names_nodup c hc
    rw [← hname, hfc] at hf
    obtain rfl : c = .indInfo cvT caps := Option.some.inj hf
    have hmemM : ∃ mem ∈ spec.members, UniformBlockSpec.memberInfo mem = .indInfo cvT caps := by
      unfold blockInfos at hc
      rcases List.mem_append.mp hc with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨mem, hmem', heq⟩ := List.mem_map.mp h1
            exact ⟨mem, hmem', heq⟩
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; exact nomatch heq
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h3; exact nomatch heq
      · obtain ⟨_, _, heq⟩ := List.mem_map.mp h4; exact nomatch heq
    obtain ⟨mem, hmem', heqM⟩ := hmemM
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj heqM
    obtain ⟨_, _, _, _, hEta⟩ := h.members_caps_ok mem hmem'
    obtain ⟨_, _, _, c0, hctors, hEtaCtor, hEtaP, hEtaF⟩ := hEta heta
    obtain ⟨m, hm, hmemIdx⟩ := List.getElem_of_mem hmem'
    have hflat : (m, 0, c0) ∈ spec.flatCtors :=
      mem_flatCtors_iff.mpr ⟨mem, by rw [List.getElem?_eq_getElem hm, hmemIdx], by simp [hctors]⟩
    have hfC : env₂.find? c0.cv.name = some (.ctorInfo c0.cv spec.nP c0.nF) := by
      rw [h.env_eq, envAfterTables_eq_consInfos]
      exact consInfos_find?_mem env (blockInfos spec) h.names_nodup
        (UniformBlockSpec.ctorInfo spec.nP c0) (ctorInfo_mem_blockInfos hflat)
    exact ⟨c0.cv.name, c0.cv, hEtaCtor, by rwa [hEtaP, hEtaF]⟩
  · have hnot : ∀ c ∈ (blockInfos spec).reverse, c.name ≠ T := fun c hc heq =>
      hmem ⟨c, List.mem_reverse.mp hc, heq⟩
    have hf0 : env.find? T = some (.indInfo cvT caps) := by
      rw [h.env_eq, envAfterTables_eq_consInfos, consInfos_eq_append,
        EnvExt.find?_append_of_fresh hnot] at hf
      exact hf
    obtain ⟨C, cvC, hC, hfC⟩ := hE T cvT caps hf0 heta hres
    exact ⟨C, cvC, hC, hExt.find hfC⟩

private theorem consInfos_find?_not_mem {env : Env md} :
    ∀ {cs : List (ConstantInfo md)} {n : Key md},
      (∀ c ∈ cs, c.name ≠ n) → (consInfos env cs).find? n = env.find? n
  | [], _, _ => rfl
  | c :: rest, n, hne => by
    rw [consInfos_cons, consInfos_find?_not_mem (fun c' hc' => hne c' (.tail _ hc')),
      Ix.Kernel.Env.find?_cons]
    split
    · next heq => exact absurd heq (hne c (.head _))
    · rfl

/-- `isProjFnShape`-free `CapsOk` preservation for `.indInfo` and `.ctorInfo` cons steps:
any pre-existing `EtaFamilyStored` projection slot holds a `.recInfo`, which can never
collide with a newly consed `.indInfo` or `.ctorInfo`. -/
private theorem capsOk_cons_indCtor {V : Type w} [SetTheory V] {μ : CheckMode} {env : Env md}
    (mp : EnvModelM V μ env)
    {c₀ : ConstantInfo md} {A : (LevelParam → Nat) → AnnotTerm}
    {inBlock : Key md → Prop}
    (hfresh : env.find? c₀.name = none)
    (hcross : ConsCrossEnv env c₀)
    (hnotRec : ∀ cv mI rP rules, c₀ ≠ .recInfo cv mI rP rules)
    (hkind : (∃ cvT caps, c₀ = .indInfo cvT caps ∧ inBlock c₀.name) ∨
      ∀ cv caps, c₀ ≠ .indInfo cv caps)
    (hother : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      env.find? T' = some (.indInfo cvT' caps') → ¬ inBlock T' →
      Ix.Kernel.reservedBasisNames.contains T' = false →
      caps'.eta = true →
      ∃ C cvC', caps'.etaCtor = some C ∧
        env.find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields))
    (m₂ : EnvModel V ⟨c₀ :: env.consts⟩)
    (hac : m₂.acval = acvalWith mp.base2.acval c₀.name A)
    (hblockLaws : ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
      inBlock T →
      (⟨c₀ :: env.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
      Ix.Kernel.reservedBasisNames.contains T = false →
      CapsLawsAt m₂ T cvT caps) :
    CapsOk m₂ := by
  have hdown : ∀ n : Key md, n ≠ c₀.name →
      (⟨c₀ :: env.consts⟩ : Env md).find? n = env.find? n := by
    intro n hn
    rw [Ix.Kernel.Env.find?_cons]
    simp only [Ne.symm hn, ↓reduceIte]
  have hneT : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      (⟨c₀ :: env.consts⟩ : Env md).find? T' = some (.indInfo cvT' caps') →
      ¬ inBlock T' → T' ≠ c₀.name := by
    intro T' cvT' caps' hf hnb hh
    rcases hkind with ⟨cvT₀, caps₀, rfl, hin⟩ | hnotind
    · exact hnb (hh ▸ hin)
    · rw [hh, Ix.Kernel.Env.find?_cons_self] at hf
      exact hnotind cvT' caps' (Option.some.inj hf)
  constructor
  · intro T' cvT' caps' hf hcape hres hfam φ' C hC us hlen
    by_cases hin : inBlock T'
    · exact (hblockLaws T' cvT' caps' hin hf hres).1 hcape hfam φ' C hC us hlen
    have hnT' : T' ≠ c₀.name := hneT T' cvT' caps' hf hin
    have hfE : env.find? T' = some (.indInfo cvT' caps') := by
      rwa [hdown _ hnT'] at hf
    obtain ⟨C', cvC', hC', hfC'⟩ := hother T' cvT' caps' hfE hin hres hcape
    obtain rfl : C' = C := Option.some.inj (hC'.symm.trans hC)
    have hnC : C' ≠ c₀.name := fun hh => by rw [hh, hfresh] at hfC'; exact nomatch hfC'
    have hnP : ∀ j, j < caps'.etaFields → Ix.Kernel.projFnName T' j ≠ c₀.name := fun j hj hh => by
      obtain ⟨_, _, _, _, hfP⟩ := hfam
      obtain ⟨cv2, mI2, rP2, rules2, hf2⟩ := hfP j hj
      rw [hh, Ix.Kernel.Env.find?_cons_self] at hf2
      exact hnotRec cv2 mI2 rP2 rules2 (Option.some.inj hf2)
    have hfam₀ : Ix.Kernel.EtaFamilyStored env T' caps' := by
      obtain ⟨C'', hC'', hCres, ⟨cvC'', hfC''⟩, hfP⟩ := hfam
      obtain rfl : C'' = C' := Option.some.inj (hC''.symm.trans hC')
      refine ⟨C'', hC'', hCres, ⟨cvC'', by rwa [hdown _ hnC] at hfC''⟩, fun j hj => ?_⟩
      obtain ⟨cv2, mI2, rP2, rules2, hf2⟩ := hfP j hj
      exact ⟨cv2, mI2, rP2, rules2, by rwa [hdown _ (hnP j hj)] at hf2⟩
    obtain ⟨TVa, hTVa, hokTVa, hlaw⟩ :=
      mp.caps_ok.1 T' cvT' caps' hfE hcape hres hfam₀ φ' C' hC' us hlen
    refine ⟨TVa, ?_, hokTVa, ?_⟩
    · rw [hac]
      exact denoteMeta_cons_mono hfresh
        ((hcross.typeOf hfE).instantiateLevelParams _ _) _ 0
        (constsBound_instType mp.base2.wf
          (Ix.Kernel.Semantics.Env.find?_mem hfE) us) hTVa
    · intro ρ ts rest x hlents hfit hmem
      rw [hac, acvalWith_ne hnT'] at hmem
      have hfab : etaFabArgsV
            (fun n => interp V ρ (m₂.acval n (Level.substFn φ' cvT'.levelParams us)))
            T' ts x caps'.etaFields
          = etaFabArgsV
            (fun n => interp V ρ (mp.base2.acval n (Level.substFn φ' cvT'.levelParams us)))
            T' ts x caps'.etaFields := by
        unfold etaFabArgsV projSpines
        refine congrArg _ (List.map_congr_left fun j hj => ?_)
        dsimp only
        rw [hac, acvalWith_ne (hnP j (List.mem_range.mp hj))]
      rw [hfab, hac, acvalWith_ne hnC]
      exact hlaw ρ ts rest x hlents hfit hmem
  · intro T' cvT' caps' hf hcapu hres φ' us hlen
    by_cases hin : inBlock T'
    · exact (hblockLaws T' cvT' caps' hin hf hres).2 hcapu φ' us hlen
    have hnT' : T' ≠ c₀.name := hneT T' cvT' caps' hf hin
    have hfE : env.find? T' = some (.indInfo cvT' caps') := by
      rwa [hdown _ hnT'] at hf
    obtain ⟨TVa, hTVa, hokTVa, hlaw⟩ := mp.caps_ok.2 T' cvT' caps' hfE hcapu hres φ' us hlen
    refine ⟨TVa, ?_, hokTVa, ?_⟩
    · rw [hac]
      exact denoteMeta_cons_mono hfresh
        ((hcross.typeOf hfE).instantiateLevelParams _ _) _ 0
        (constsBound_instType mp.base2.wf
          (Ix.Kernel.Semantics.Env.find?_mem hfE) us) hTVa
    · intro ρ ts rest x y hlents hfit hmx hmy
      rw [hac, acvalWith_ne hnT'] at hmx hmy
      exact hlaw ρ ts rest x y hlents hfit hmx hmy

/-- `isProjFnShape`-free Stage-1 fold across member formers (`env → envAfterFormers`). -/
private theorem foldUniformFormersEx {V : Type w} [SetTheory V] {μ : CheckMode} :
    ∀ {env : Env md} {ex : List (Key md)} (u : EnvModelUEx V μ env ex)
      (inBlock : Key md → Prop)
      (members : List (UniformMemberSpec md))
      (leaves : UniformMemberSpec md → (LevelParam → Nat) → AnnotTerm),
      (∀ mem ∈ members, inBlock mem.cv.name) →
      (∀ mem ∈ members, env.find? mem.cv.name = none) →
      ((members.map fun mem => mem.cv.name).Nodup) →
      (∀ mem ∈ members, Ix.Kernel.reservedBasisNames.contains mem.cv.name = false) →
      (∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
        env.find? T' = some (.indInfo cvT' caps') → ¬ inBlock T' →
        Ix.Kernel.reservedBasisNames.contains T' = false →
        caps'.eta = true →
        ∃ C cvC', caps'.etaCtor = some C ∧
          env.find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields)) →
      (∀ mem ∈ members,
        mem.cv.type.hasFvar = false ∧
        mem.cv.type.allLevelParamsDefined mem.cv.levelParams = true ∧
        mem.cv.type.constsResolve env = true ∧
        mem.cv.type.looseBVarsBounded 0 = true ∧
        Ix.Kernel.IndCapsWF (.indInfo mem.cv mem.caps)) →
      (∀ mem ∈ members,
        (∀ ψ, Term.Closed (leaves mem ψ).erase) ∧
        (∀ ψ₁ ψ₂, (∀ p ∈ mem.cv.levelParams, ψ₁ p = ψ₂ p) → leaves mem ψ₁ = leaves mem ψ₂) ∧
        (∀ ψ ρ, WellDenotedV V ρ (leaves mem ψ))) →
      (∀ (pre : List (UniformMemberSpec md)) (mem : UniformMemberSpec md)
        (suf : List (UniformMemberSpec md)),
        members = pre ++ mem :: suf →
        let env₁ := consInfos env (pre.map UniformBlockSpec.memberInfo)
        let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun m' => (m'.cv.name, leaves m'))
        (∀ ψ, ∃ ta,
          denoteMeta (acvalWith ac₁ mem.cv.name (leaves mem))
            ⟨.indInfo mem.cv mem.caps :: env₁.consts⟩ ψ 0 mem.cv.type = some ta ∧
          (∀ ρ, WellDenotedV V ρ ta) ∧
          (∀ ρ, interp V ρ (leaves mem ψ) ∈ˢ interp V ρ ta)) ∧
        (∀ m₂ : EnvModel V ⟨.indInfo mem.cv mem.caps :: env₁.consts⟩,
          m₂.acval = acvalWith ac₁ mem.cv.name (leaves mem) →
          ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
            inBlock T →
            (⟨.indInfo mem.cv mem.caps :: env₁.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
            Ix.Kernel.reservedBasisNames.contains T = false →
            CapsLawsAt m₂ T cvT caps)) →
      ∃ u₁ : EnvModelUEx V μ (consInfos env (members.map UniformBlockSpec.memberInfo))
          ((members.map fun mem => mem.cv.name).reverse ++ ex),
        u₁.mp.base2.acval =
          acvalWithList u.mp.base2.acval (members.map fun m' => (m'.cv.name, leaves m')) ∧
        ModelExt u.mp u₁.mp ∧
        u₁.lfpBlocks = u.lfpBlocks
  | _, _, u, _, [], _, _, _, _, _, _, _, _, _ => ⟨u, rfl, ModelExt.refl, rfl⟩
  | env, ex, u, inBlock, mem :: rest, leaves, hin, hfr, hnd, hnres, hother, hwfM, hleaf, hstep => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? mem.cv.name = none := hfr mem (.head _)
    obtain ⟨hfv, hlps, hres, hlb, hcapsWF⟩ := hwfM mem (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.indInfo mem.cv mem.caps :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF hfv hlps (Ix.Kernel.Expr.constsResolve_mono hres) hlb
          (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
          (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h)) hcapsWF)
    obtain ⟨hvcl, hpar, hwdV⟩ := hleaf mem (.head _)
    obtain ⟨hty0, hbl0⟩ := hstep [] mem rest rfl
    have hcaps0 : ∀ m₂ : EnvModel V ⟨.indInfo mem.cv mem.caps :: env.consts⟩,
        m₂.acval = acvalWith u.mp.base2.acval mem.cv.name (leaves mem) → CapsOk m₂ :=
      fun m₂ hm₂ => capsOk_cons_indCtor u.mp (c₀ := .indInfo mem.cv mem.caps) (A := leaves mem)
        (inBlock := inBlock) hfr0 (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
        (Or.inl ⟨mem.cv, mem.caps, rfl, hin mem (.head _)⟩) hother m₂ hm₂ (hbl0 m₂ hm₂)
    obtain ⟨u0, hac0, hext0, hlfp0⟩ := stepUniformMemberEx (ex' := mem.cv.name :: ex) u
      (c₀ := .indInfo mem.cv mem.caps) (A := leaves mem)
      hfr0 (hnres mem (.head _)) (Or.inl ⟨mem.cv, mem.caps, rfl⟩)
      hwf0 hvcl hpar hwdV hty0 hcaps0
      (fun _ hn => List.mem_cons_of_mem _ hn)
      (fun _ _ _ => Or.inr List.mem_cons_self)
      (fun _ hn => (List.mem_cons.mp hn).elim Or.inr Or.inl)
      (fun _ _ _ _ => rfl)
    obtain ⟨u1, hac1, hext1, hlfp1⟩ := foldUniformFormersEx u0 inBlock rest leaves
      (fun m' hm' => hin m' (.tail _ hm'))
      (fun m' hm' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          exact absurd (by change mem.cv.name = m'.cv.name at heq; rw [heq]; exact List.mem_map_of_mem hm') hnd.1
        · exact hfr m' (.tail _ hm'))
      hnd.2
      (fun m' hm' => hnres m' (.tail _ hm'))
      (fun T' cvT' caps' hf hnb hres' heta => by
        have hne : (ConstantInfo.indInfo mem.cv mem.caps).name ≠ T' :=
          fun heq => hnb (heq ▸ hin mem (.head _))
        rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · next heq => exact absurd heq hne
        · obtain ⟨C, cvC', hC, hfC⟩ := hother T' cvT' caps' hf hnb hres' heta
          exact ⟨C, cvC', hC, Ix.Kernel.Env.find?_cons_of_fresh hfr0 hfC⟩)
      (fun m' hm' => by
        obtain ⟨a, b, c, d, e⟩ := hwfM m' (.tail _ hm')
        exact ⟨a, b, Ix.Kernel.Expr.constsResolve_mono c, d, e⟩)
      (fun m' hm' => hleaf m' (.tail _ hm'))
      (fun pre m' suf heq => by
        have h := hstep (mem :: pre) m' suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, UniformBlockSpec.memberInfo, consInfos, acvalWithList] at h
        rwa [hac0])
    have hexEq : (rest.map fun mem => mem.cv.name).reverse ++ mem.cv.name :: ex =
        ((mem :: rest).map fun mem => mem.cv.name).reverse ++ ex := by
      simp [List.reverse_cons, List.append_assoc]
    have castEx : ∀ {ex₁ ex₂ : List (Key md)} (h : ex₁ = ex₂)
        (u' : EnvModelUEx V μ (consInfos env ((mem :: rest).map UniformBlockSpec.memberInfo)) ex₁),
        (h ▸ u' : EnvModelUEx V μ _ ex₂).mp = u'.mp ∧
        (h ▸ u' : EnvModelUEx V μ _ ex₂).lfpBlocks = u'.lfpBlocks := by
      intro ex₁ ex₂ h u'
      cases h
      exact ⟨rfl, rfl⟩
    have ⟨hmpC, hlfpC⟩ := castEx hexEq u1
    refine ⟨hexEq ▸ u1, ?_, ?_, ?_⟩
    · rw [hmpC, hac1, hac0]; rfl
    · rw [hmpC]; exact hext0.trans hext1
    · rw [hlfpC]; exact hlfp1.trans hlfp0

/-- `isProjFnShape`-free Stage-2 fold across block constructors (`envAfterFormers → envAfterCtors`). -/
private theorem foldUniformCtorsEx {V : Type w} [SetTheory V] {μ : CheckMode} :
    ∀ {env : Env md} {ex : List (Key md)} (u : EnvModelUEx V μ env ex)
      (inBlock : Key md → Prop)
      (ctors : List (Nat × Nat × UniformCtorSpec md))
      (nP : Nat)
      (leaves : Nat × Nat × UniformCtorSpec md → (LevelParam → Nat) → AnnotTerm),
      (∀ e ∈ ctors, env.find? e.2.2.cv.name = none) →
      ((ctors.map fun e => e.2.2.cv.name).Nodup) →
      (∀ e ∈ ctors, Ix.Kernel.reservedBasisNames.contains e.2.2.cv.name = false) →
      (∀ e ∈ ctors, ∀ T : Key md, T ∉ ex →
        uCtorEntry T (UniformBlockSpec.ctorInfo nP e.2.2) = none) →
      (∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
        env.find? T' = some (.indInfo cvT' caps') → ¬ inBlock T' →
        Ix.Kernel.reservedBasisNames.contains T' = false →
        caps'.eta = true →
        ∃ C cvC', caps'.etaCtor = some C ∧
          env.find? C = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields)) →
      (∀ e ∈ ctors,
        e.2.2.cv.type.hasFvar = false ∧
        e.2.2.cv.type.allLevelParamsDefined e.2.2.cv.levelParams = true ∧
        e.2.2.cv.type.constsResolve env = true ∧
        e.2.2.cv.type.looseBVarsBounded 0 = true) →
      (∀ e ∈ ctors,
        (∀ ψ, Term.Closed (leaves e ψ).erase) ∧
        (∀ ψ₁ ψ₂, (∀ p ∈ e.2.2.cv.levelParams, ψ₁ p = ψ₂ p) → leaves e ψ₁ = leaves e ψ₂) ∧
        (∀ ψ ρ, WellDenotedV V ρ (leaves e ψ))) →
      (∀ (pre : List (Nat × Nat × UniformCtorSpec md)) (e : Nat × Nat × UniformCtorSpec md)
        (suf : List (Nat × Nat × UniformCtorSpec md)),
        ctors = pre ++ e :: suf →
        let env₁ := consInfos env (pre.map fun x => UniformBlockSpec.ctorInfo nP x.2.2)
        let ac₁ := acvalWithList u.mp.base2.acval (pre.map fun x => (x.2.2.cv.name, leaves x))
        (∀ ψ, ∃ ta,
          denoteMeta (acvalWith ac₁ e.2.2.cv.name (leaves e))
            ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env₁.consts⟩ ψ 0 e.2.2.cv.type = some ta ∧
          (∀ ρ, WellDenotedV V ρ ta) ∧
          (∀ ρ, interp V ρ (leaves e ψ) ∈ˢ interp V ρ ta)) ∧
        (∀ m₂ : EnvModel V ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env₁.consts⟩,
          m₂.acval = acvalWith ac₁ e.2.2.cv.name (leaves e) →
          ∀ (T : Key md) (cvT : ConstantVal md) (caps : IndCaps md),
            inBlock T →
            (⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env₁.consts⟩ : Env md).find? T = some (.indInfo cvT caps) →
            Ix.Kernel.reservedBasisNames.contains T = false →
            CapsLawsAt m₂ T cvT caps)) →
      ∃ u₂ : EnvModelUEx V μ (consInfos env (ctors.map fun e => UniformBlockSpec.ctorInfo nP e.2.2)) ex,
        u₂.mp.base2.acval =
          acvalWithList u.mp.base2.acval (ctors.map fun e => (e.2.2.cv.name, leaves e)) ∧
        ModelExt u.mp u₂.mp ∧
        u₂.lfpBlocks = u.lfpBlocks
  | _, _, u, _, [], _, _, _, _, _, _, _, _, _, _ => ⟨u, rfl, ModelExt.refl, rfl⟩
  | env, ex, u, inBlock, e :: rest, nP, leaves, hfr, hnd, hnres, hhead, hother, hwfC, hleaf, hstep => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? e.2.2.cv.name = none := hfr e (.head _)
    obtain ⟨hfv, hlps, hres, hlb⟩ := hwfC e (.head _)
    have hwf0 : Ix.Kernel.EnvWF ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env.consts⟩ :=
      Ix.Kernel.EnvWF.cons u.mp.base2.wf
        (Ix.Kernel.structConstWF hfv hlps (Ix.Kernel.Expr.constsResolve_mono hres) hlb
          (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
          (fun _ h => ConstantInfo.noConfusion rfl (heq_of_eq h))
          (fun _ _ h => nomatch h))
    obtain ⟨hvcl, hpar, hwdV⟩ := hleaf e (.head _)
    obtain ⟨hty0, hbl0⟩ := hstep [] e rest rfl
    have hcaps0 : ∀ m₂ : EnvModel V ⟨.ctorInfo e.2.2.cv nP e.2.2.nF :: env.consts⟩,
        m₂.acval = acvalWith u.mp.base2.acval e.2.2.cv.name (leaves e) → CapsOk m₂ :=
      fun m₂ hm₂ => capsOk_cons_indCtor u.mp (c₀ := .ctorInfo e.2.2.cv nP e.2.2.nF) (A := leaves e)
        (inBlock := inBlock) hfr0 (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
        (Or.inr fun _ _ h => nomatch h) hother m₂ hm₂ (hbl0 m₂ hm₂)
    obtain ⟨u0, hac0, hext0, hlfp0⟩ := stepUniformMemberEx (ex' := ex) u
      (c₀ := .ctorInfo e.2.2.cv nP e.2.2.nF) (A := leaves e)
      hfr0 (hnres e (.head _)) (Or.inr ⟨e.2.2.cv, nP, e.2.2.nF, rfl⟩)
      hwf0 hvcl hpar hwdV hty0 hcaps0
      (fun _ hn => hn)
      (fun _ _ h => nomatch h)
      (fun _ hn => Or.inl hn)
      (fun D hD c hc => hhead e (.head _) (D.member c) (u.lfpCover.fresh D hD c hc))
    obtain ⟨u1, hac1, hext1, hlfp1⟩ := foldUniformCtorsEx u0 inBlock rest nP leaves
      (fun e' he' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          exact absurd (by change e.2.2.cv.name = e'.2.2.cv.name at heq; rw [heq]; exact List.mem_map_of_mem he') hnd.1
        · exact hfr e' (.tail _ he'))
      hnd.2
      (fun e' he' => hnres e' (.tail _ he'))
      (fun e' he' => hhead e' (.tail _ he'))
      (fun T' cvT' caps' hf hnb hres' heta => by
        rw [Ix.Kernel.Env.find?_cons] at hf
        split at hf
        · exact nomatch Option.some.inj hf
        · obtain ⟨C, cvC', hC, hfC⟩ := hother T' cvT' caps' hf hnb hres' heta
          exact ⟨C, cvC', hC, Ix.Kernel.Env.find?_cons_of_fresh hfr0 hfC⟩)
      (fun e' he' => by
        obtain ⟨a, b, c, d⟩ := hwfC e' (.tail _ he')
        exact ⟨a, b, Ix.Kernel.Expr.constsResolve_mono c, d⟩)
      (fun e' he' => hleaf e' (.tail _ he'))
      (fun pre e' suf heq => by
        have h := hstep (e :: pre) e' suf (by rw [heq]; rfl)
        dsimp only [List.map_cons, UniformBlockSpec.ctorInfo, consInfos, acvalWithList] at h
        rwa [hac0])
    refine ⟨u1, ?_, hext0.trans hext1, hlfp1.trans hlfp0⟩
    rw [hac1, hac0]; rfl

end Stage12Kit

/-! ## Section 2: `Rules.DefEq` Pi-to-Sort inversion, ZFC `piSet` alias inversion, and former data -/

section FormerExtraction

variable {md : Mode}

/-- Syntactic non-Pi/non-Sort/non-bvar/non-fvar residual is preserved by `instantiateLevelParams`,
`instantiate1`, and `uInstPisWith`, making `instTy.stripPis nI = some (_, .sort _)` impossible. -/
private theorem piBinders_eq_stripPis (e : Expr md) :
    e.stripPis e.piBinders.1.length = some e.piBinders := by
  induction e with
  | forallE dom body bm _ ihb =>
    simp only [Expr.piBinders, List.length_cons, Expr.stripPis]
    rw [ihb]
    rfl
  | _ => simp [Expr.piBinders, Expr.stripPis]

private theorem piBinders_snd_not_forallE (e : Expr md) :
    ∀ t b m, e.piBinders.2 ≠ .forallE t b m := by
  induction e with
  | forallE _ _ _ _ ihb => simpa [Expr.piBinders] using ihb
  | _ => intro _ _ _ h; simp [Expr.piBinders] at h

private theorem piBinders_snd_not_fvar {e : Expr md} (hfv : e.hasFvar = false) :
    ∀ i ty, e.piBinders.2 ≠ .fvar i ty := by
  induction e with
  | forallE _ _ _ _ ihb =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simpa [Expr.piBinders] using ihb hfv.2
  | fvar _ _ => simp [Expr.hasFvar] at hfv
  | _ => intro _ _ h; simp [Expr.piBinders] at h

private def isHeadNonPiSortVar : Expr md → Bool
  | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => true
  | _ => false

private theorem isHeadNonPiSortVar_instantiate1 (a : Expr md) (k : Nat) {e : Expr md}
    (h : isHeadNonPiSortVar e = true) : isHeadNonPiSortVar (e.instantiate1 a k) = true := by
  cases e <;> simp [isHeadNonPiSortVar, Expr.instantiate1] at h ⊢

private theorem isHeadNonPiSortVar_instantiateLevelParams (lps : List LevelParam) (us : List Level)
    {e : Expr md} (h : isHeadNonPiSortVar e = true) :
    isHeadNonPiSortVar (e.instantiateLevelParams lps us) = true := by
  cases e <;> simp [isHeadNonPiSortVar, Expr.instantiateLevelParams] at h ⊢

private theorem piBinders_snd_instantiateLevelParams (lps : List LevelParam) (us : List Level) :
    ∀ (e : Expr md), isHeadNonPiSortVar e.piBinders.2 = true →
      isHeadNonPiSortVar (e.instantiateLevelParams lps us).piBinders.2 = true
  | .forallE _ body _, h => by
    simp only [Expr.instantiateLevelParams, Expr.piBinders] at h ⊢
    exact piBinders_snd_instantiateLevelParams lps us body h
  | .const _ _, _ | .app _ _, _ | .lam _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl
  | .bvar _, h | .fvar _ _, h | .sort _, h => by simp [Expr.piBinders, isHeadNonPiSortVar] at h

private theorem piBinders_snd_instantiate1 (a : Expr md) :
    ∀ (e : Expr md) (k : Nat), isHeadNonPiSortVar e.piBinders.2 = true →
      isHeadNonPiSortVar (e.instantiate1 a k).piBinders.2 = true
  | .forallE _ body _, k, h => by
    simp only [Expr.instantiate1, Expr.piBinders] at h ⊢
    exact piBinders_snd_instantiate1 a body (k + 1) h
  | .const _ _, _, _ | .app _ _, _, _ | .lam _ _ _, _, _
  | .letE _ _ _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => rfl
  | .bvar _, _, h | .fvar _ _, _, h | .sort _, _, h => by
    simp [Expr.piBinders, isHeadNonPiSortVar] at h

private theorem piBinders_snd_uInstPisWith :
    ∀ {args : List (Expr md)} {e inst : Expr md},
      uInstPisWith args e = some inst →
      isHeadNonPiSortVar e.piBinders.2 = true →
      isHeadNonPiSortVar inst.piBinders.2 = true
  | [], _, _, hi, h => by cases hi; exact h
  | a :: as, .forallE _ body _, inst, hi, h =>
    piBinders_snd_uInstPisWith (e := body.instantiate1 a) hi
      (piBinders_snd_instantiate1 a body 0 (by simpa [Expr.piBinders] using h))
  | _ :: _, .bvar _, _, hi, _ | _ :: _, .fvar _ _, _, hi, _ | _ :: _, .sort _, _, hi, _
  | _ :: _, .const _ _, _, hi, _ | _ :: _, .app _ _, _, hi, _ | _ :: _, .lam _ _ _, _, hi, _
  | _ :: _, .letE _ _ _ _, _, hi, _ | _ :: _, .lit _, _, hi, _ | _ :: _, .proj _ _ _, _, hi, _ =>
    by simp [uInstPisWith] at hi

private theorem stripPis_sort_impossible_of_nonPiSortVar :
    ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {s : Level},
      isHeadNonPiSortVar e.piBinders.2 = true →
      e.stripPis n = some (bs, .sort s) → False
  | 0, e, _, _, h, hst => by
    cases e <;> simp [Expr.stripPis, Expr.piBinders, isHeadNonPiSortVar] at h hst
  | n + 1, .forallE _ body _, _, _, h, hst => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', r⟩, hb, heq⟩ := hst
    cases heq
    exact stripPis_sort_impossible_of_nonPiSortVar (by simpa [Expr.piBinders] using h) hb
  | _ + 1, .bvar _, _, _, _, hst | _ + 1, .fvar _ _, _, _, _, hst
  | _ + 1, .sort _, _, _, _, hst | _ + 1, .const _ _, _, _, _, hst
  | _ + 1, .app _ _, _, _, _, hst | _ + 1, .lam _ _ _, _, _, _, hst
  | _ + 1, .letE _ _ _ _, _, _, _, hst | _ + 1, .lit _, _, _, _, hst
  | _ + 1, .proj _ _ _, _, _, _, hst => by simp [Expr.stripPis] at hst

/-- **Complete `LfpOwn.formerSort` helper for BOTH syntactic Pi-to-Sort and alias formers**
(via `formerSort_of_stripPis` when `cv.type.piBinders.2 = .sort _`, and vacuity via
`isHeadNonPiSortVar` otherwise!). -/
private theorem formerSort_of_alias_or_direct {V : Type w} [SetTheory V]
    {D : LfpDatum V md} {c nP nI₀ : Nat} {cv : ConstantVal md} {caps : IndCaps md}
    {synTy : Expr md} {bsSyn : List (Expr md × BinderMeta)} {sSyn : Level}
    (hfv : cv.type.hasFvar = false)
    (hnP : caps.nparams = nP)
    (hsynStrip : synTy.stripPis (nP + nI₀) = some (bsSyn, .sort sSyn))
    (hw : ∀ ψ, Level.eval ψ sSyn = D.w ψ)
    (hid : ∀ ψ, (D.ids c ψ).length = nI₀)
    (hdisj : cv.type = synTy ∨
      ((∀ j, cv.type.piBinders.2 ≠ .bvar j) ∧
       (∀ s₀, cv.type.piBinders.2 = .sort s₀ →
          cv.type.piBinders.1.length = nP + nI₀ ∧
          ∀ φ : LevelParam → Nat, Level.eval φ s₀ = Level.eval φ sSyn))) :
    ∀ (lps : List LevelParam) (us : List Level) (pArgs : List (Expr md)) (instTy : Expr md)
      (nI : Nat) (ibs : List (Expr md × BinderMeta)) (sC : Level),
      lps = cv.levelParams → us.length = lps.length → pArgs.length = caps.nparams →
      uInstPisWith pArgs (cv.type.instantiateLevelParams lps us) = some instTy →
      instTy.stripPis nI = some (ibs, .sort sC) →
      (∃ bs₀ s₀, cv.type.stripPis (caps.nparams + nI) = some (bs₀, .sort s₀)) ∧
      ∀ φ : LevelParam → Nat,
        Level.eval φ sC = D.w (Level.substFn φ lps us) ∧
        nI = (D.ids c (Level.substFn φ lps us)).length := by
  rcases hdisj with rfl | ⟨hnotBvar, hsortGuard⟩
  · exact formerSort_of_stripPis hnP hsynStrip hw hid
  · cases hpb : cv.type.piBinders.2 with
    | sort s₀ =>
      obtain ⟨hlenEq, hsEq⟩ := hsortGuard s₀ hpb
      have hst0 : cv.type.stripPis (nP + nI₀) = some (cv.type.piBinders.1, .sort s₀) := by
        have h1 := piBinders_eq_stripPis cv.type
        rw [show cv.type.piBinders = (cv.type.piBinders.1, .sort s₀) from Prod.ext rfl hpb,
          hlenEq] at h1
        exact h1
      exact formerSort_of_stripPis hnP hst0 (fun ψ => (hsEq ψ).trans (hw ψ)) hid
    | bvar j => exact absurd hpb (hnotBvar j)
    | fvar i ty => exact absurd hpb (piBinders_snd_not_fvar hfv i ty)
    | forallE t b m => exact absurd hpb (piBinders_snd_not_forallE cv.type t b m)
    | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      intro lps us pArgs instTy nI ibs sC _ _ _ hinst hstripI
      have hhead : isHeadNonPiSortVar cv.type.piBinders.2 = true := by
        rw [hpb]; rfl
      have hheadInst := piBinders_snd_uInstPisWith hinst
        (piBinders_snd_instantiateLevelParams lps us cv.type hhead)
      exact False.elim (stripPis_sort_impossible_of_nonPiSortVar hheadInst hstripI)

/-! ### ZFC `piSet` alias-former inversion -/

section PiSetInv

variable {V : Type w} [SetTheory V]

open Classical in
private theorem piSet_nonempty_of_mkPisAV_sort :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {u : Nat} {ρ : Nat → V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      ∃ f : V, f ∈ˢ interp V ρ (mkPisAV ab (.sort u))
  | [], u, _, _ => ⟨empty, empty_mem_univ u⟩
  | d :: ab, u, ρ, hpos => by
    have hd : d.2.1 ≠ 0 := hpos d (.head _)
    have hrest : ∀ a : V, a ∈ˢ interp V ρ d.2.2 →
        ∃ y, y ∈ˢ interp V (cons a ρ) (mkPisAV ab (.sort u)) :=
      fun a _ => piSet_nonempty_of_mkPisAV_sort (fun d' hd' => hpos d' (.tail _ hd'))
    refine ⟨graph (fun a => if h : a ∈ˢ interp V ρ d.2.2 then Classical.choose (hrest a h) else empty)
      (interp V ρ d.2.2), ?_⟩
    show _ ∈ˢ piR d.2.1 (interp V ρ d.2.2) (fun a => interp V (cons a ρ) (mkPisAV ab (.sort u)))
    simp only [piR, hd, ↓reduceIte]
    refine graph_mem_piSet fun a ha => ?_
    simp only [dif_pos ha]
    exact Classical.choose_spec (hrest a ha)

open Classical in
/-- **ZFC `piR = piSet` inversion**: if `piR v₁ A₁ B₁ = piSet A₂ B₂` and `piSet A₂ B₂`
is nonempty, then `v₁ ≠ 0`, `A₁ = A₂`, and `B₁ a = B₂ a` for every `a ∈ˢ A₁`! -/
private theorem piR_eq_piSet_inv {v₁ : Nat} {A₁ A₂ : V} {B₁ B₂ : V → V}
    (heq : piR v₁ A₁ B₁ = piSet A₂ B₂)
    (hne : ∃ f₀ : V, f₀ ∈ˢ piSet A₂ B₂) :
    v₁ ≠ 0 ∧ A₁ = A₂ ∧ ∀ a, a ∈ˢ A₁ → B₁ a = B₂ a := by
  obtain ⟨f₀, hf₀⟩ := hne
  have hv₁ : v₁ ≠ 0 := by
    intro h0; subst h0
    rw [piR_zero] at heq
    have hmem : f₀ ∈ˢ truthVal (∀ x, x ∈ˢ A₁ → ∃ y, y ∈ˢ B₁ x) := heq ▸ hf₀
    have hf₀pt : f₀ = pt := (mem_truthVal.mp hmem).2
    exact ne_pt_of_mem_piSet hf₀ hf₀pt
  simp only [piR, hv₁, ↓reduceIte] at heq
  have hf₀1 : f₀ ∈ˢ piSet A₁ B₁ := heq ▸ hf₀
  have hA : A₁ = A₂ := by
    apply ext
    intro a
    constructor
    · intro ha
      obtain ⟨y, hy, _⟩ := (mem_piSet.mp hf₀1).2 a ha
      obtain ⟨a', ha', _, _, hp⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hf₀).1 _ hy)
      obtain ⟨rfl, _⟩ := kpair_inj hp
      exact ha'
    · intro ha
      obtain ⟨y, hy, _⟩ := (mem_piSet.mp hf₀).2 a ha
      obtain ⟨a', ha', _, _, hp⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hf₀1).1 _ hy)
      obtain ⟨rfl, _⟩ := kpair_inj hp
      exact ha'
  subst hA
  refine ⟨hv₁, rfl, fun a ha => ?_⟩
  apply ext
  intro y
  constructor
  · intro hy
    let g : V := graph (fun x => if x = a then y else SetTheory.app f₀ x) A₁
    have hg1 : g ∈ˢ piSet A₁ B₁ := graph_mem_piSet fun x hx => by
      split
      · next hxa => subst hxa; exact hy
      · exact app_mem_of_mem_piSet hf₀1 hx
    have hg2 : g ∈ˢ piSet A₁ B₂ := heq ▸ hg1
    have hga : SetTheory.app g a = y := by
      rw [app_graph ha]; simp
    rw [← hga]
    exact app_mem_of_mem_piSet hg2 ha
  · intro hy
    let g : V := graph (fun x => if x = a then y else SetTheory.app f₀ x) A₁
    have hg2 : g ∈ˢ piSet A₁ B₂ := graph_mem_piSet fun x hx => by
      split
      · next hxa => subst hxa; exact hy
      · exact app_mem_of_mem_piSet hf₀ hx
    have hg1 : g ∈ˢ piSet A₁ B₁ := heq.symm ▸ hg2
    have hga : SetTheory.app g a = y := by
      rw [app_graph ha]; simp
    rw [← hga]
    exact app_mem_of_mem_piSet hg1 ha

/-- Iterated `piR = piSet` inversion over `n` binders when the RHS is a nonzero-bit
`mkPisAV ab₂ (.sort w)`. -/
private theorem mkPisAV_eq_mkPisAV_sort_inv :
    ∀ {ab₁ ab₂ rest₂ : List (Nat × Nat × AnnotTerm)} {body₁ : AnnotTerm} {u : Nat} {ρ : Nat → V},
      ab₁.length = ab₂.length →
      (∀ d ∈ ab₂ ++ rest₂, d.2.1 ≠ 0) →
      interp V ρ (mkPisAV ab₁ body₁) = interp V ρ (mkPisAV (ab₂ ++ rest₂) (.sort u)) →
      (∀ as : List V, SpineFit ρ (ab₂.map (·.2.2)) as →
        SpineFit ρ (ab₁.map (·.2.2)) as ∧
        interp V (consList as ρ) body₁ = interp V (consList as ρ) (mkPisAV rest₂ (.sort u))) ∧
      (∀ as : List V, SpineFit ρ (ab₁.map (·.2.2)) as →
        SpineFit ρ (ab₂.map (·.2.2)) as)
  | [], [], rest₂, body₁, u, ρ, _, _, heq => by
    simp only [List.nil_append, List.map_nil, mkPisAV] at heq ⊢
    exact ⟨fun as hsp => by
        cases as with
        | nil => exact ⟨trivial, heq⟩
        | cons _ _ => exact hsp.elim,
      fun as hsp => by
        cases as with
        | nil => trivial
        | cons _ _ => exact hsp.elim⟩
  | d₁ :: ab₁, d₂ :: ab₂, rest₂, body₁, u, ρ, hlen, hpos, heq => by
    simp only [List.cons_append, mkPisAV, interp_pi] at heq
    have hd₂ : d₂.2.1 ≠ 0 := hpos d₂ (.head _)
    conv at heq => rhs; simp only [piR, hd₂, ↓reduceIte]
    have hne : ∃ f₀ : V, f₀ ∈ˢ piSet (interp V ρ d₂.2.2)
        (fun a => interp V (cons a ρ) (mkPisAV (ab₂ ++ rest₂) (.sort u))) := by
      have h1 := piSet_nonempty_of_mkPisAV_sort (V := V) (ab := d₂ :: (ab₂ ++ rest₂)) (u := u) (ρ := ρ) hpos
      simpa only [mkPisAV, interp_pi, piR, hd₂, ↓reduceIte] using h1
    obtain ⟨_, hA, hB⟩ := piR_eq_piSet_inv heq hne
    have hih : ∀ a : V, a ∈ˢ interp V ρ d₂.2.2 →
        (∀ as : List V, SpineFit (cons a ρ) (ab₂.map (·.2.2)) as →
          SpineFit (cons a ρ) (ab₁.map (·.2.2)) as ∧
          interp V (consList as (cons a ρ)) body₁ =
            interp V (consList as (cons a ρ)) (mkPisAV rest₂ (.sort u))) ∧
        (∀ as : List V, SpineFit (cons a ρ) (ab₁.map (·.2.2)) as →
          SpineFit (cons a ρ) (ab₂.map (·.2.2)) as) :=
      fun a ha => mkPisAV_eq_mkPisAV_sort_inv (by simpa using hlen)
        (fun d hd => hpos d (.tail _ hd)) (hB a (hA ▸ ha))
    constructor
    · intro as hsp
      cases as with
      | nil => exact hsp.elim
      | cons a as =>
        obtain ⟨ha, hsp'⟩ := hsp
        obtain ⟨h1, h2⟩ := (hih a ha).1 as hsp'
        exact ⟨⟨hA ▸ ha, h1⟩, by simpa [consList] using h2⟩
    · intro as hsp
      cases as with
      | nil => exact hsp.elim
      | cons a as =>
        obtain ⟨ha, hsp'⟩ := hsp
        have ha2 : a ∈ˢ interp V ρ d₂.2.2 := hA ▸ ha
        exact ⟨ha2, (hih a ha2).2 as hsp'⟩
  | [], _ :: _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen

/-- Parameter-context `Sat` equivalence between two opened Pi-telescopes linked by
`StructDomsJ` or `SharedStructDomsJ`. -/
private theorem sat_params_iff_of_structDomsJ {env : Env md} {m : EnvModel V env}
    (hJ : JudgeSound (rulesJW (md := md)).toJudgements m)
    {nP : Nat} {e₁ e₂ : Expr md} {q₁ q₂ : List (Expr md) × Expr md}
    {ψ : LevelParam → Nat}
    {ds₁ ds₂ : List (Nat × Nat × AnnotTerm)} {b₁ b₂ : AnnotTerm}
    (hfv₁ : e₁.hasFvar = false) (hlb₁ : e₁.looseBVarsBounded 0 = true)
    (hfv₂ : e₂.hasFvar = false) (hlb₂ : e₂.looseBVarsBounded 0 = true)
    (hop₁ : openPisAtFvars nP e₁ 0 = some q₁)
    (hop₂ : openPisAtFvars nP e₂ 0 = some q₂)
    (hdoms : StructDomsJ (rulesJW (md := md)).toJudgements env 0 q₁.1 (q₂.1.map Expr.fvarTypeD) nP ∨
      SharedStructDomsJ (rulesJW (md := md)).toJudgements env q₁.1 q₂.1 nP)
    (hden₁ : denoteMeta m.acval env ψ 0 e₁ = some (mkPisAV ds₁ b₁))
    (hden₂ : denoteMeta m.acval env ψ 0 e₂ = some (mkPisAV ds₂ b₂))
    (hlen₁ : nP ≤ ds₁.length) (hlen₂ : nP ≤ ds₂.length)
    (hwd₁ : ∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV ds₁ b₁))
    (hwd₂ : ∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV ds₂ b₂)) :
    ∀ k (_hk : k ≤ nP),
      (∀ ρ : Nat → V,
        Sat V ((ds₁.take k).map (·.2.2)).reverse ρ ↔
        Sat V ((ds₂.take k).map (·.2.2)).reverse ρ) ∧
      (∀ p (hp : p < k) (ρ : Nat → V),
        Sat V ((ds₁.take p).map (·.2.2)).reverse ρ →
        interp V ρ (ds₁[p]'(by omega)).2.2 = interp V ρ (ds₂[p]'(by omega)).2.2) := by
  have hta₁ : denoteMeta m.acval env ψ 0 e₁ =
      some (mkPisAV (ds₁.take nP) (mkPisAV (ds₁.drop nP) b₁)) := by
    rw [← mkPisAV_append, List.take_append_drop]; exact hden₁
  have hta₂ : denoteMeta m.acval env ψ 0 e₂ =
      some (mkPisAV (ds₂.take nP) (mkPisAV (ds₂.drop nP) b₂)) := by
    rw [← mkPisAV_append, List.take_append_drop]; exact hden₂
  have hwd₁' : ∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV (ds₁.take nP) (mkPisAV (ds₁.drop nP) b₁)) := by
    rw [← mkPisAV_append, List.take_append_drop]; exact hwd₁
  have hwd₂' : ∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV (ds₂.take nP) (mkPisAV (ds₂.drop nP) b₂)) := by
    rw [← mkPisAV_append, List.take_append_drop]; exact hwd₂
  have hO₁ := opened_of_peel hop₁ hfv₁ hlb₁ hta₁ (by simp [Nat.min_eq_left hlen₁]) hwd₁'
  have hO₂ := opened_of_peel hop₂ hfv₂ hlb₂ hta₂ (by simp [Nat.min_eq_left hlen₂]) hwd₂'
  rcases hdoms with hdoms | hsh
  · intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => Iff.rfl, fun _ hp => nomatch hp⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihIff, ihEq⟩ := ih (by omega)
      have hstepEq : ∀ (ρ : Nat → V), Sat V ((ds₁.take k).map (·.2.2)).reverse ρ →
          interp V ρ (ds₁[k]'(by omega)).2.2 = interp V ρ (ds₂[k]'(by omega)).2.2 := by
        intro ρ hsatk
        obtain ⟨a₁, b₂ty, ha₁, hb₂ty, hde⟩ := hdoms k (by omega)
        have hb₂' : ∃ a₂, q₂.1[k]? = some a₂ ∧ a₂.fvarTypeD = b₂ty := by
          rw [List.getElem?_map] at hb₂ty
          cases hq : q₂.1[k]? with
          | none => rw [hq] at hb₂ty; exact nomatch hb₂ty
          | some a₂ => rw [hq] at hb₂ty; exact ⟨a₂, rfl, Option.some.inj hb₂ty⟩
        obtain ⟨a₂, ha₂, rfl⟩ := hb₂'
        obtain ⟨_, hW₁, hB₁, hL₁, hleaves₁⟩ := hO₁.var k a₁ ha₁
        obtain ⟨_, hW₂, hB₂, hL₂, hleaves₂⟩ := hO₂.var k a₂ ha₂
        have hC₁ := hO₁.ctx (show k ≤ nP by omega) hW₁ hleaves₁
        have hC₂0 := hO₂.ctx (show k ≤ nP by omega) hW₂ hleaves₂
        have hdrop₁ : (((ds₁.take nP).map (·.2.2)).reverse).drop (nP - k) =
            ((ds₁.take k).map (·.2.2)).reverse := by
          rw [List.drop_reverse, List.length_map, List.length_take, Nat.min_eq_left hlen₁,
            ← List.map_take, List.take_take, show min (nP - (nP - k)) nP = k by omega]
        have hdrop₂ : (((ds₂.take nP).map (·.2.2)).reverse).drop (nP - k) =
            ((ds₂.take k).map (·.2.2)).reverse := by
          rw [List.drop_reverse, List.length_map, List.length_take, Nat.min_eq_left hlen₂,
            ← List.map_take, List.take_take, show min (nP - (nP - k)) nP = k by omega]
        rw [hdrop₁] at hC₁
        rw [hdrop₂] at hC₂0
        have hC₂ : CtxOk m ψ k ((ds₁.take k).map (·.2.2)).reverse a₂.fvarTypeD := by
          refine ⟨by simp [Nat.min_eq_left (show k ≤ ds₁.length by omega)], fun l hl => ?_⟩
          obtain ⟨hl1, hfb, tya, Aa₂, htya, hget₂, hint₂, hwdl⟩ := hC₂0.2 l hl
          have hget₂' : Aa₂ = (ds₂[l.1]'(by omega)).2.2 := by
            rw [List.getElem?_reverse (by simp [Nat.min_eq_left (show k ≤ ds₂.length by omega)]; omega),
              List.length_map, List.length_take, Nat.min_eq_left (show k ≤ ds₂.length by omega),
              List.getElem?_map, List.getElem?_take_of_lt (by omega),
              show k - 1 - (k - 1 - l.1) = l.1 by omega,
              List.getElem?_eq_getElem (by omega)] at hget₂
            exact (Option.some.inj hget₂).symm
          have hget₁ : ((ds₁.take k).map (·.2.2)).reverse[k - 1 - l.1]? =
              some (ds₁[l.1]'(by omega)).2.2 := by
            rw [List.getElem?_reverse (by simp [Nat.min_eq_left (show k ≤ ds₁.length by omega)]; omega),
              List.length_map, List.length_take, Nat.min_eq_left (show k ≤ ds₁.length by omega),
              List.getElem?_map, List.getElem?_take_of_lt (by omega),
              show k - 1 - (k - 1 - l.1) = l.1 by omega,
              List.getElem?_eq_getElem (by omega)]
            rfl
          refine ⟨hl1, hfb, tya, (ds₁[l.1]'(by omega)).2.2, htya, hget₁, fun σ hsatσ => ?_,
            fun σ hsatσ => hwdl σ ((ihIff σ).mp hsatσ)⟩
          rw [hint₂ σ ((ihIff σ).mp hsatσ), hget₂']
          have hsatDrop : Sat V ((ds₁.take l.1).map (·.2.2)).reverse
              (fun j => σ (j + (k - 1 - l.1) + 1)) := by
            have hsd := Sat_drop hsatσ (k - 1 - l.1 + 1)
            have hdropL : ((ds₁.take k).map (·.2.2)).reverse.drop (k - 1 - l.1 + 1) =
                ((ds₁.take l.1).map (·.2.2)).reverse := by
              rw [List.drop_reverse, List.length_map, List.length_take,
                Nat.min_eq_left (show k ≤ ds₁.length by omega), ← List.map_take, List.take_take,
                show min (k - (k - 1 - l.1 + 1)) k = l.1 by omega]
            rw [hdropL] at hsd
            simpa [Nat.add_assoc] using hsd
          exact (ihEq l.1 hl1 _ hsatDrop).symm
        have hread₁ := hO₁.doms k a₁ ha₁
        have hread₂ := hO₂.doms k a₂ ha₂
        have hgetD₁ : (((ds₁.take nP).map (·.2.2)).reverse).getD (nP - 1 - k) default =
            (ds₁[k]'(by omega)).2.2 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_reverse (by simp [Nat.min_eq_left hlen₁]; omega),
            List.length_map, List.length_take, Nat.min_eq_left hlen₁,
            List.getElem?_map, List.getElem?_take_of_lt (by omega),
            show nP - 1 - (nP - 1 - k) = k by omega,
            List.getElem?_eq_getElem (by omega)]
          rfl
        have hgetD₂ : (((ds₂.take nP).map (·.2.2)).reverse).getD (nP - 1 - k) default =
            (ds₂[k]'(by omega)).2.2 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_reverse (by simp [Nat.min_eq_left hlen₂]; omega),
            List.length_map, List.length_take, Nat.min_eq_left hlen₂,
            List.getElem?_map, List.getElem?_take_of_lt (by omega),
            show nP - 1 - (nP - 1 - k) = k by omega,
            List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hgetD₁] at hread₁
        rw [hgetD₂] at hread₂
        have hok₁ : ∀ σ : Nat → V, Sat V ((ds₁.take k).map (·.2.2)).reverse σ →
            WellDenotedV V σ (ds₁[k]'(by omega)).2.2 := fun σ hσ => by
          have h := hO₁.okΓ k (by omega) σ (by rwa [hdrop₁])
          rwa [hgetD₁] at h
        have hok₂ : ∀ σ : Nat → V, Sat V ((ds₁.take k).map (·.2.2)).reverse σ →
            WellDenotedV V σ (ds₂[k]'(by omega)).2.2 := fun σ hσ => by
          have h := hO₂.okΓ k (by omega) σ (by rw [hdrop₂]; exact (ihIff σ).mp hσ)
          rwa [hgetD₂] at h
        rw [Nat.zero_add] at hde
        exact defEqRowJ hJ hde hW₁ hB₁ hL₁ hW₂ hB₂ hL₂ hC₁ hC₂ hread₁ hread₂ hok₁ hok₂ ρ hsatk
      refine ⟨fun ρ => ?_, fun p hp ρ hsatp => ?_⟩
      · have htake₁ : ((ds₁.take (k + 1)).map (·.2.2)).reverse =
            (ds₁[k]'(by omega)).2.2 :: ((ds₁.take k).map (·.2.2)).reverse := by
          rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
        have htake₂ : ((ds₂.take (k + 1)).map (·.2.2)).reverse =
            (ds₂[k]'(by omega)).2.2 :: ((ds₂.take k).map (·.2.2)).reverse := by
          rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
        rw [htake₁, htake₂]
        constructor
        · intro hsat
          have htl := Sat_tail hsat
          have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) (ds₁[k]'(by omega)).2.2 := by
            have := hsat 0 _ rfl; simpa using this
          have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
          have h' := Sat_cons V ((ihIff _).mp htl) (by rw [← hstepEq _ htl]; exact h0)
          rwa [hcons] at h'
        · intro hsat
          have htl2 := Sat_tail hsat
          have htl1 := (ihIff _).mpr htl2
          have h0 : ρ 0 ∈ˢ interp V (fun j => ρ (j + 1)) (ds₂[k]'(by omega)).2.2 := by
            have := hsat 0 _ rfl; simpa using this
          have hcons : cons (ρ 0) (fun j => ρ (j + 1)) = ρ := by funext i; cases i <;> rfl
          have h' := Sat_cons V htl1 (by rw [hstepEq _ htl1]; exact h0)
          rwa [hcons] at h'
      · by_cases hlt : p < k
        · exact ihEq p hlt ρ hsatp
        · have hpEq : p = k := by omega
          subst hpEq
          exact hstepEq ρ hsatp
  · have hpf := paramFramesShared hJ hO₂ (nF := 0) (by simpa only [Nat.add_zero] using hO₁) hsh
    intro k hk
    have hdrop₁ : ∀ j, j ≤ nP → (((ds₁.take nP).map (·.2.2)).reverse).drop (nP - j) =
        ((ds₁.take j).map (·.2.2)).reverse := fun j hj => by
      rw [List.drop_reverse, List.length_map, List.length_take, Nat.min_eq_left hlen₁,
        ← List.map_take, List.take_take, show min (nP - (nP - j)) nP = j by omega]
    have hdrop₂ : ∀ j, j ≤ nP → (((ds₂.take nP).map (·.2.2)).reverse).drop (nP - j) =
        ((ds₂.take j).map (·.2.2)).reverse := fun j hj => by
      rw [List.drop_reverse, List.length_map, List.length_take, Nat.min_eq_left hlen₂,
        ← List.map_take, List.take_take, show min (nP - (nP - j)) nP = j by omega]
    refine ⟨fun ρ => ?_, fun p hp ρ hsatp => ?_⟩
    · have h1 := (hpf k hk).1 ρ
      simp only [Nat.add_zero] at h1
      rwa [hdrop₁ k hk, hdrop₂ k hk] at h1
    · have hpN : p < nP := by omega
      have h1 := (hpf p (by omega)).2 hpN ρ
      simp only [Nat.add_zero] at h1
      rw [hdrop₁ p (by omega)] at h1
      have hgetD₁ : (((ds₁.take nP).map (·.2.2)).reverse).getD (nP - 1 - p) default =
          (ds₁[p]'(by omega)).2.2 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_reverse (by simp [Nat.min_eq_left hlen₁]; omega),
          List.length_map, List.length_take, Nat.min_eq_left hlen₁,
          List.getElem?_map, show nP - 1 - (nP - 1 - p) = p by omega,
          List.getElem?_take_of_lt hpN, List.getElem?_eq_getElem (by omega)]
        rfl
      have hgetD₂ : (((ds₂.take nP).map (·.2.2)).reverse).getD (nP - 1 - p) default =
          (ds₂[p]'(by omega)).2.2 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_reverse (by simp [Nat.min_eq_left hlen₂]; omega),
          List.length_map, List.length_take, Nat.min_eq_left hlen₂,
          List.getElem?_map, show nP - 1 - (nP - 1 - p) = p by omega,
          List.getElem?_take_of_lt hpN, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hgetD₁, hgetD₂] at h1
      exact h1 hsatp

end PiSetInv

/-! ### Former reading bundle at `env` -/

section FormerData

variable {V : Type w} [SetTheory V] {μ : CheckMode}

private theorem openPisAtFvars_sort_res :
    ∀ {k d : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {s : Level}
      {fvs : List (Expr md)} {r : Expr md},
      e.stripPis k = some (bs, .sort s) →
      openPisAtFvars k e d = some (fvs, r) →
      r = .sort s
  | 0, _, e, _, _, _, _, hst, hop => by
    cases e <;> simp [Expr.stripPis] at hst
    obtain ⟨rfl, rfl⟩ := hst
    simp [openPisAtFvars] at hop
    exact hop.2.symm
  | k + 1, d, .forallE dom body _, _, s, fvs, r, hst, hop => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs0, r0⟩, hb, heq⟩ := hst
    cases heq
    simp only [openPisAtFvars] at hop
    split at hop
    · next fvs' r' hop' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨_, rfl⟩ := hop
      obtain ⟨bs1, hb1⟩ := stripPis_instantiate1 (a := .fvar d dom) (k := 0) hb
      exact openPisAtFvars_sort_res hb1 hop'
    · exact nomatch hop
  | _ + 1, _, .bvar _, _, _, _, _, hst, _ | _ + 1, _, .fvar _ _, _, _, _, _, hst, _
  | _ + 1, _, .sort _, _, _, _, _, hst, _ | _ + 1, _, .const _ _, _, _, _, _, hst, _
  | _ + 1, _, .app _ _, _, _, _, _, hst, _ | _ + 1, _, .lam _ _ _, _, _, _, _, hst, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, hst, _ | _ + 1, _, .lit _, _, _, _, _, hst, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, hst, _ => by simp [Expr.stripPis] at hst

private theorem openPisAtFvars_of_stripPis_sort :
    ∀ {k d : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {s : Level},
      e.stripPis k = some (bs, .sort s) →
      ∃ fvs, openPisAtFvars k e d = some (fvs, .sort s)
  | 0, _, e, _, _, hst => by
    cases e <;> simp [Expr.stripPis] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact ⟨[], by simp [openPisAtFvars]⟩
  | k + 1, d, .forallE dom body _, _, s, hst => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs0, r0⟩, hb, heq⟩ := hst
    cases heq
    obtain ⟨bs1, hb1⟩ := stripPis_instantiate1 (a := .fvar d dom) (k := 0) hb
    obtain ⟨fvs', hop'⟩ := openPisAtFvars_of_stripPis_sort (d := d + 1) hb1
    exact ⟨.fvar d dom :: fvs', by simp [openPisAtFvars, hop']⟩
  | _ + 1, _, .bvar _, _, _, hst | _ + 1, _, .fvar _ _, _, _, hst
  | _ + 1, _, .sort _, _, _, hst | _ + 1, _, .const _ _, _, _, hst
  | _ + 1, _, .app _ _, _, _, hst | _ + 1, _, .lam _ _ _, _, _, hst
  | _ + 1, _, .letE _ _ _ _, _, _, hst | _ + 1, _, .lit _, _, _, hst
  | _ + 1, _, .proj _ _ _, _, _, hst => by simp [Expr.stripPis] at hst

private theorem bvarsBelow_of_liftN_one :
    ∀ (t : Term) (k : Nat), t.liftN 1 k = t → Term.bvarsBelow k t
  | .bvar i, k, h => by
    simp only [Term.liftN] at h
    split at h
    · next hlt => exact hlt
    · simp only [Term.bvar.injEq] at h; omega
  | .sort _, _, _ | .const _ _, _, _ | .prf, _, _ => trivial
  | .app f a, k, h => by
    simp only [Term.liftN, Term.app.injEq] at h
    exact ⟨bvarsBelow_of_liftN_one f k h.1, bvarsBelow_of_liftN_one a k h.2⟩
  | .lam A b, k, h => by
    simp only [Term.liftN, Term.lam.injEq] at h
    exact ⟨bvarsBelow_of_liftN_one A k h.1, bvarsBelow_of_liftN_one b (k + 1) h.2⟩
  | .pi A B, k, h => by
    simp only [Term.liftN, Term.pi.injEq] at h
    exact ⟨bvarsBelow_of_liftN_one A k h.1, bvarsBelow_of_liftN_one B (k + 1) h.2⟩
  | .eqE a b, k, h => by
    simp only [Term.liftN, Term.eqE.injEq] at h
    exact ⟨bvarsBelow_of_liftN_one a k h.1, bvarsBelow_of_liftN_one b k h.2⟩
  | .fst e, k, h => by
    simp only [Term.liftN, Term.fst.injEq] at h
    exact bvarsBelow_of_liftN_one e k h
  | .snd e, k, h => by
    simp only [Term.liftN, Term.snd.injEq] at h
    exact bvarsBelow_of_liftN_one e k h
  | .chain g e, k, h => by
    simp only [Term.liftN, Term.chain.injEq] at h
    exact ⟨fun m => bvarsBelow_of_liftN_one (g m) k (congrFun h.1 m),
      bvarsBelow_of_liftN_one e k h.2⟩
  | .bgraph m f, k, h => by
    simp only [Term.liftN, Term.bgraph.injEq] at h
    exact bvarsBelow_of_liftN_one f k h.2

private theorem domsBelow_of_mkPisAV_below :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {k : Nat},
      Term.bvarsBelow k (mkPisAV ab B).erase → DomsBelow k ab
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, domsBelow_of_mkPisAV_below h.2⟩

/-- Bundled readings of all `k` member formers at `env` (strictly evaluated at
`restrictLP spec.lps ψ` so every leaf automatically satisfies `hAparams`). -/
private structure FormerBundle {env : Env md} (u : EnvModelU V μ env)
    (spec : UniformBlockSpec md) (w : UniformBlockWitness md) where
  wSort : (LevelParam → Nat) → Nat
  abSyn : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)
  taMem : Nat → (LevelParam → Nat) → AnnotTerm
  abMem : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)
  wSort_eq : ∀ ψ, wSort ψ = Level.eval (restrictLP spec.lps ψ) spec.resSort
  abSyn_restrict : ∀ m ψ, abSyn m (restrictLP spec.lps ψ) = abSyn m ψ
  taMem_restrict : ∀ m ψ, taMem m (restrictLP spec.lps ψ) = taMem m ψ
  abMem_restrict : ∀ m ψ, abMem m (restrictLP spec.lps ψ) = abMem m ψ
  syn_reads : ∀ m, m < spec.members.length → ∀ (ψ : LevelParam → Nat),
    ∃ mem synTy, spec.members[m]? = some mem ∧ w.memberSynTys[m]? = some synTy ∧
      denoteMeta u.mp.base2.acval env ψ 0 synTy = some (mkPisAV (abSyn m ψ) (.sort (wSort ψ))) ∧
      (abSyn m ψ).length = spec.nP + mem.nIdx ∧
      (∀ d ∈ abSyn m ψ, d.2.1 ≠ 0) ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV (abSyn m ψ) (.sort (wSort ψ)))) ∧
      DomsBelow 0 (abSyn m ψ) ∧
      synTy.hasFvar = false ∧ synTy.looseBVarsBounded 0 = true ∧
      synTy.allLevelParamsDefined spec.lps = true ∧ synTy.constsResolve env = true
  mem_reads : ∀ m, m < spec.members.length → ∀ (ψ : LevelParam → Nat),
    ∃ mem, spec.members[m]? = some mem ∧
      denoteMeta u.mp.base2.acval env ψ 0 mem.cv.type = some (taMem m ψ) ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ (taMem m ψ)) ∧
      (∀ ρ : Nat → V, interp V ρ (taMem m ψ) = interp V ρ (mkPisAV (abMem m ψ) (.sort (wSort ψ)))) ∧
      (abMem m ψ).length = spec.nP + mem.nIdx ∧
      (∀ d ∈ abMem m ψ, d.2.1 ≠ 0) ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV (abMem m ψ) (.sort (wSort ψ)))) ∧
      DomsBelow 0 (abMem m ψ) ∧
      (∀ k bs s, mem.cv.type.stripPis k = some (bs, .sort s) →
        taMem m ψ = mkPisAV (abMem m ψ) (.sort (wSort ψ))) ∧
      (∀ ρ : Nat → V, interp V ρ (mkPisAV (abMem m ψ) (.sort (wSort ψ))) =
        interp V ρ (mkPisAV (abSyn m ψ) (.sort (wSort ψ))))
  params_agree : ∀ m, m < spec.members.length → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
    Sat V (((abSyn 0 ψ).take spec.nP).map (·.2.2)).reverse ρ ↔
    Sat V (((abSyn m ψ).take spec.nP).map (·.2.2)).reverse ρ
  mem_params_agree : ∀ m, m < spec.members.length → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V),
    Sat V (((abMem m ψ).take spec.nP).map (·.2.2)).reverse ρ ↔
    Sat V (((abSyn m ψ).take spec.nP).map (·.2.2)).reverse ρ

/-- Extract `FormerBundle` from `UniformBlockProof.formers_ok` and `formers_agree`. -/
private noncomputable def extractFormerBundle {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w) :
    FormerBundle u spec w := by
  have hJ : JudgeSound (rulesJW (md := md)).toJudgements u.mp.base2 :=
    judgeSound_rulesJ_of u.mp
  -- Per-member extraction at any `ψ`
  have hPerMem : ∀ m (hm : m < spec.members.length) (ψ : LevelParam → Nat),
      ∃ (mem : UniformMemberSpec md) (synTy : Expr md)
        (abS : List (Nat × Nat × AnnotTerm)) (taM : AnnotTerm) (abM : List (Nat × Nat × AnnotTerm)),
        spec.members[m]? = some mem ∧ w.memberSynTys[m]? = some synTy ∧
        denoteMeta u.mp.base2.acval env ψ 0 synTy =
          some (mkPisAV abS (.sort (Level.eval ψ spec.resSort))) ∧
        abS.length = spec.nP + mem.nIdx ∧
        (∀ d ∈ abS, d.2.1 ≠ 0) ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV abS (.sort (Level.eval ψ spec.resSort)))) ∧
        DomsBelow 0 abS ∧
        synTy.hasFvar = false ∧ synTy.looseBVarsBounded 0 = true ∧
        synTy.allLevelParamsDefined spec.lps = true ∧ synTy.constsResolve env = true ∧
        denoteMeta u.mp.base2.acval env ψ 0 mem.cv.type = some taM ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ taM) ∧
        (∀ ρ : Nat → V, interp V ρ taM = interp V ρ (mkPisAV abM (.sort (Level.eval ψ spec.resSort)))) ∧
        abM.length = spec.nP + mem.nIdx ∧
        (∀ d ∈ abM, d.2.1 ≠ 0) ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV abM (.sort (Level.eval ψ spec.resSort)))) ∧
        DomsBelow 0 abM ∧
        (∀ k bs s, mem.cv.type.stripPis k = some (bs, .sort s) →
          taM = mkPisAV abM (.sort (Level.eval ψ spec.resSort))) ∧
        (∀ ρ : Nat → V, interp V ρ (mkPisAV abM (.sort (Level.eval ψ spec.resSort))) =
          interp V ρ (mkPisAV abS (.sort (Level.eval ψ spec.resSort)))) := by
    intro m hm ψ
    obtain ⟨mem, synTy, _, bsS, sS, tqS, hmEq, hsynEq, _, hrunM, hsynDisj, hstripS, hsEq, hopTq, _, _⟩ :=
      h.formers_ok m hm
    have hlpsM : mem.cv.levelParams = spec.lps := h.member_lps mem (List.mem_of_getElem? hmEq)
    obtain ⟨_, _, _, _, hlbM0, hfvM0, hannM, hlpsDefM, hresM, stM, vM, hinfM, hsortM⟩ := hrunM
    obtain ⟨hfvM, hlbM⟩ := (judgeFrames_rulesJ env).annot_syntax hannM hfvM0 hlbM0
    have hwsM : Expr.WScoped 0 mem.cv.type := Expr.WScoped.of_not_hasFvar hfvM
    have hLM : Expr.LeavesBounded mem.cv.type := Expr.LeavesBounded.of_not_hasFvar hfvM
    obtain ⟨taM, htaM⟩ := hJ.accepted ψ hinfM hwsM hlbM hLM
    obtain ⟨_, _, hokM0, _, _⟩ := inferRowJ hJ hinfM hwsM hlbM hLM
      (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvM)) htaM
    have hwdM : ∀ ρ : Nat → V, WellDenotedV V ρ taM := fun ρ => hokM0 ρ (Sat_nil V ρ)
    -- Obtain `ConstantValRunJ` for `synTy` + `interp` equality with `taM`
    have hsynInfo :
        synTy.hasFvar = false ∧ synTy.looseBVarsBounded 0 = true ∧
        synTy.allLevelParamsDefined spec.lps = true ∧ synTy.constsResolve env = true ∧
        ∃ (stS : Expr md) (vS : Level) (taS : AnnotTerm),
          (rulesJW (md := md)).infer env 0 synTy stS ∧
          (rulesJW (md := md)).sort env 0 stS vS ∧
          denoteMeta u.mp.base2.acval env ψ 0 synTy = some taS ∧
          (∀ ρ : Nat → V, WellDenotedV V ρ taS) ∧
          (∀ ρ : Nat → V, interp V ρ taM = interp V ρ taS) := by
      rcases hsynDisj with heq | ⟨_, _, synRaw, hrunS, hde⟩
      · subst heq
        exact ⟨hfvM, hlbM, hlpsM ▸ hlpsDefM, hresM, stM, vM, taM, hinfM, hsortM, htaM, hwdM,
          fun _ => rfl⟩
      · obtain ⟨_, _, _, _, hlbS0, hfvS0, hannS, hlpsDefS, hresS, stS, vS, hinfS, hsortS⟩ := hrunS
        obtain ⟨hfvS, hlbS⟩ := (judgeFrames_rulesJ env).annot_syntax hannS hfvS0 hlbS0
        have hwsS : Expr.WScoped 0 synTy := Expr.WScoped.of_not_hasFvar hfvS
        have hLS : Expr.LeavesBounded synTy := Expr.LeavesBounded.of_not_hasFvar hfvS
        obtain ⟨taS, htaS⟩ := hJ.accepted ψ hinfS hwsS hlbS hLS
        obtain ⟨_, _, hokS0, _, _⟩ := inferRowJ hJ hinfS hwsS hlbS hLS
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvS)) htaS
        have hwdS : ∀ ρ : Nat → V, WellDenotedV V ρ taS := fun ρ => hokS0 ρ (Sat_nil V ρ)
        have hEqInt := defEqRowJ hJ hde hwsM hlbM hLM hwsS hlbS hLS
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvM))
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvS))
          htaM htaS (fun ρ _ => hwdM ρ) (fun ρ _ => hwdS ρ)
        exact ⟨hfvS, hlbS, hlpsM ▸ hlpsDefS, hresS, stS, vS, taS, hinfS, hsortS, htaS, hwdS,
          fun ρ => hEqInt ρ (Sat_nil V ρ)⟩
    obtain ⟨hfvS, hlbS, hlpsDefS, hresS, stS, vS, taS, hinfS, hsortS, htaS, hwdS, hEqMS⟩ := hsynInfo
    obtain ⟨abS, bS, hstS, hbodyS, hlenAbS, _⟩ := denoteMeta_openPis (spec.nP + mem.nIdx) hopTq htaS
    obtain ⟨heqTaS, _⟩ := stripPisAV_eq_mkPis hstS
    have htq2 : tqS.2 = .sort sS := openPisAtFvars_sort_res hstripS hopTq
    rw [htq2, denoteMeta_sort, Option.some.injEq] at hbodyS
    subst hbodyS
    rw [hsEq ψ] at heqTaS hstS
    rw [heqTaS] at htaS hwdS hEqMS hstS
    have hbitsS : ∀ d ∈ abS, d.2.1 ≠ 0 := by
      obtain ⟨tbS, vbS, hinfB, hsortB, _, hpiB⟩ := piBitsJ judgeInv_rulesJ (spec.nP + mem.nIdx) hopTq hinfS hsortS
      rw [htq2] at hinfB
      have htbSort : tbS = .sort (.succ sS) := by cases hinfB; rfl
      rw [htbSort] at hsortB
      have hvbEq := judgeInv_rulesJ.sort_sort hsortB
      intro d hd h0
      have hiffB := stripPisAV_bits (spec.nP + mem.nIdx) (hpiB ψ) htaS hstS d hd
      rw [hvbEq] at hiffB
      have hsucc0 := hiffB.mp h0
      simp [Level.eval] at hsucc0
    have hdomsS : DomsBelow 0 abS := by
      have hcl := denoteMeta_closed u.mp.base2.acval_erase u.mp.base2.cval_closed hfvS hlbS htaS 1 0
      have her := congrArg AnnotTerm.erase hcl
      rw [AnnotTerm.erase_liftN] at her
      exact domsBelow_of_mkPisAV_below (bvarsBelow_of_liftN_one _ 0 her)
    -- Split on whether `mem.cv.type` itself syntactically strips to `.sort _`
    by_cases hstM : ∃ k₀ bs₀ s₀, mem.cv.type.stripPis k₀ = some (bs₀, .sort s₀)
    · obtain ⟨k₀, bs₀, s₀, hstripM0⟩ := hstM
      have ⟨hkEq, hs₀Eq⟩ : k₀ = spec.nP + mem.nIdx ∧ ∀ φ, Level.eval φ s₀ = Level.eval φ sS := by
        rcases hsynDisj with heq | ⟨_, hsortGuard, _, _, _⟩
        · subst heq
          obtain ⟨rfl, rfl⟩ := stripPis_sort_unique hstripM0 hstripS
          exact ⟨rfl, fun _ => rfl⟩
        · have hpb : mem.cv.type.piBinders = (bs₀, .sort s₀) := by
            have h1 := piBinders_eq_stripPis mem.cv.type
            have go : ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {s : Level},
                e.stripPis n = some (bs, .sort s) → e.piBinders = (bs, .sort s) := by
              intro n
              induction n with
              | zero =>
                intro e bs s hst
                cases e <;> simp [Expr.stripPis] at hst
                obtain ⟨rfl, rfl⟩ := hst; rfl
              | succ n ih =>
                intro e bs s hst
                cases e with
                | forallE dom body bm =>
                  simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
                  obtain ⟨⟨bs', r⟩, hb, heq'⟩ := hst
                  cases heq'
                  simp only [Expr.piBinders, ih hb]
                | _ => simp [Expr.stripPis] at hst
            exact go hstripM0
          have hpb2 : mem.cv.type.piBinders.2 = .sort s₀ := by rw [hpb]
          obtain ⟨hlenPb, hs₀Res⟩ := hsortGuard s₀ hpb2
          have hlenBs : bs₀.length = k₀ := by
            have go : ∀ {n : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {r : Expr md},
                e.stripPis n = some (bs, r) → bs.length = n := by
              intro n
              induction n with
              | zero =>
                intro e bs r hst
                simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
                rw [← hst.1]; rfl
              | succ n ih =>
                intro e bs r hst
                cases e with
                | forallE _ body _ =>
                  simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
                  obtain ⟨⟨bs', r'⟩, hb, heq'⟩ := hst
                  cases heq'
                  simp [ih hb]
                | _ => simp [Expr.stripPis] at hst
            exact go hstripM0
          have hlen1 : mem.cv.type.piBinders.1.length = k₀ := by rw [hpb]; exact hlenBs
          exact ⟨hlen1.symm.trans hlenPb, fun φ => (hs₀Res φ).trans (hsEq φ).symm⟩
      subst hkEq
      obtain ⟨fvsM, hopM⟩ := openPisAtFvars_of_stripPis_sort (d := 0) hstripM0
      obtain ⟨abM, bM, hstM', hbodyM, hlenAbM, _⟩ := denoteMeta_openPis (spec.nP + mem.nIdx) hopM htaM
      obtain ⟨heqTaM, _⟩ := stripPisAV_eq_mkPis hstM'
      rw [denoteMeta_sort, Option.some.injEq] at hbodyM
      subst hbodyM
      rw [hs₀Eq ψ, hsEq ψ] at heqTaM hstM'
      rw [heqTaM] at htaM hwdM hEqMS hstM'
      have hbitsM : ∀ d ∈ abM, d.2.1 ≠ 0 := by
        obtain ⟨tbM, vbM, hinfB, hsortB, _, hpiB⟩ := piBitsJ judgeInv_rulesJ (spec.nP + mem.nIdx) hopM hinfM hsortM
        have htbSort : tbM = .sort (.succ s₀) := by cases hinfB; rfl
        rw [htbSort] at hsortB
        have hvbEq := judgeInv_rulesJ.sort_sort hsortB
        intro d hd h0
        have hiffB := stripPisAV_bits (spec.nP + mem.nIdx) (hpiB ψ) htaM hstM' d hd
        rw [hvbEq] at hiffB
        have hsucc0 := hiffB.mp h0
        simp [Level.eval] at hsucc0
      have hdomsM : DomsBelow 0 abM := by
        have hcl := denoteMeta_closed u.mp.base2.acval_erase u.mp.base2.cval_closed hfvM hlbM htaM 1 0
        have her := congrArg AnnotTerm.erase hcl
        rw [AnnotTerm.erase_liftN] at her
        exact domsBelow_of_mkPisAV_below (bvarsBelow_of_liftN_one _ 0 her)
      exact ⟨mem, synTy, abS, mkPisAV abM (.sort (Level.eval ψ spec.resSort)), abM, hmEq, hsynEq,
        htaS, hlenAbS, hbitsS, hwdS, hdomsS, hfvS, hlbS, hlpsDefS, hresS,
        htaM, hwdM, fun _ => rfl, hlenAbM, hbitsM, hwdM, hdomsM, fun _ _ _ _ => rfl, hEqMS⟩
    · exact ⟨mem, synTy, abS, taM, abS, hmEq, hsynEq,
        htaS, hlenAbS, hbitsS, hwdS, hdomsS, hfvS, hlbS, hlpsDefS, hresS,
        htaM, hwdM, hEqMS, hlenAbS, hbitsS, hwdS, hdomsS,
        fun k bs s hst => absurd ⟨k, bs, s, hst⟩ hstM, fun _ => rfl⟩
  -- Define bundle fields evaluated strictly at `restrictLP spec.lps ψ`
  let abSynFn : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm) := fun m ψ =>
    if hm : m < spec.members.length then
      (Classical.choose (Classical.choose_spec (Classical.choose_spec
        (hPerMem m hm (restrictLP spec.lps ψ)))))
    else []
  let taMemFn : Nat → (LevelParam → Nat) → AnnotTerm := fun m ψ =>
    if hm : m < spec.members.length then
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hPerMem m hm (restrictLP spec.lps ψ))))))
    else default
  let abMemFn : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm) := fun m ψ =>
    if hm : m < spec.members.length then
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hPerMem m hm (restrictLP spec.lps ψ)))))))
    else []
  have hrestrict_idem : ∀ ψ : LevelParam → Nat,
      restrictLP spec.lps (restrictLP spec.lps ψ) = restrictLP spec.lps ψ := fun ψ =>
    restrictLP_eq fun p hp => restrictLP_mem ψ hp
  have hSpec : ∀ m (hm : m < spec.members.length) (ψ : LevelParam → Nat),
      ∃ mem synTy, spec.members[m]? = some mem ∧ w.memberSynTys[m]? = some synTy ∧
        denoteMeta u.mp.base2.acval env ψ 0 synTy =
          some (mkPisAV (abSynFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort))) ∧
        (abSynFn m ψ).length = spec.nP + mem.nIdx ∧
        (∀ d ∈ abSynFn m ψ, d.2.1 ≠ 0) ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ
          (mkPisAV (abSynFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort)))) ∧
        DomsBelow 0 (abSynFn m ψ) ∧
        synTy.hasFvar = false ∧ synTy.looseBVarsBounded 0 = true ∧
        synTy.allLevelParamsDefined spec.lps = true ∧ synTy.constsResolve env = true ∧
        denoteMeta u.mp.base2.acval env ψ 0 mem.cv.type = some (taMemFn m ψ) ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ (taMemFn m ψ)) ∧
        (∀ ρ : Nat → V, interp V ρ (taMemFn m ψ) =
          interp V ρ (mkPisAV (abMemFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort)))) ∧
        (abMemFn m ψ).length = spec.nP + mem.nIdx ∧
        (∀ d ∈ abMemFn m ψ, d.2.1 ≠ 0) ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ
          (mkPisAV (abMemFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort)))) ∧
        DomsBelow 0 (abMemFn m ψ) ∧
        (∀ k bs s, mem.cv.type.stripPis k = some (bs, .sort s) →
          taMemFn m ψ = mkPisAV (abMemFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort))) ∧
        (∀ ρ : Nat → V, interp V ρ (mkPisAV (abMemFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort))) =
          interp V ρ (mkPisAV (abSynFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort)))) := by
    intro m hm ψ
    have h0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hPerMem m hm (restrictLP spec.lps ψ))))))
    obtain ⟨hmEq, hsynEq, hdenS, hlenS, hbitsS, hwdS, hdomsS, hfvS, hlbS, hlpsDefS, hresS,
      hdenM, hwdM, hEqM, hlenM, hbitsM, hwdM2, hdomsM, hsynEqM, hEqMS⟩ := h0
    have hlpsDefM : (Classical.choose (hPerMem m hm (restrictLP spec.lps ψ))).cv.type.allLevelParamsDefined
        spec.lps = true := by
      obtain ⟨mem', _, _, _, _, _, hm', _, _, hrun', _⟩ := h.formers_ok m hm
      have heqM : mem' = Classical.choose (hPerMem m hm (restrictLP spec.lps ψ)) :=
        Option.some.inj (hm'.symm.trans hmEq)
      rw [← heqM, ← h.member_lps mem' (List.mem_of_getElem? hm')]
      exact hrun'.2.2.2.2.2.2.2.1
    have hdenS' : denoteMeta u.mp.base2.acval env ψ 0
        (Classical.choose (Classical.choose_spec (hPerMem m hm (restrictLP spec.lps ψ)))) =
        some (mkPisAV (abSynFn m ψ) (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort))) := by
      rw [← denoteMeta_restrictLP u.mp.base2 ψ 0 hlpsDefS]
      simpa only [abSynFn, dif_pos hm] using hdenS
    have hdenM' : denoteMeta u.mp.base2.acval env ψ 0
        (Classical.choose (hPerMem m hm (restrictLP spec.lps ψ))).cv.type = some (taMemFn m ψ) := by
      rw [← denoteMeta_restrictLP u.mp.base2 ψ 0 hlpsDefM]
      simpa only [taMemFn, dif_pos hm] using hdenM
    refine ⟨_, _, hmEq, hsynEq, hdenS', ?_, ?_, ?_, ?_, hfvS, hlbS, hlpsDefS, hresS,
      hdenM', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [abSynFn, taMemFn, abMemFn, dif_pos hm]
    · exact hlenS
    · exact hbitsS
    · exact hwdS
    · exact hdomsS
    · exact hwdM
    · exact hEqM
    · exact hlenM
    · exact hbitsM
    · exact hwdM2
    · exact hdomsM
    · exact hsynEqM
    · exact hEqMS
  refine
    { wSort := fun ψ => Level.eval (restrictLP spec.lps ψ) spec.resSort
      abSyn := abSynFn
      taMem := taMemFn
      abMem := abMemFn
      wSort_eq := fun _ => rfl
      abSyn_restrict := fun m ψ => by simp only [abSynFn, hrestrict_idem]
      taMem_restrict := fun m ψ => by simp only [taMemFn, hrestrict_idem]
      abMem_restrict := fun m ψ => by simp only [abMemFn, hrestrict_idem]
      syn_reads := fun m hm ψ => by
        obtain ⟨mem, synTy, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := hSpec m hm ψ
        exact ⟨mem, synTy, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      mem_reads := fun m hm ψ => by
        obtain ⟨mem, _, h1, _, _, _, _, _, _, _, _, _, _, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ :=
          hSpec m hm ψ
        exact ⟨mem, h1, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
      params_agree := fun m hm ψ ρ => by
        cases m with
        | zero => exact Iff.rfl
        | succ m' =>
          obtain ⟨syn0, synM, tq0, tqM, hsyn0, hsynM, hop0, hopM, _, hdoms⟩ :=
            h.formers_agree (m' + 1) (Nat.succ_pos m') hm
          obtain ⟨mem0, syn0', _, hsyn0', hden0, hlen0, _, hwd0, _, hfv0, hlb0, _, _, _⟩ :=
            hSpec 0 h.k_pos ψ
          obtain ⟨memM, synM', _, hsynM', hdenM, hlenM, _, hwdM, _, hfvM, hlbM, _, _, _⟩ :=
            hSpec (m' + 1) hm ψ
          rw [hsyn0] at hsyn0'; obtain rfl := Option.some.inj hsyn0'
          rw [hsynM] at hsynM'; obtain rfl := Option.some.inj hsynM'
          have hiff := (sat_params_iff_of_structDomsJ hJ hfvM hlbM hfv0 hlb0 hopM hop0 hdoms
            hdenM hden0 (by omega) (by omega) hwdM hwd0 spec.nP (Nat.le_refl _)).1 ρ
          exact hiff.symm
      mem_params_agree := fun m hm ψ ρ => by
        obtain ⟨mem, _, _, _, _, hlenS, hbitsS, _, _, _, _, _, _, _, _, _, hlenM, hbitsM, _, _, _, hEqMS⟩ :=
          hSpec m hm ψ
        have hsplitM : abMemFn m ψ = (abMemFn m ψ).take spec.nP ++ (abMemFn m ψ).drop spec.nP :=
          (List.take_append_drop spec.nP _).symm
        have hsplitS : abSynFn m ψ = (abSynFn m ψ).take spec.nP ++ (abSynFn m ψ).drop spec.nP :=
          (List.take_append_drop spec.nP _).symm
        have hlenTake : ((abMemFn m ψ).take spec.nP).length = ((abSynFn m ψ).take spec.nP).length := by
          simp [hlenM, hlenS]
        have hspIff : ∀ (σ : Nat → V) (as : List V),
            SpineFit σ (((abMemFn m ψ).take spec.nP).map (·.2.2)) as ↔
            SpineFit σ (((abSynFn m ψ).take spec.nP).map (·.2.2)) as := by
          intro σ as
          have hEqSplit : interp V σ
              (mkPisAV ((abMemFn m ψ).take spec.nP)
                (mkPisAV ((abMemFn m ψ).drop spec.nP)
                  (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort)))) =
              interp V σ (mkPisAV (((abSynFn m ψ).take spec.nP) ++ ((abSynFn m ψ).drop spec.nP))
                (.sort (Level.eval (restrictLP spec.lps ψ) spec.resSort))) := by
            rw [← mkPisAV_append, ← hsplitM, ← hsplitS]
            exact hEqMS σ
          have hinv := mkPisAV_eq_mkPisAV_sort_inv (V := V) (ρ := σ) hlenTake
            (by rw [← hsplitS]; exact hbitsS) hEqSplit
          exact ⟨hinv.2 as, fun hs => (hinv.1 as hs).1⟩
        have hlenEq1 : (((abMemFn m ψ).take spec.nP).map (·.2.2)).length = spec.nP := by
          simp [hlenM]
        have hlenEq2 : (((abSynFn m ψ).take spec.nP).map (·.2.2)).length = spec.nP := by
          simp [hlenS]
        have hc : consList (Ix.Kernel.Semantics.frameIdx spec.nP ρ) (shiftE spec.nP 0 ρ) = ρ :=
          consList_frameIdx spec.nP ρ
        constructor
        · intro hsat
          have hsp := spineFit_frameIdx_of_sat hsat
          rw [hlenEq1] at hsp
          have hsp2 := (hspIff _ _).mp hsp
          have hsat2 := sat_of_spineFit (Sat_nil V (shiftE spec.nP 0 ρ)) hsp2
          rw [List.append_nil, hc] at hsat2
          exact hsat2
        · intro hsat
          have hsp := spineFit_frameIdx_of_sat hsat
          rw [hlenEq2] at hsp
          have hsp1 := (hspIff _ _).mpr hsp
          have hsat1 := sat_of_spineFit (Sat_nil V (shiftE spec.nP 0 ρ)) hsp1
          rw [List.append_nil, hc] at hsat1
          exact hsat1 }

end FormerData

end FormerExtraction

/-! ## Section 3: Dummy Stage 1, `CompIdxsOk`, `Δh`/`CtxOkPrefix`, and constructor extraction -/

section DummyAndCtors

variable {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}

/-! ### `acvalWithList`, `consInfos` `denoteMeta` monotonicity, and `TeleFit` inversion -/

private theorem acvalWithList_lookup {α : Type _} (base : Key md → (LevelParam → Nat) → AnnotTerm)
    (keyOf : α → Key md) (leafOf : α → (LevelParam → Nat) → AnnotTerm) :
    ∀ (xs : List α), (xs.map keyOf).Nodup → ∀ x ∈ xs,
      acvalWithList base (xs.map fun y => (keyOf y, leafOf y)) (keyOf x) = leafOf x
  | [], _, _, hx => nomatch hx
  | a :: xs, hnd, x, hx => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, acvalWithList_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [acvalWithList_ne _ _ (fun p hp => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem hy)), acvalWith_self]
    · exact acvalWithList_lookup (acvalWith base (keyOf a) (leafOf a)) keyOf leafOf xs hnd.2 x hx'

private theorem acvalWithList_not_mem {α : Type _} (base : Key md → (LevelParam → Nat) → AnnotTerm)
    (keyOf : α → Key md) (leafOf : α → (LevelParam → Nat) → AnnotTerm)
    (xs : List α) {k : Key md} (hk : k ∉ xs.map keyOf) :
    acvalWithList base (xs.map fun y => (keyOf y, leafOf y)) k = base k :=
  acvalWithList_ne base _ fun p hp heq => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    exact hk (heq ▸ List.mem_map_of_mem hy)

private theorem constsBound_mono {env₁ env₂ : Env md}
    (h : ∀ n, (env₁.find? n).isSome = true → (env₂.find? n).isSome = true) :
    ∀ {e : Expr md}, ConstsBound env₁ e → ConstsBound env₂ e := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _; simp
  | fvar _ _ ih => intro hcb; simp only [ConstsBound] at hcb ⊢; exact ih hcb
  | const n _ => intro hcb; simp only [ConstsBound] at hcb ⊢; exact h n hcb
  | app _ _ ihf iha => intro hcb; simp only [ConstsBound] at hcb ⊢; exact ⟨ihf hcb.1, iha hcb.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro hcb; simp only [ConstsBound] at hcb ⊢; exact ⟨iht hcb.1, ihb hcb.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro hcb; simp only [ConstsBound] at hcb ⊢; exact ⟨iht hcb.1, ihv hcb.2.1, ihb hcb.2.2⟩
  | proj _ _ _ ih => intro hcb; simp only [ConstsBound] at hcb ⊢; exact ih hcb

private theorem denoteMeta_consInfos_mono {ac : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} :
    ∀ (cs : List (ConstantInfo md)) (ls : List (Key md × ((LevelParam → Nat) → AnnotTerm))),
      cs.map ConstantInfo.name = ls.map Prod.fst →
      (∀ c ∈ cs, env.find? c.name = none) →
      (cs.map ConstantInfo.name).Nodup →
      (∀ c ∈ cs, ∀ tbl, c ≠ .projInfo tbl) →
      ∀ (ψ : LevelParam → Nat) (d : Nat) {e : Expr md} {ea : AnnotTerm},
        ConstsBound env e →
        denoteMeta ac env ψ d e = some ea →
        denoteMeta (acvalWithList ac ls) (consInfos env cs) ψ d e = some ea
  | [], [], _, _, _, _, _, _, _, _, _, h => h
  | _ :: _, [], h, _, _, _, _, _, _, _, _, _ => by simp at h
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _ => by simp at h
  | c :: cs, (k, A) :: ls, hkeys, hfr, hnd, hnp, ψ, d, e, ea, hcb, hden => by
    simp only [List.map_cons, List.cons.injEq] at hkeys
    obtain ⟨hkEq, hkeysRest⟩ := hkeys
    subst hkEq
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? c.name = none := hfr c (.head _)
    have hcross0 : ConsCrossAt c e := fun tbl htbl => absurd htbl (hnp c (.head _) tbl)
    have hden1 : denoteMeta (acvalWith ac c.name A) ⟨c :: env.consts⟩ ψ d e = some ea :=
      denoteMeta_cons_mono hfr0 hcross0 ψ d hcb hden
    have hcb1 : ConstsBound ⟨c :: env.consts⟩ e :=
      constsBound_mono (fun n hn => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq => rw [heq] at hfr0; rw [hfr0] at hn; exact nomatch hn
        · exact hn) hcb
    exact denoteMeta_consInfos_mono (ac := acvalWith ac c.name A) (env := ⟨c :: env.consts⟩)
      cs ls hkeysRest
      (fun c' hc' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq => exact absurd (heq ▸ List.mem_map_of_mem hc') hnd.1
        · exact hfr c' (.tail _ hc'))
      hnd.2 (fun c' hc' => hnp c' (.tail _ hc')) ψ d hcb1 hden1

private theorem underTowerOk_of_mkPisAV_wd {m : Nat} {b T : AnnotTerm} :
    ∀ {ds : List (Nat × Nat × AnnotTerm)} {ρ : Nat → V},
      WellDenoted V ρ (mkPisAV ds T) →
      (∀ vs, SpineFit ρ (ds.map (·.2.2)) vs →
        WellDenoted V (consList vs ρ) b ∧
        interp V (consList vs ρ) b ∈ˢ interp V (consList vs ρ) T ∧
        (m = 0 → interp V (consList vs ρ) T ∈ˢ (univZero : V))) →
      UnderTowerOk m ρ b T ds
  | [], ρ, _, hb => by simpa [UnderTowerOk, consList] using hb [] trivial
  | d :: ds, ρ, hwd, hb => by
    have hpi := WellDenoted_pi V ρ d.1 d.2.1 d.2.2 (mkPisAV ds T) ▸ hwd
    refine ⟨hpi.1, fun a ha => underTowerOk_of_mkPisAV_wd (hpi.2 a ha) fun vs hsp => ?_⟩
    simpa [consList] using hb (a :: vs) ⟨ha, hsp⟩

private theorem underTowerValid_of_mkPisAV_wd {b T : AnnotTerm} :
    ∀ {ds : List (Nat × Nat × AnnotTerm)} {ρ : Nat → V},
      AnnotValid V ρ (mkPisAV ds T) →
      (∀ vs, SpineFit ρ (ds.map (·.2.2)) vs → AnnotValid V (consList vs ρ) b) →
      UnderTowerValid ρ b ds
  | [], ρ, _, hb => by simpa [UnderTowerValid, consList] using hb [] trivial
  | d :: ds, ρ, hav, hb => by
    have hpi := AnnotValid_pi V ρ d.1 d.2.1 d.2.2 (mkPisAV ds T) ▸ hav
    refine ⟨hpi.1, fun a ha => underTowerValid_of_mkPisAV_wd (hpi.2.1 a ha) fun vs hsp => ?_⟩
    simpa [consList] using hb (a :: vs) ⟨ha, hsp⟩

/-- Inversion of `TeleFit` against any term interpreting equal to a nonzero-bit `mkPisAV ab (.sort w)`:
even for alias formers, `TeleFit` forces the arguments to fit `ab.map (·.2.2)`. -/
private theorem spineFit_of_teleFit_eq_mkPisAV_sort {w : Nat} :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {TVa : AnnotTerm} {ρ : Nat → V} {ts : List V} {rest : V},
      ts.length = ab.length →
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      interp V ρ TVa = interp V ρ (mkPisAV ab (.sort w)) →
      TeleFit V ρ TVa ts rest →
      SpineFit ρ (ab.map (·.2.2)) ts
  | [], _, _, [], _, _, _, _, _ => trivial
  | [], _, _, _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, hlen, _, _, _ => by simp at hlen
  | (u, v, A) :: ab, TVa, ρ, a :: ts, rest, hlen, hpos, heq, hfit => by
    cases hfit with
    | cons ha hfit' =>
      rename_i u' v' A' B'
      have hv : v ≠ 0 := hpos (u, v, A) (.head _)
      have hpos' : ∀ d ∈ ab, d.2.1 ≠ 0 := fun d hd => hpos d (.tail _ hd)
      have hpi : piR v' (interp V ρ A') (fun x => interp V (cons x ρ) B') =
          piSet (interp V ρ A) (fun x => interp V (cons x ρ) (mkPisAV ab (.sort w))) := by
        simpa [mkPisAV, interp_pi, piR, hv] using heq
      have hne : ∃ f₀ : V, f₀ ∈ˢ piSet (interp V ρ A)
          (fun x => interp V (cons x ρ) (mkPisAV ab (.sort w))) := by
        have h1 := piSet_nonempty_of_mkPisAV_sort (V := V) (u := w) (ρ := ρ) hpos
        simpa [mkPisAV, interp_pi, piR, hv] using h1
      obtain ⟨_, hAeq, hBeq⟩ := piR_eq_piSet_inv hpi hne
      have ha' : a ∈ˢ interp V ρ A := hAeq ▸ ha
      exact ⟨ha', spineFit_of_teleFit_eq_mkPisAV_sort (by simpa using hlen) hpos'
        (hBeq a ha) hfit'⟩

/-! ### Dummy Stage 1 (`u₁Dummy`) -/

private def memberIdx (spec : UniformBlockSpec md) (mem : UniformMemberSpec md) : Nat :=
  spec.members.findIdx fun m' => m'.cv.name == mem.cv.name

private theorem memberIdx_eq {spec : UniformBlockSpec md} {m : Nat} {mem : UniformMemberSpec md}
    (hnd : (spec.members.map (·.cv.name)).Nodup)
    (hm : spec.members[m]? = some mem) :
    memberIdx spec mem = m := by
  have go : ∀ (xs : List (UniformMemberSpec md)) (i : Nat),
      (xs.map (·.cv.name)).Nodup → xs[i]? = some mem →
      xs.findIdx (fun m' => m'.cv.name == mem.cv.name) = i := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simp at h
    | cons a xs ih =>
      intro i hnd' hi
      simp only [List.map_cons, List.nodup_cons] at hnd'
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp [List.findIdx, List.findIdx.go]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        have hmem : mem ∈ xs := List.mem_of_getElem? hi
        have hne : a.cv.name ≠ mem.cv.name := fun heq => hnd'.1 (heq ▸ List.mem_map_of_mem hmem)
        have hbeq : (a.cv.name == mem.cv.name) = false := beq_false_of_ne hne
        have hstep : ∀ (ys : List (UniformMemberSpec md)) (k : Nat),
            List.findIdx.go (fun m' => m'.cv.name == mem.cv.name) ys k =
            k + List.findIdx.go (fun m' => m'.cv.name == mem.cv.name) ys 0 := by
          intro ys
          induction ys with
          | nil => intro k; simp [List.findIdx.go]
          | cons y ys ihy =>
            intro k
            simp only [List.findIdx.go]
            by_cases hc : (y.cv.name == mem.cv.name) = true
            · simp [hc]
            · simp [hc]; rw [ihy (k + 1), ihy 1]; omega
        simp only [List.findIdx, List.findIdx.go, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [hstep xs 1]
        have hih := ih i hnd'.2 hi
        simp only [List.findIdx] at hih
        omega
  exact go spec.members m hnd hm

private theorem memberInfo_name (m : UniformMemberSpec md) :
    (UniformBlockSpec.memberInfo m).name = m.cv.name := rfl

private def dummyFormerLeaf {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (m : Nat) (ψ : LevelParam → Nat) : AnnotTerm :=
  mkLamsC (B.wSort ψ + 1) (B.abMem m ψ) (.const .empty [B.wSort ψ])

/-- Build a temporary Stage-1 `EnvModelUEx` at `envAfterFormers spec env` using empty-fibre
dummy leaves for the block's members. Used to extract `CompIdxsOk`, `PosTeleD`, `TeleSmallSat`,
and `FitAcc` (including nested containers via `ContCoverAt.ofEnvModelUEx`) before building the
real `LfpDatum`. -/
private theorem buildDummyStage1 {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w) :
    ∃ u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse,
      u₁.mp.base2.acval =
        acvalWithList u.mp.base2.acval
          (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))) ∧
      ModelExt u.mp u₁.mp ∧
      u₁.lfpBlocks = u.lfpBlocks := by
  have hndMem : (spec.members.map (·.cv.name)).Nodup := members_names_nodup h.names_nodup
  let leaves : UniformMemberSpec md → (LevelParam → Nat) → AnnotTerm :=
    fun mem => dummyFormerLeaf B (memberIdx spec mem)
  have hmemInfo : ∀ mem ∈ spec.members,
      ∃ m, m < spec.members.length ∧ spec.members[m]? = some mem ∧ memberIdx spec mem = m := by
    intro mem hmem
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem
    have hget : spec.members[m]? = some spec.members[m] := List.getElem?_eq_getElem hm
    exact ⟨m, hm, hget, memberIdx_eq hndMem hget⟩
  obtain ⟨u₁, hac₁, hext₁, hlfp₁⟩ := foldUniformFormersEx (ex := []) u
    (inBlock := fun n => n ∈ spec.memberNames)
    spec.members leaves
    (fun mem hmem => List.mem_map_of_mem hmem)
    (fun mem hmem => h.names_fresh _ (memberInfo_mem_blockInfos hmem))
    hndMem
    (fun mem hmem => h.names_notReserved _ (memberInfo_mem_blockInfos hmem))
    (fun T' cvT' caps' hf _ hres heta => hE T' cvT' caps' hf heta hres)
    (fun mem hmem => by
      obtain ⟨m, hm, hget, _⟩ := hmemInfo mem hmem
      obtain ⟨mem', _, _, _, _, _, hget', _, _, hrun, _⟩ := h.formers_ok m hm
      obtain rfl := Option.some.inj (hget.symm.trans hget')
      obtain ⟨_, _, _, _, hlb0, hfv0, hann, hlpsDef, hres, _, _, _, _⟩ := hrun
      obtain ⟨hfv, hlb⟩ := (judgeFrames_rulesJ env).annot_syntax hann hfv0 hlb0
      exact ⟨hfv, hlpsDef, hres, hlb, h.members_capsWF mem hmem⟩)
    (fun mem hmem => by
      obtain ⟨m, hm, hget, hidx⟩ := hmemInfo mem hmem
      have hleafEq : leaves mem = dummyFormerLeaf B m := by simp [leaves, hidx]
      rw [hleafEq]
      obtain ⟨mem', hget', _, _, _, _, hbitsM, hwdM2, hdomsM, _, _⟩ := B.mem_reads m hm (fun _ => 0)
      obtain rfl := Option.some.inj (hget.symm.trans hget')
      refine ⟨fun ψ => ?_, fun ψ₁ ψ₂ hag => ?_, fun ψ ρ => ?_⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hdomsM', _, _⟩ := B.mem_reads m hm ψ
        exact mkLamsC_below hdomsM' trivial
      · have hreq : restrictLP spec.lps ψ₁ = restrictLP spec.lps ψ₂ :=
          restrictLP_eq fun p hp => hag p (by rw [h.member_lps mem hmem]; exact hp)
        unfold dummyFormerLeaf
        have hwEq : B.wSort ψ₁ = B.wSort ψ₂ := by
          rw [B.wSort_eq, B.wSort_eq, hreq]
        have habEq : B.abMem m ψ₁ = B.abMem m ψ₂ := by
          rw [← B.abMem_restrict m ψ₁, ← B.abMem_restrict m ψ₂, hreq]
        rw [hwEq, habEq]
      · obtain ⟨_, _, _, _, _, _, hbitsM', hwdM2', _, _, _⟩ := B.mem_reads m hm ψ
        have hz : ∀ d ∈ B.abMem m ψ, (B.wSort ψ + 1 = 0 ↔ d.2.1 = 0) := fun d hd =>
          ⟨fun h0 => absurd h0 (Nat.succ_ne_zero _), fun h0 => absurd h0 (hbitsM' d hd)⟩
        refine ⟨mkLamsC_wellDenoted hz (underTowerOk_of_mkPisAV_wd (hwdM2' ρ).1
          fun vs _ => ⟨trivial, empty_mem_univ (B.wSort ψ), fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩),
          mkLamsC_validV (underTowerValid_of_mkPisAV_wd (hwdM2' ρ).2 fun _ _ => trivial)⟩)
    (fun pre mem suf hsplit => by
      have hmemIn : mem ∈ spec.members := by rw [hsplit]; simp
      obtain ⟨m, hm, hget, hidx⟩ := hmemInfo mem hmemIn
      have hpreSub : ∀ m' ∈ pre, m' ∈ spec.members := fun m' hm' => by
        rw [hsplit]; exact List.mem_append_left _ hm'
      have hpreNd : (pre.map (·.cv.name)).Nodup := by
        have h1 : (spec.members.map (·.cv.name)) =
            (pre.map (·.cv.name)) ++ mem.cv.name :: (suf.map (·.cv.name)) := by
          rw [hsplit]; simp
        rw [h1] at hndMem
        exact (List.nodup_append.mp hndMem).1
      have hpreInfoNd : ((pre.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
        simpa [List.map_map, Function.comp_def, memberInfo_name] using hpreNd
      have hpreMemFresh : ∀ m' ∈ pre, env.find? m'.cv.name = none := fun m' hm' =>
        h.names_fresh _ (memberInfo_mem_blockInfos (hpreSub m' hm'))
      have hmemNotPre : mem.cv.name ∉ pre.map (·.cv.name) := by
        have h1 : (spec.members.map (·.cv.name)) =
            (pre.map (·.cv.name)) ++ mem.cv.name :: (suf.map (·.cv.name)) := by
          rw [hsplit]; simp
        rw [h1] at hndMem
        exact fun hm' => (List.nodup_append.mp hndMem).2.2 mem.cv.name hm' mem.cv.name (.head _) rfl
      have hconsNd : (((pre ++ [mem]).map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
        rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton]
        have h1 : (pre.map UniformBlockSpec.memberInfo).map ConstantInfo.name = pre.map (·.cv.name) := by
          simp [List.map_map, Function.comp_def, memberInfo_name]
        rw [h1, memberInfo_name]
        exact List.nodup_append.mpr ⟨hpreNd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
          fun x hx y hy heq => by
            simp only [List.mem_singleton] at hy; subst hy
            exact hmemNotPre (by rw [← heq]; exact hx)⟩
      have hmemRes : mem.cv.type.constsResolve env = true := by
        obtain ⟨mem', _, _, _, _, _, hget', _, _, hrun, _⟩ := h.formers_ok m hm
        obtain rfl := Option.some.inj (hget.symm.trans hget')
        exact hrun.2.2.2.2.2.2.2.2.1
      have hstepMono : ∀ (e : Expr md) (ψ : LevelParam → Nat) (d : Nat) (ea : AnnotTerm),
          ConstsBound env e →
          denoteMeta u.mp.base2.acval env ψ d e = some ea →
          denoteMeta (acvalWith (acvalWithList u.mp.base2.acval
              (pre.map fun m' => (m'.cv.name, leaves m'))) mem.cv.name (leaves mem))
            ⟨.indInfo mem.cv mem.caps :: (consInfos env (pre.map UniformBlockSpec.memberInfo)).consts⟩
            ψ d e = some ea := by
        intro e ψ d ea hcb hden
        have hden1 : denoteMeta (acvalWithList u.mp.base2.acval
              (pre.map fun m' => (m'.cv.name, leaves m')))
            (consInfos env (pre.map UniformBlockSpec.memberInfo)) ψ d e = some ea :=
          denoteMeta_consInfos_mono (pre.map UniformBlockSpec.memberInfo)
            (pre.map fun m' => (m'.cv.name, leaves m'))
            (by simp [List.map_map, Function.comp_def, memberInfo_name])
            (fun c hc => by
              obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc
              exact hpreMemFresh m' hm')
            hpreInfoNd
            (fun c hc tbl heq => by
              obtain ⟨m', _, rfl⟩ := List.mem_map.mp hc; exact nomatch heq)
            ψ d hcb hden
        have hcb1 : ConstsBound (consInfos env (pre.map UniformBlockSpec.memberInfo)) e :=
          constsBound_mono (fun n hn => by
            rw [consInfos_find?_not_mem (fun c hc heq => by
              obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc
              have hnone := hpreMemFresh m' hm'
              rw [memberInfo_name] at heq
              rw [heq] at hnone; rw [hnone] at hn; exact nomatch hn)]
            exact hn) hcb
        have hfrMem : (consInfos env (pre.map UniformBlockSpec.memberInfo)).find?
            (UniformBlockSpec.memberInfo mem).name = none :=
          consInfos_find?_fresh env _ _ (h.names_fresh _ (memberInfo_mem_blockInfos hmemIn))
            (fun c hc heq => by
              obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc
              rw [memberInfo_name, memberInfo_name] at heq
              exact hmemNotPre (heq ▸ List.mem_map_of_mem hm'))
        exact denoteMeta_cons_mono (c₀ := UniformBlockSpec.memberInfo mem)
          hfrMem (fun _ h _ => nomatch h) ψ d hcb1 hden1
      constructor
      · intro ψ
        obtain ⟨mem', hget', hdenM, hwdM, hEqM, _, hbitsM, hwdM2, _, _, _⟩ := B.mem_reads m hm ψ
        obtain rfl := Option.some.inj (hget.symm.trans hget')
        have hleafEq : leaves mem ψ = dummyFormerLeaf B m ψ := by simp [leaves, hidx]
        have hz : ∀ d ∈ B.abMem m ψ, (B.wSort ψ + 1 = 0 ↔ d.2.1 = 0) := fun d hd =>
          ⟨fun h0 => absurd h0 (Nat.succ_ne_zero _), fun h0 => absurd h0 (hbitsM d hd)⟩
        refine ⟨B.taMem m ψ, hstepMono _ ψ 0 _ (constsBound_of_constsResolve _ hmemRes) hdenM,
          hwdM, fun ρ => ?_⟩
        rw [hEqM ρ, hleafEq]
        exact mkLamsC_mem hz (underTowerOk_of_mkPisAV_wd (hwdM2 ρ).1
          fun vs _ => ⟨trivial, empty_mem_univ (B.wSort ψ), fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩)
      · intro m₂ hm₂ T cvT caps hinT hfT _
        have hfPreOrMem : ∃ m' ∈ pre ++ [mem], m'.cv.name = T ∧ m'.cv = cvT ∧ m'.caps = caps := by
          rw [Ix.Kernel.Env.find?_cons] at hfT
          split at hfT
          · next heq =>
            injection hfT with hci
            injection hci with hcv hc
            exact ⟨mem, by simp, heq, hcv, hc⟩
          · rw [consInfos_eq_append] at hfT
            have hmemT : ∃ c ∈ (pre.map UniformBlockSpec.memberInfo).reverse, c.name = T :=
              Classical.byContradiction fun hnot => by
                have hne : ∀ c ∈ (pre.map UniformBlockSpec.memberInfo).reverse, c.name ≠ T :=
                  fun c hc heq => hnot ⟨c, hc, heq⟩
                rw [EnvExt.find?_append_of_fresh hne] at hfT
                obtain ⟨mT, hmT, rfl⟩ := List.mem_map.mp hinT
                have hfrT := h.names_fresh _ (memberInfo_mem_blockInfos hmT)
                rw [memberInfo_name] at hfrT
                rw [hfrT] at hfT; exact nomatch hfT
            obtain ⟨c, hcRev, hcName⟩ := hmemT
            obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hcRev)
            have hfM' := consInfos_find?_mem env (pre.map UniformBlockSpec.memberInfo) hpreInfoNd
              (UniformBlockSpec.memberInfo m') (List.mem_map_of_mem hm')
            rw [consInfos_eq_append] at hfM'
            change (⟨(pre.map UniformBlockSpec.memberInfo).reverse ++ env.consts⟩ : Env md).find? m'.cv.name = _ at hfM'
            change m'.cv.name = T at hcName
            rw [hcName, hfT] at hfM'
            injection hfM' with hci
            injection hci with hcv hc
            exact ⟨m', List.mem_append_left _ hm', hcName, hcv.symm, hc.symm⟩
        obtain ⟨m', hm'In, rfl, rfl, rfl⟩ := hfPreOrMem
        have hm'Spec : m' ∈ spec.members := by
          rcases List.mem_append.mp hm'In with hm'Pre | hm'Mem
          · exact hpreSub m' hm'Pre
          · simp only [List.mem_singleton] at hm'Mem; subst hm'Mem; exact hmemIn
        obtain ⟨idx', hidx'Lt, hidx'Get, hidx'Eq⟩ := hmemInfo m' hm'Spec
        obtain ⟨_, _, _, hunitCaps, hetaCaps⟩ := h.members_caps_ok m' hm'Spec
        constructor
        · -- `eta`: vacuous in Stage 1 because no block constructor is installed yet
          intro heta hfam
          exfalso
          obtain ⟨_, _, _, c0, hctorsEq, hetaCtor, _, _⟩ := hetaCaps heta
          obtain ⟨C', hC', _, ⟨cvC', hfC'⟩, _⟩ := hfam
          obtain rfl : C' = c0.cv.name := Option.some.inj (hC'.symm.trans hetaCtor)
          have hc0Flat : (idx', 0, c0) ∈ spec.flatCtors :=
            mem_flatCtors_iff.mpr ⟨m', hidx'Get, by simp [hctorsEq]⟩
          have hc0Fresh : env.find? c0.cv.name = none :=
            h.names_fresh _ (ctorInfo_mem_blockInfos hc0Flat)
          have hneAll : ∀ m'' ∈ pre ++ [mem], m''.cv.name ≠ c0.cv.name := fun m'' hm'' => by
            have hm''Spec : m'' ∈ spec.members := by
              rcases List.mem_append.mp hm'' with h1 | h1
              · exact hpreSub m'' h1
              · simp only [List.mem_singleton] at h1; subst h1; exact hmemIn
            exact formers_ctors_disjoint h.names_nodup hm''Spec hc0Flat
          have hnone : (⟨.indInfo mem.cv mem.caps ::
              (consInfos env (pre.map UniformBlockSpec.memberInfo)).consts⟩ : Env md).find?
              c0.cv.name = none := by
            rw [Ix.Kernel.Env.find?_cons]
            split
            · next heq => exact absurd heq (hneAll mem (by simp))
            · exact consInfos_find?_fresh env _ _ hc0Fresh fun c hc heq => by
                obtain ⟨m'', hm'', rfl⟩ := List.mem_map.mp hc
                exact hneAll m'' (List.mem_append_left _ hm'') heq
          rw [hnone] at hfC'; exact nomatch hfC'
        · -- `unitlike`: empty fibre gives `x ∈ˢ empty`, contradiction!
          intro hunit φ' us husLen
          obtain ⟨hnIdx0, hunitP, _⟩ := hunitCaps hunit
          let ψ' := Level.substFn φ' m'.cv.levelParams us
          have hm'Res : m'.cv.type.constsResolve env = true := by
            obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok idx' hidx'Lt
            obtain rfl := Option.some.inj (hidx'Get.symm.trans hget0)
            exact hrun0.2.2.2.2.2.2.2.2.1
          obtain ⟨mem0, hget0, hden0, hwd0, hEq0, hlen0, hbits0, _, _, _, _⟩ :=
            B.mem_reads idx' hidx'Lt ψ'
          obtain rfl := Option.some.inj (hidx'Get.symm.trans hget0)
          have hdenInst : denoteMeta u.mp.base2.acval env φ' 0
              (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) = some (B.taMem idx' ψ') := by
            rw [denoteMeta_instLevels (acvalParamsAt_of_core u.mp.base2) φ' 0 m'.cv.type]
            exact hden0
          have hcbInst : ConstsBound env (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) :=
            constsBound_of_constsResolve _ (by rw [Ix.Kernel.Expr.constsResolve_instantiateLevelParams]; exact hm'Res)
          refine ⟨B.taMem idx' ψ', by rw [hm₂]; exact hstepMono _ φ' 0 _ hcbInst hdenInst, hwd0,
            fun ρ ts rest x y htsLen hfit hmx _ => ?_⟩
          have hacVal : m₂.acval m'.cv.name = dummyFormerLeaf B idx' := by
            rw [hm₂]
            have h1 : acvalWith (acvalWithList u.mp.base2.acval
                (pre.map fun x => (x.cv.name, leaves x))) mem.cv.name (leaves mem) =
              acvalWithList u.mp.base2.acval
                ((pre ++ [mem]).map fun x => (x.cv.name, leaves x)) := by
              have go : ∀ (xs : List (UniformMemberSpec md))
                  (base : Key md → (LevelParam → Nat) → AnnotTerm),
                  acvalWith (acvalWithList base (xs.map fun x => (x.cv.name, leaves x)))
                    mem.cv.name (leaves mem) =
                  acvalWithList base ((xs ++ [mem]).map fun x => (x.cv.name, leaves x)) := by
                intro xs
                induction xs with
                | nil => intro base; rfl
                | cons a xs ih =>
                  intro base
                  simp only [List.cons_append, List.map_cons, acvalWithList_cons]
                  exact ih _
              exact go pre u.mp.base2.acval
            rw [h1]
            have hndPM : ((pre ++ [mem]).map (·.cv.name)).Nodup := by
              simpa [List.map_map, Function.comp_def, memberInfo_name] using hconsNd
            have hlu := acvalWithList_lookup u.mp.base2.acval (·.cv.name) leaves (pre ++ [mem])
              hndPM m' hm'In
            simpa [leaves, hidx'Eq] using hlu
          have hsp : SpineFit ρ ((B.abMem idx' ψ').map (·.2.2)) ts :=
            spineFit_of_teleFit_eq_mkPisAV_sort (by rw [htsLen, hunitP, hlen0, hnIdx0, Nat.add_zero])
              hbits0 (hEq0 ρ) hfit
          have hfold : ts.foldl SetTheory.app (interp V ρ (m₂.acval m'.cv.name ψ')) = (empty : V) := by
            rw [hacVal]
            unfold dummyFormerLeaf mkLamsC
            have hsp' : SpineFit ρ (((B.abMem idx' ψ').map fun d => (B.wSort ψ' + 1, d.2.2)).map (·.2)) ts := by
              simpa [List.map_map, Function.comp_def] using hsp
            rw [mkLamsAV_fold (fun d hd => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact Nat.succ_ne_zero _) hsp']
            rfl
          rw [hfold] at hmx
          exact absurd hmx (not_mem_empty x))
  have hexEq : (spec.members.map fun mem => mem.cv.name).reverse ++ [] = spec.memberNames.reverse := by
    simp [UniformBlockSpec.memberNames]
  exact ⟨EnvModelUEx.mk u₁.mp u₁.lfpBlocks u₁.lfp_ok
      (Eq.mp (congrArg (LfpCoverEx (envAfterFormers spec env) u₁.lfpBlocks) hexEq) u₁.lfpCover),
    hac₁, hext₁, hlfp₁⟩

/-! ### `uComp`, `uJoint`, `Params`, `IdsMem`, and `CompIdxsOk` -/

private def uComp (spec : UniformBlockSpec md) (c : Nat) (ψ : LevelParam → Nat) : Nat :=
  Nat.max 1 (Level.eval (restrictLP spec.lps ψ) (spec.members.getD c default).idxSort)

private def usOf (spec : UniformBlockSpec md) (ψ : LevelParam → Nat) : List Nat :=
  (List.range spec.members.length).map fun c => uComp spec c ψ

private def uJoint (spec : UniformBlockSpec md) (ψ : LevelParam → Nat) : Nat :=
  (usOf spec ψ).foldl Nat.max 1

private theorem uComp_pos (spec : UniformBlockSpec md) (c : Nat) (ψ : LevelParam → Nat) :
    uComp spec c ψ ≠ 0 := by
  unfold uComp
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))

private theorem foldl_max_ge_init : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl Nat.max acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc => Nat.le_trans (Nat.le_max_left acc x) (foldl_max_ge_init xs (Nat.max acc x))

private theorem foldl_max_ge_mem : ∀ (xs : List Nat) (acc x : Nat), x ∈ xs → x ≤ xs.foldl Nat.max acc
  | [], _, _, hx => nomatch hx
  | y :: xs, acc, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (Nat.le_max_right acc x) (foldl_max_ge_init xs (Nat.max acc x))
    · exact foldl_max_ge_mem xs (Nat.max acc y) x hx'

private theorem uJoint_pos (spec : UniformBlockSpec md) (ψ : LevelParam → Nat) :
    uJoint spec ψ ≠ 0 := by
  have h1 := foldl_max_ge_init (usOf spec ψ) 1
  unfold uJoint; omega

private theorem uComp_le_uJoint (spec : UniformBlockSpec md) {c : Nat}
    (hc : c < spec.members.length) (ψ : LevelParam → Nat) :
    uComp spec c ψ ≤ uJoint spec ψ :=
  foldl_max_ge_mem (usOf spec ψ) 1 (uComp spec c ψ)
    (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)

private theorem usOf_getD (spec : UniformBlockSpec md) {c : Nat}
    (hc : c < spec.members.length) (ψ : LevelParam → Nat) :
    (usOf spec ψ).getD c 0 = uComp spec c ψ := by
  rw [List.getD_eq_getElem?_getD, usOf, List.getElem?_map, List.getElem?_range hc]
  rfl

private def Params {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (ψ : LevelParam → Nat) : List AnnotTerm :=
  ((B.abSyn 0 ψ).take spec.nP).map (·.2.2)

private def ParsMem {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (m : Nat) (ψ : LevelParam → Nat) : List AnnotTerm :=
  ((B.abMem m ψ).take spec.nP).map (·.2.2)

private def IdsSyn {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (m : Nat) (ψ : LevelParam → Nat) : List AnnotTerm :=
  ((B.abSyn m ψ).drop spec.nP).map (·.2.2)

private def IdsMem {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (m : Nat) (ψ : LevelParam → Nat) : List AnnotTerm :=
  ((B.abMem m ψ).drop spec.nP).map (·.2.2)

private def IdssMem {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (ψ : LevelParam → Nat) : List (List AnnotTerm) :=
  (List.range spec.members.length).map fun m => IdsMem B m ψ

private theorem IdssMem_length {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (ψ : LevelParam → Nat) :
    (IdssMem B ψ).length = spec.members.length := by
  simp [IdssMem]

private theorem IdssMem_getD {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) {m : Nat} (hm : m < spec.members.length) (ψ : LevelParam → Nat) :
    (IdssMem B ψ).getD m [] = IdsMem B m ψ := by
  rw [List.getD_eq_getElem?_getD, IdssMem, List.getElem?_map, List.getElem?_range hm]
  rfl

/-- Transfer `IdxOk`, `FieldsValid`, `SpineFit`, `idxSet`, and `holeFam` across two nonzero-bit
`mkPisAV` towers that interpret identically at `ρ`. -/
private theorem idx_transfer_of_mkPisAV_eq {wSort u : Nat} :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {ρ : Nat → V},
      ab₁.length = ab₂.length →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      interp V ρ (mkPisAV ab₁ (.sort wSort)) = interp V ρ (mkPisAV ab₂ (.sort wSort)) →
      WellDenotedV V ρ (mkPisAV ab₁ (.sort wSort)) →
      IdxOk u ρ (ab₂.map (·.2.2)) →
      IdxOk u ρ (ab₁.map (·.2.2)) ∧
      FieldsValid ρ (ab₁.map (·.2.2)) ∧
      (∀ vs, SpineFit ρ (ab₁.map (·.2.2)) vs ↔ SpineFit ρ (ab₂.map (·.2.2)) vs) ∧
      (∀ g : List V → V, holeFam ρ (ab₁.map (·.2.2)) g = holeFam ρ (ab₂.map (·.2.2)) g)
  | [], [], _, _, _, _, _, _ =>
    ⟨⟨trivial, trivial⟩, trivial, fun vs => by cases vs <;> simp [SpineFit], fun _ => rfl⟩
  | [], _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen
  | (u₁, v₁, A₁) :: ab₁, (u₂, v₂, A₂) :: ab₂, ρ, hlen, hpos₂, heq, hwd₁, hIdx₂ => by
    have hv₂ : v₂ ≠ 0 := hpos₂ (u₂, v₂, A₂) (.head _)
    have hpos₂' : ∀ d ∈ ab₂, d.2.1 ≠ 0 := fun d hd => hpos₂ d (.tail _ hd)
    have hpi : piR v₁ (interp V ρ A₁) (fun x => interp V (cons x ρ) (mkPisAV ab₁ (.sort wSort))) =
        piSet (interp V ρ A₂) (fun x => interp V (cons x ρ) (mkPisAV ab₂ (.sort wSort))) := by
      simpa [mkPisAV, interp_pi, piR, hv₂] using heq
    have hne : ∃ f₀ : V, f₀ ∈ˢ piSet (interp V ρ A₂)
        (fun x => interp V (cons x ρ) (mkPisAV ab₂ (.sort wSort))) := by
      have h1 := piSet_nonempty_of_mkPisAV_sort (V := V) (u := wSort) (ρ := ρ) hpos₂
      simpa [mkPisAV, interp_pi, piR, hv₂] using h1
    obtain ⟨_, hAeq, hBeq⟩ := piR_eq_piSet_inv hpi hne
    have hwdPi := (WellDenoted_pi V ρ u₁ v₁ A₁ (mkPisAV ab₁ (.sort wSort))).mp hwd₁.1
    have havPi := (AnnotValid_pi V ρ u₁ v₁ A₁ (mkPisAV ab₁ (.sort wSort))).mp hwd₁.2
    have hrec : ∀ a, a ∈ˢ interp V ρ A₁ →
        IdxOk u (cons a ρ) (ab₁.map (·.2.2)) ∧
        FieldsValid (cons a ρ) (ab₁.map (·.2.2)) ∧
        (∀ vs, SpineFit (cons a ρ) (ab₁.map (·.2.2)) vs ↔ SpineFit (cons a ρ) (ab₂.map (·.2.2)) vs) ∧
        (∀ g : List V → V, holeFam (cons a ρ) (ab₁.map (·.2.2)) g =
          holeFam (cons a ρ) (ab₂.map (·.2.2)) g) := fun a ha =>
      idx_transfer_of_mkPisAV_eq (by simpa using hlen) hpos₂' (hBeq a ha)
        ⟨hwdPi.2 a ha, havPi.2.1 a ha⟩
        ⟨hIdx₂.1.2.2 a (hAeq ▸ ha), hIdx₂.2.2 a (hAeq ▸ ha)⟩
    refine ⟨⟨⟨hwdPi.1, fun _ => by rw [hAeq]; exact hIdx₂.2.1, fun a ha => (hrec a ha).1.1⟩,
        ⟨by rw [hAeq]; exact hIdx₂.2.1, fun a ha => (hrec a ha).1.2⟩⟩,
      ⟨havPi.1, fun a ha => (hrec a ha).2.1⟩, fun vs => ?_, fun g => ?_⟩
    · cases vs with
      | nil => simp [SpineFit]
      | cons a vs =>
        simp only [List.map_cons, SpineFit, hAeq]
        exact and_congr_right fun ha => (hrec a (hAeq.symm ▸ ha)).2.2.1 vs
    · simp only [List.map_cons, holeFam, hAeq]
      exact lamR_congr fun a ha => (hrec a (hAeq.symm ▸ ha)).2.2.2 (fun vs => g (a :: vs))

private theorem idxOk_of_teleBound {u : Nat} :
    ∀ (Fs Δ : List AnnotTerm) (ρ : Nat → V),
      Sat V Δ ρ →
      (∀ k, k < Fs.length → ∀ σ : Nat → V, Sat V ((Fs.take k).reverse ++ Δ) σ →
        WellDenotedV V σ (Fs.getD k default) ∧ interp V σ (Fs.getD k default) ∈ˢ (univ u : V)) →
      IdxOk u ρ Fs ∧ FieldsValid ρ Fs
  | [], _, _, _, _ => ⟨⟨trivial, trivial⟩, trivial⟩
  | F :: Fs, Δ, ρ, hΔ, hall => by
    have h0 := hall 0 (by simp) ρ (by simpa using hΔ)
    have hrest : ∀ a, a ∈ˢ interp V ρ F → IdxOk u (cons a ρ) Fs ∧ FieldsValid (cons a ρ) Fs :=
      fun a ha =>
        idxOk_of_teleBound Fs (F :: Δ) (cons a ρ) (Sat_cons V hΔ ha) fun k hk σ hσ => by
          have hk' := hall (k + 1) (by simp; omega) σ (by
            simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hσ)
          simpa using hk'
    exact ⟨⟨⟨h0.1.1, fun _ => h0.2, fun a ha => (hrest a ha).1.1⟩,
        ⟨h0.2, fun a ha => (hrest a ha).1.2⟩⟩,
      ⟨h0.1.2, fun a ha => (hrest a ha).2⟩⟩

private theorem openPisAtFvars_add_inv :
    ∀ {n₁ n₂ d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      Ix.Kernel.openPisAtFvars (n₁ + n₂) e d = some (fvs, rest) →
      ∃ fvs₁ mid fvs₂,
        Ix.Kernel.openPisAtFvars n₁ e d = some (fvs₁, mid) ∧
        Ix.Kernel.openPisAtFvars n₂ mid (d + n₁) = some (fvs₂, rest) ∧
        fvs = fvs₁ ++ fvs₂ ∧ fvs₁.length = n₁ ∧ fvs₂.length = n₂
  | 0, n₂, d, e, rest, fvs, hop =>
    ⟨[], e, fvs, rfl, by simpa using hop, rfl, rfl, openPisAtFvars_length n₂ (by simpa using hop)⟩
  | n₁ + 1, n₂, d, .forallE ty body mb, rest, fvs, hop => by
    rw [Nat.succ_add] at hop
    simp only [Ix.Kernel.openPisAtFvars] at hop
    split at hop
    · next fvs' rest' hop' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      obtain ⟨fvs₁, mid, fvs₂, h1, h2, hcat, hl1, hl2⟩ := openPisAtFvars_add_inv hop'
      refine ⟨.fvar d ty :: fvs₁, mid, fvs₂, by simp [Ix.Kernel.openPisAtFvars, h1],
        by rwa [show d + (n₁ + 1) = d + 1 + n₁ by omega], by simp [hcat], by simp [hl1], hl2⟩
    · exact nomatch hop
  | _ + 1, _, _, .bvar _, _, _, hop | _ + 1, _, _, .fvar _ _, _, _, hop
  | _ + 1, _, _, .sort _, _, _, hop | _ + 1, _, _, .const _ _, _, _, hop
  | _ + 1, _, _, .app _ _, _, _, hop | _ + 1, _, _, .lam _ _ _, _, _, hop
  | _ + 1, _, _, .letE _ _ _ _, _, _, hop | _ + 1, _, _, .lit _, _, _, hop
  | _ + 1, _, _, .proj _ _ _, _, _, hop => by
    rw [Nat.succ_add] at hop; simp [Ix.Kernel.openPisAtFvars] at hop

/-- Extract `CompIdxsOk` and `IdsMem ↔ IdsSyn` transfer for every member `m < k` from `u₁Dummy`. -/
private theorem extractCompIdxsOk {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (ψ : LevelParam → Nat) (ρp : Nat → V)
    (hρp : Sat V (Params B ψ).reverse ρp) :
    CompIdxsOk (uJoint spec ψ) ρp (usOf spec ψ) (IdssMem B ψ) ∧
    ∀ m, m < spec.members.length →
      (∀ vs, SpineFit ρp (IdsMem B m ψ) vs ↔ SpineFit ρp (IdsSyn B m ψ) vs) ∧
      (∀ g : List V → V, holeFam ρp (IdsMem B m ψ) g = holeFam ρp (IdsSyn B m ψ) g) := by
  have hS₁ : SortClaimJ (rulesJ (md := md)) u₁.mp.base2 (restrictLP spec.lps ψ) :=
    sortClaim_rulesJ_of u₁.mp (restrictLP spec.lps ψ)
  have hndMem : (spec.members.map (·.cv.name)).Nodup := members_names_nodup h.names_nodup
  have hndInfo : ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem
  have hmono : ∀ (e : Expr md) (d : Nat) (ea : AnnotTerm),
      ConstsBound env e →
      denoteMeta u.mp.base2.acval env (restrictLP spec.lps ψ) d e = some ea →
      denoteMeta u₁.mp.base2.acval (envAfterFormers spec env) (restrictLP spec.lps ψ) d e = some ea := by
    intro e d ea hcb hden
    rw [hac₁]
    exact denoteMeta_consInfos_mono (spec.members.map UniformBlockSpec.memberInfo)
      (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem)))
      (by simp [List.map_map, Function.comp_def, memberInfo_name])
      (fun c hc => by
        obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hc
        exact h.names_fresh _ (memberInfo_mem_blockInfos hmem))
      hndInfo
      (fun c hc tbl heq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact nomatch heq)
      (restrictLP spec.lps ψ) d hcb hden
  have hPerMem : ∀ m (hm : m < spec.members.length),
      IdxOk (uComp spec m ψ) ρp (IdsMem B m ψ) ∧
      FieldsValid ρp (IdsMem B m ψ) ∧
      (∀ vs, SpineFit ρp (IdsMem B m ψ) vs ↔ SpineFit ρp (IdsSyn B m ψ) vs) ∧
      (∀ g : List V → V, holeFam ρp (IdsMem B m ψ) g = holeFam ρp (IdsSyn B m ψ) g) := by
    intro m hm
    obtain ⟨mem, synTy, isorts, bs, s, tq, hmem, hsyn, _, _, _, _, _, hopTq, hbfs, hisorts⟩ :=
      h.formers_ok m hm
    obtain ⟨mem', synTy', hmem', hsyn', hdenS, hlenS, hbitsS, hwdS, _, hfvS, hlbS, hlpsS, hresS⟩ :=
      B.syn_reads m hm ψ
    obtain rfl := Option.some.inj (hmem.symm.trans hmem')
    obtain rfl := Option.some.inj (hsyn.symm.trans hsyn')
    have hdenS_r : denoteMeta u.mp.base2.acval env (restrictLP spec.lps ψ) 0 synTy =
        some (mkPisAV (B.abSyn m ψ) (.sort (B.wSort ψ))) := by
      rw [denoteMeta_restrictLP u.mp.base2 ψ 0 hlpsS]; exact hdenS
    have hdenS₁ : denoteMeta u₁.mp.base2.acval (envAfterFormers spec env) (restrictLP spec.lps ψ) 0 synTy =
        some (mkPisAV (B.abSyn m ψ) (.sort (B.wSort ψ))) :=
      hmono synTy 0 _ (constsBound_of_constsResolve _ hresS) hdenS_r
    obtain ⟨fvsP, mid, fvsI, hopP, hopI, htqCat, hlenP, hlenI⟩ := openPisAtFvars_add_inv hopTq
    have hO : Opened u₁.mp.base2 (restrictLP spec.lps ψ) (spec.nP + mem.nIdx) synTy
        (fvsP ++ fvsI) tq.2 ((B.abSyn m ψ).map (·.2.2)).reverse (.sort (B.wSort ψ)) :=
      opened_of_peel (by rw [← htqCat]; exact hopTq) hfvS hlbS hdenS₁ hlenS hwdS
    have hOP : Opened u₁.mp.base2 (restrictLP spec.lps ψ) spec.nP synTy fvsP mid
        (((B.abSyn m ψ).take spec.nP).map (·.2.2)).reverse
        (mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ))) := by
      have hdenSplit : denoteMeta u₁.mp.base2.acval (envAfterFormers spec env) (restrictLP spec.lps ψ) 0 synTy =
          some (mkPisAV ((B.abSyn m ψ).take spec.nP)
            (mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ)))) := by
        rw [← mkPisAV_append, List.take_append_drop]; exact hdenS₁
      exact opened_of_peel hopP hfvS hlbS hdenSplit (by simp [hlenS]) (by
        rw [← mkPisAV_append, List.take_append_drop]; exact hwdS)
    have hreadI : ∀ k a, fvsI[k]? = some a →
        denoteMeta u₁.mp.base2.acval (envAfterFormers spec env) (restrictLP spec.lps ψ)
          (spec.nP + k) a.fvarTypeD = some (((B.abSyn m ψ).drop spec.nP).getD k default).2.2 := by
      intro k a hka
      have hkLt : k < mem.nIdx := by rw [← hlenI]; exact (List.getElem?_eq_some_iff.mp hka).1
      have hkaAll : (fvsP ++ fvsI)[spec.nP + k]? = some a := by
        rw [List.getElem?_append_right (by omega), hlenP, Nat.add_sub_cancel_left]; exact hka
      have hdom := hO.doms (spec.nP + k) a hkaAll
      have hidxEq : (((B.abSyn m ψ).map (·.2.2)).reverse).getD (spec.nP + mem.nIdx - 1 - (spec.nP + k)) default =
          (((B.abSyn m ψ).drop spec.nP).getD k default).2.2 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by simp [hlenS]; omega)]
        simp only [List.length_map, hlenS, List.getElem?_map, List.getElem?_drop]
        have hpos : spec.nP + mem.nIdx - 1 - (spec.nP + mem.nIdx - 1 - (spec.nP + k)) = spec.nP + k := by omega
        rw [hpos]
        cases hg : (B.abSyn m ψ)[spec.nP + k]? with
        | none =>
          have : spec.nP + k < (B.abSyn m ψ).length := by omega
          exact absurd hg (by rw [List.getElem?_eq_getElem this]; simp)
        | some d => rfl
      rw [hidxEq] at hdom
      exact hdom
    have hdropTq : tq.1.drop spec.nP = fvsI := by
      rw [htqCat, List.drop_left' hlenP]
    have hinfI : ∀ k a, fvsI[k]? = some a →
        ∃ (t : Expr md) (u : Level),
          rulesJ.infer (envAfterFormers spec env) (spec.nP + k) a.fvarTypeD t ∧
          rulesJ.sort (envAfterFormers spec env) (spec.nP + k) t u ∧
          Level.eval (restrictLP spec.lps ψ) u ≤ uComp spec m ψ := by
      intro k a hka
      have hkLt : k < mem.nIdx := by rw [← hlenI]; exact (List.getElem?_eq_some_iff.mp hka).1
      obtain ⟨fv, ty, uL, hfv, huMem, hinf, hsort, _, _⟩ := hbfs.2 k hkLt
      rw [hdropTq] at hfv
      obtain rfl := Option.some.inj (hka.symm.trans hfv)
      have hgetMem : spec.members.getD m default = mem := by
        rw [List.getD_eq_getElem?_getD, hmem]; rfl
      have hle1 : Level.eval (restrictLP spec.lps ψ) uL ≤
          Level.eval (restrictLP spec.lps ψ) mem.idxSort := hisorts uL (List.mem_of_getElem? huMem) _
      have hle2 : Level.eval (restrictLP spec.lps ψ) mem.idxSort ≤ uComp spec m ψ := by
        unfold uComp; rw [hgetMem]; exact Nat.le_max_right _ _
      exact ⟨ty, uL, hinf, hsort, Nat.le_trans hle1 hle2⟩
    have hCmid : CtxOk u₁.mp.base2 (restrictLP spec.lps ψ) spec.nP
        (((B.abSyn m ψ).take spec.nP).map (·.2.2)).reverse mid := by
      simpa using hOP.ctx (Nat.le_refl _) hOP.bodyScoped.1 hOP.bodyScoped.2.2.2
    have hwalk := teleBound_walkJ (restrictLP spec.lps ψ) hS₁ (w := uComp spec m ψ) mem.nIdx
      (by simpa only [Nat.zero_add] using hopI) (by simp [hlenS]) hCmid
      hOP.bodyScoped.1 hOP.bodyScoped.2.1 hOP.bodyScoped.2.2.1 hreadI hinfI
    have hsatSyn : Sat V (((B.abSyn m ψ).take spec.nP).map (·.2.2)).reverse ρp :=
      (B.params_agree m hm ψ ρp).mp hρp
    have hIdxSyn : IdxOk (uComp spec m ψ) ρp (IdsSyn B m ψ) := by
      refine (idxOk_of_teleBound (IdsSyn B m ψ)
        (((B.abSyn m ψ).take spec.nP).map (·.2.2)).reverse ρp hsatSyn fun k hk σ hσ => ?_).1
      have hkLt : k < mem.nIdx := by simpa [IdsSyn, hlenS] using hk
      have h1 := hwalk k hkLt σ (by simpa [IdsSyn, List.map_take] using hσ)
      have hgetEq : (IdsSyn B m ψ).getD k default = (((B.abSyn m ψ).drop spec.nP).getD k default).2.2 := by
        simp only [IdsSyn, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases hg : ((B.abSyn m ψ).drop spec.nP)[k]? with
        | none =>
          have : k < ((B.abSyn m ψ).drop spec.nP).length := by simp [hlenS]; omega
          exact absurd hg (by rw [List.getElem?_eq_getElem this]; simp)
        | some _ => rfl
      rwa [hgetEq]
    -- Transfer from `IdsSyn B m ψ` to `IdsMem B m ψ` via `mkPisAV_eq_mkPisAV_sort_inv`
    obtain ⟨mem'', hmem'', _, _, _, hlenM, _, hwdM2, _, _, hEqMS⟩ := B.mem_reads m hm ψ
    obtain rfl := Option.some.inj (hmem.symm.trans hmem'')
    have hsplitM : B.abMem m ψ = (B.abMem m ψ).take spec.nP ++ (B.abMem m ψ).drop spec.nP :=
      (List.take_append_drop _ _).symm
    have hsplitS : B.abSyn m ψ = (B.abSyn m ψ).take spec.nP ++ (B.abSyn m ψ).drop spec.nP :=
      (List.take_append_drop _ _).symm
    have hspS : SpineFit (shiftE spec.nP 0 ρp)
        (((B.abSyn m ψ).take spec.nP).map (·.2.2)) (Semantics.frameIdx spec.nP ρp) := by
      have h1 := spineFit_frameIdx_of_sat hsatSyn
      have hlen1 : (((B.abSyn m ψ).take spec.nP).map (·.2.2)).length = spec.nP := by simp [hlenS]
      rwa [hlen1] at h1
    have hEqAtP : interp V (shiftE spec.nP 0 ρp)
        (mkPisAV ((B.abMem m ψ).take spec.nP)
          (mkPisAV ((B.abMem m ψ).drop spec.nP) (.sort (B.wSort ψ)))) =
        interp V (shiftE spec.nP 0 ρp)
        (mkPisAV (((B.abSyn m ψ).take spec.nP) ++ ((B.abSyn m ψ).drop spec.nP))
          (.sort (B.wSort ψ))) := by
      rw [← mkPisAV_append, ← hsplitM, ← hsplitS]; exact hEqMS _
    have hinv := (mkPisAV_eq_mkPisAV_sort_inv (V := V) (ρ := shiftE spec.nP 0 ρp)
      (by simp [hlenM, hlenS]) (by rw [← hsplitS]; exact hbitsS) hEqAtP).1 (Semantics.frameIdx spec.nP ρp) hspS
    have hc : consList (Semantics.frameIdx spec.nP ρp) (shiftE spec.nP 0 ρp) = ρp :=
      consList_frameIdx spec.nP ρp
    have hEqDrop : interp V ρp (mkPisAV ((B.abMem m ψ).drop spec.nP) (.sort (B.wSort ψ))) =
        interp V ρp (mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ))) := by
      rw [← hc]; exact hinv.2
    have hwdDrop : WellDenotedV V ρp (mkPisAV ((B.abMem m ψ).drop spec.nP) (.sort (B.wSort ψ))) := by
      have hlenFr : (Semantics.frameIdx spec.nP ρp).length = spec.nP := by simp [Semantics.frameIdx]
      have h1 := wellDenotedV_mkPisAV_drop (as := Semantics.frameIdx spec.nP ρp)
        (by rw [hlenFr, hlenM]; omega)
        (hwdM2 (shiftE spec.nP 0 ρp)) (by rw [hlenFr]; exact hinv.1)
      rwa [hlenFr, hc] at h1
    exact idx_transfer_of_mkPisAV_eq (by simp [hlenM, hlenS])
      (fun d hd => hbitsS d (List.mem_of_mem_drop hd)) hEqDrop hwdDrop hIdxSyn
  refine ⟨⟨uJoint_pos spec ψ, fun c hc => ?_⟩, fun m hm => ?_⟩
  · have hc' : c < spec.members.length := by simpa [IdssMem] using hc
    rw [usOf_getD spec hc' ψ, IdssMem_getD B hc' ψ]
    exact ⟨uComp_le_uJoint spec hc' ψ, (hPerMem c hc').1, (hPerMem c hc').2.1⟩
  · exact (hPerMem m hm).2.2

/-! ### `ExprEqFvarTy`, `HoleTys`, `Δh`, and `CtxOkPrefix` for `c.openedCur` -/

private inductive ExprEqFvarTy : Expr md → Expr md → Prop where
  | bvar (i : Nat) : ExprEqFvarTy (.bvar i) (.bvar i)
  | fvar (i : Nat) (ty₁ ty₂ : Expr md) : ExprEqFvarTy (.fvar i ty₁) (.fvar i ty₂)
  | sort (u : Level) : ExprEqFvarTy (.sort u) (.sort u)
  | const (n : Key md) (us : List Level) : ExprEqFvarTy (.const n us) (.const n us)
  | lit (l : Ix.Kernel.Literal) : ExprEqFvarTy (.lit l) (.lit l)
  | app {f₁ f₂ a₁ a₂ : Expr md} :
      ExprEqFvarTy f₁ f₂ → ExprEqFvarTy a₁ a₂ → ExprEqFvarTy (.app f₁ a₁) (.app f₂ a₂)
  | lam {t₁ t₂ b₁ b₂ : Expr md} {m : BinderMeta} :
      ExprEqFvarTy t₁ t₂ → ExprEqFvarTy b₁ b₂ → ExprEqFvarTy (.lam t₁ b₁ m) (.lam t₂ b₂ m)
  | forallE {t₁ t₂ b₁ b₂ : Expr md} {m : BinderMeta} :
      ExprEqFvarTy t₁ t₂ → ExprEqFvarTy b₁ b₂ → ExprEqFvarTy (.forallE t₁ b₁ m) (.forallE t₂ b₂ m)
  | letE {t₁ t₂ v₁ v₂ b₁ b₂ : Expr md} {lm : Ix.Kernel.LetMeta} :
      ExprEqFvarTy t₁ t₂ → ExprEqFvarTy v₁ v₂ → ExprEqFvarTy b₁ b₂ →
      ExprEqFvarTy (.letE t₁ v₁ b₁ lm) (.letE t₂ v₂ b₂ lm)
  | proj {s : Key md} {i : Nat} {e₁ e₂ : Expr md} :
      ExprEqFvarTy e₁ e₂ → ExprEqFvarTy (.proj s i e₁) (.proj s i e₂)

private theorem ExprEqFvarTy.refl : ∀ (e : Expr md), ExprEqFvarTy e e
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (.refl f) (.refl a)
  | .lam t b _ => .lam (.refl t) (.refl b)
  | .forallE t b _ => .forallE (.refl t) (.refl b)
  | .letE t v b _ => .letE (.refl t) (.refl v) (.refl b)
  | .proj _ _ e => .proj (.refl e)

private theorem ExprEqFvarTy.symm : ∀ {e₁ e₂ : Expr md}, ExprEqFvarTy e₁ e₂ → ExprEqFvarTy e₂ e₁
  | _, _, .bvar i => .bvar i
  | _, _, .fvar i t₁ t₂ => .fvar i t₂ t₁
  | _, _, .sort u => .sort u
  | _, _, .const n us => .const n us
  | _, _, .lit l => .lit l
  | _, _, .app hf ha => .app hf.symm ha.symm
  | _, _, .lam ht hb => .lam ht.symm hb.symm
  | _, _, .forallE ht hb => .forallE ht.symm hb.symm
  | _, _, .letE ht hv hb => .letE ht.symm hv.symm hb.symm
  | _, _, .proj he => .proj he.symm

private theorem ExprEqFvarTy.trans :
    ∀ {e₁ e₂ e₃ : Expr md}, ExprEqFvarTy e₁ e₂ → ExprEqFvarTy e₂ e₃ → ExprEqFvarTy e₁ e₃
  | _, _, _, .bvar _, .bvar _ => .bvar _
  | _, _, _, .fvar _ _ _, .fvar _ _ _ => .fvar _ _ _
  | _, _, _, .sort _, .sort _ => .sort _
  | _, _, _, .const _ _, .const _ _ => .const _ _
  | _, _, _, .lit _, .lit _ => .lit _
  | _, _, _, .app hf1 ha1, .app hf2 ha2 => .app (hf1.trans hf2) (ha1.trans ha2)
  | _, _, _, .lam ht1 hb1, .lam ht2 hb2 => .lam (ht1.trans ht2) (hb1.trans hb2)
  | _, _, _, .forallE ht1 hb1, .forallE ht2 hb2 => .forallE (ht1.trans ht2) (hb1.trans hb2)
  | _, _, _, .letE ht1 hv1 hb1, .letE ht2 hv2 hb2 => .letE (ht1.trans ht2) (hv1.trans hv2) (hb1.trans hb2)
  | _, _, _, .proj he1, .proj he2 => .proj (he1.trans he2)

private theorem ExprEqFvarTy.instantiate1 {e₁ e₂ : Expr md} (he : ExprEqFvarTy e₁ e₂)
    {v₁ v₂ : Expr md} (hv : ExprEqFvarTy v₁ v₂) (k : Nat) :
    ExprEqFvarTy (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k) := by
  match he with
  | .bvar i =>
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar _
  | .fvar i t₁ t₂ => exact .fvar i t₁ t₂
  | .sort u => exact .sort u
  | .const n us => exact .const n us
  | .lit l => exact .lit l
  | .app hf ha => exact .app (hf.instantiate1 hv k) (ha.instantiate1 hv k)
  | .lam ht hb => exact .lam (ht.instantiate1 hv k) (hb.instantiate1 hv (k + 1))
  | .forallE ht hb => exact .forallE (ht.instantiate1 hv k) (hb.instantiate1 hv (k + 1))
  | .letE ht hv' hb =>
    exact .letE (ht.instantiate1 hv k) (hv'.instantiate1 hv k) (hb.instantiate1 hv (k + 1))
  | .proj he' => exact .proj (he'.instantiate1 hv k)

private theorem ExprEqFvarTy.sizeB_eq :
    ∀ {e₁ e₂ : Expr md}, ExprEqFvarTy e₁ e₂ → e₁.sizeB = e₂.sizeB
  | _, _, .bvar _ | _, _, .fvar _ _ _ | _, _, .sort _ | _, _, .const _ _ | _, _, .lit _ => rfl
  | _, _, .app hf ha => by simp [Expr.sizeB, hf.sizeB_eq, ha.sizeB_eq]
  | _, _, .lam ht hb | _, _, .forallE ht hb => by simp [Expr.sizeB, ht.sizeB_eq, hb.sizeB_eq]
  | _, _, .letE ht hv hb => by simp [Expr.sizeB, ht.sizeB_eq, hv.sizeB_eq, hb.sizeB_eq]
  | _, _, .proj he => by simp [Expr.sizeB, he.sizeB_eq]

private theorem denoteMeta_eq_of_exprEqFvarTy {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} {e₁ e₂ : Expr md} (d : Nat) (he : ExprEqFvarTy e₁ e₂) :
    denoteMeta acval env ψ d e₁ = denoteMeta acval env ψ d e₂ := by
  match he with
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ _ _ => simp [denoteMeta_fvar]
  | .app hf ha =>
    rw [denoteMeta_app, denoteMeta_app, denoteMeta_eq_of_exprEqFvarTy d hf,
      denoteMeta_eq_of_exprEqFvarTy d ha]
  | .lam ht hb =>
    rw [denoteMeta_lam, denoteMeta_lam, denoteMeta_eq_of_exprEqFvarTy d ht,
      denoteMeta_eq_of_exprEqFvarTy (d + 1) (hb.instantiate1 (ExprEqFvarTy.fvar d _ _) 0)]
  | .forallE ht hb =>
    rw [denoteMeta_forallE, denoteMeta_forallE, denoteMeta_eq_of_exprEqFvarTy d ht,
      denoteMeta_eq_of_exprEqFvarTy (d + 1) (hb.instantiate1 (ExprEqFvarTy.fvar d _ _) 0)]
  | .letE _ _ _ => simp [denoteMeta.eq_def]
  | .proj he' =>
    rw [denoteMeta.eq_def, denoteMeta.eq_def]
    dsimp only
    rw [denoteMeta_eq_of_exprEqFvarTy d he']
termination_by e₁.sizeB
decreasing_by
  all_goals simp only [Expr.sizeB]
  all_goals try rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar _ _) rfl]
  all_goals omega

private theorem uInstPisWith_exprEqFvarTy_openPisAtFvars :
    ∀ (n d : Nat) {e₁ e₂ inst rest : Expr md} {args fvs : List (Expr md)},
      ExprEqFvarTy e₁ e₂ →
      args.length = n →
      (∀ i, i < n → ∃ ty, args[i]? = some (.fvar (d + i) ty)) →
      uInstPisWith args e₁ = some inst →
      Ix.Kernel.openPisAtFvars n e₂ d = some (fvs, rest) →
      ExprEqFvarTy inst rest
  | 0, _, _, _, _, _, [], _, he, _, _, hi, hop => by
    cases hi
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    exact hop.2 ▸ he
  | 0, _, _, _, _, _, _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | n + 1, _, _, _, _, _, [], _, _, hlen, _, _, _ => by simp at hlen
  | n + 1, d, e₁, e₂, inst, rest, a :: args, fvs, he, hlen, hargs, hi, hop => by
    cases he with
    | forallE ht hb =>
      simp only [uInstPisWith] at hi
      simp only [Ix.Kernel.openPisAtFvars] at hop
      split at hop
      · next fvs' rest' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        obtain ⟨tya, htya⟩ := hargs 0 (Nat.zero_lt_succ n)
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at htya
        subst htya
        exact uInstPisWith_exprEqFvarTy_openPisAtFvars n (d + 1)
          (hb.instantiate1 (ExprEqFvarTy.fvar d tya _) 0) (by simpa using hlen)
          (fun i hi' => by
            obtain ⟨tyi, htyi⟩ := hargs (i + 1) (by omega)
            exact ⟨tyi, by rw [show d + 1 + i = d + (i + 1) by omega]; simpa using htyi⟩)
          hi hop'
      · exact nomatch hop
    | _ => simp [uInstPisWith] at hi

private theorem uReplaceFVars_exprEqFvarTy_of_sameIdx {M : Nat} {f : Nat → Option (Expr md)}
    (hf : ∀ i, i < M → ∃ ty, f i = some (.fvar i ty)) :
    ∀ {e : Expr md}, (∀ i ty, (i, ty) ∈ e.fvarLeaves → i < M) →
      ExprEqFvarTy (uReplaceFVars f e) e := by
  intro e
  induction e with
  | bvar i => intro _; exact .bvar i
  | sort u => intro _; exact .sort u
  | const n us => intro _; exact .const n us
  | lit l => intro _; exact .lit l
  | fvar i ty =>
    intro hfv
    obtain ⟨ty', hfi⟩ := hf i (hfv i ty (by simp [Expr.fvarLeaves]))
    simp only [uReplaceFVars, hfi, Option.getD_some]
    exact .fvar i ty' ty
  | app a b iha ihb =>
    intro hfv
    exact .app (iha fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]))
      (ihb fun i t hm => hfv i t (by simp [Expr.fvarLeaves, hm]))
  | lam t b _ iht ihb =>
    intro hfv
    exact .lam (iht fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))
      (ihb fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))
  | forallE t b _ iht ihb =>
    intro hfv
    exact .forallE (iht fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))
      (ihb fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))
  | letE t v b _ iht ihv ihb =>
    intro hfv
    exact .letE (iht fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))
      (ihv fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))
      (ihb fun i ty hm => hfv i ty (by simp [Expr.fvarLeaves, hm]))
  | proj _ _ sub ih =>
    intro hfv
    exact .proj (ih fun i ty hm => hfv i ty (by simpa [Expr.fvarLeaves] using hm))

private theorem openPisAtFvars_fvar_idx :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      Ix.Kernel.openPisAtFvars n e d = some (fvs, rest) →
      ∀ (i : Nat), i < n → ∃ ty, fvs[i]? = some (.fvar (d + i) ty)
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, d, .forallE dom body _, rest, fvs, hop, i, hi => by
    simp only [Ix.Kernel.openPisAtFvars] at hop
    split at hop
    · next fvs' rest' hop' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      cases i with
      | zero => exact ⟨dom, by simp⟩
      | succ i =>
        obtain ⟨ty, hty⟩ := openPisAtFvars_fvar_idx hop' i (by omega)
        exact ⟨ty, by rw [show d + (i + 1) = d + 1 + i by omega]; simpa using hty⟩
    · exact nomatch hop
  | _ + 1, _, .bvar _, _, _, hop, _, _ | _ + 1, _, .fvar _ _, _, _, hop, _, _
  | _ + 1, _, .sort _, _, _, hop, _, _ | _ + 1, _, .const _ _, _, _, hop, _, _
  | _ + 1, _, .app _ _, _, _, hop, _, _ | _ + 1, _, .lam _ _ _, _, _, hop, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, hop, _, _ | _ + 1, _, .lit _, _, _, hop, _, _
  | _ + 1, _, .proj _ _ _, _, _, hop, _, _ => by simp [Ix.Kernel.openPisAtFvars] at hop

private def HoleTys {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (ψ : LevelParam → Nat) : List AnnotTerm :=
  (List.range spec.members.length).map fun m =>
    (mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ))).liftN m 0

private def Δh {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (ψ : LevelParam → Nat) : List AnnotTerm :=
  (HoleTys B ψ).reverse ++ (Params B ψ).reverse

private theorem Δh_length {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (B : FormerBundle u spec w) (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (ψ : LevelParam → Nat) :
    (Δh B ψ).length = spec.posCtx.hi := by
  obtain ⟨_, _, _, _, _, hlen0, _⟩ := B.syn_reads 0 h.k_pos ψ
  simp only [Δh, HoleTys, Params, UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
    UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs, List.length_append,
    List.length_reverse, List.length_map, List.length_range, List.length_take, List.length_nil, hlen0]
  omega

/-- Parameter + hole context framing and `CtxOkPrefix` at `u₁Dummy` for every `c.openedCur`. -/
private theorem openedCur_frame_ctxOkPrefix {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (ψ : LevelParam → Nat) :
    let ψ' := restrictLP spec.lps ψ
    (∀ p, p < spec.nP → ∃ ty, w.params[p]? = some (.fvar p ty) ∧
      Rules.Frame spec.posCtx.hi (.fvar p ty) ∧
      CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) (.fvar p ty)) ∧
    (∀ m, m < spec.members.length → ∃ synM instM bs s,
      w.memberSynTys[m]? = some synM ∧
      uInstPisWith w.params synM = some instM ∧
      w.holes[m]? = some (.fvar (spec.nP + m) instM) ∧
      instM.stripPis (spec.members.getD m default).nIdx = some (bs, .sort s) ∧
      (∀ φ, Level.eval φ s = Level.eval φ spec.resSort) ∧
      Expr.WScoped spec.nP instM ∧
      Rules.Frame spec.posCtx.hi (.fvar (spec.nP + m) instM) ∧
      CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) (.fvar (spec.nP + m) instM)) := by
  intro ψ'
  let env₁ := envAfterFormers spec env
  have hndMem : (spec.members.map (·.cv.name)).Nodup := members_names_nodup h.names_nodup
  have hndInfo : ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem
  have hmono : ∀ (e : Expr md) (d : Nat) (ea : AnnotTerm),
      ConstsBound env e →
      denoteMeta u.mp.base2.acval env ψ' d e = some ea →
      denoteMeta u₁.mp.base2.acval env₁ ψ' d e = some ea := by
    intro e d ea hcb hden
    rw [hac₁]
    exact denoteMeta_consInfos_mono (spec.members.map UniformBlockSpec.memberInfo)
      (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem)))
      (by simp [List.map_map, Function.comp_def, memberInfo_name])
      (fun c hc => by
        obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hc
        exact h.names_fresh _ (memberInfo_mem_blockInfos hmem))
      hndInfo
      (fun c hc tbl heq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact nomatch heq)
      ψ' d hcb hden
  have hhi : spec.posCtx.hi = spec.nP + spec.members.length := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs]
  have hΔlen : (Δh B ψ).length = spec.posCtx.hi := Δh_length B h ψ
  -- Step 1: parameter fvars from `syn0`
  obtain ⟨mem0, syn0, hmem0, hsyn0, hden0, hlen0, _, hwd0, _, hfv0, hlb0, hlps0, hres0⟩ :=
    B.syn_reads 0 h.k_pos ψ
  obtain ⟨rest0, hop0⟩ := h.params_open syn0 hsyn0
  have hden0₁ : denoteMeta u₁.mp.base2.acval env₁ ψ' 0 syn0 =
      some (mkPisAV ((B.abSyn 0 ψ).take spec.nP)
        (mkPisAV ((B.abSyn 0 ψ).drop spec.nP) (.sort (B.wSort ψ)))) := by
    rw [← mkPisAV_append, List.take_append_drop]
    exact hmono syn0 0 _ (constsBound_of_constsResolve _ hres0)
      (by rw [denoteMeta_restrictLP u.mp.base2 ψ 0 hlps0]; exact hden0)
  have hO0 : Opened u₁.mp.base2 ψ' spec.nP syn0 w.params rest0 (Params B ψ).reverse
      (mkPisAV ((B.abSyn 0 ψ).drop spec.nP) (.sort (B.wSort ψ))) :=
    opened_of_peel hop0 hfv0 hlb0 hden0₁ (by simp [hlen0]) (by
      rw [← mkPisAV_append, List.take_append_drop]; exact hwd0)
  have hParLen : (Params B ψ).length = spec.nP := by simp [Params, hlen0]
  have hParOk : ∀ p, p < spec.nP → ∃ ty, w.params[p]? = some (.fvar p ty) ∧
      Rules.Frame spec.nP (.fvar p ty) ∧
      CtxOkPrefix u₁.mp.base2 ψ' spec.nP (Params B ψ).reverse (.fvar p ty) := by
    intro p hp
    obtain ⟨ty, hgetP⟩ := openPisAtFvars_fvar_idx hop0 p hp
    simp only [Nat.zero_add] at hgetP
    obtain ⟨_, hwsP, hlbP, hLP, hleafP⟩ := hO0.var p (.fvar p ty) hgetP
    simp only [Expr.fvarTypeD] at hwsP hlbP hLP hleafP
    have hfrP : Rules.Frame spec.nP (.fvar p ty) := by
      refine ⟨by simp only [Expr.WScoped]; exact ⟨hp, hwsP⟩, rfl, fun l hl => ?_⟩
      simp only [Expr.fvarLeaves, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hlbP
      · exact hLP l hl
    have hcpP : CtxOkPrefix u₁.mp.base2 ψ' spec.nP (Params B ψ).reverse (.fvar p ty) := by
      refine ⟨by simp [hParLen], fun l hl => ?_⟩
      have hmemW : Expr.fvar l.1 l.2 ∈ w.params := by
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact List.mem_of_getElem? hgetP
        · exact hleafP l hl
      obtain ⟨q, hqLt, hqGet⟩ := List.getElem_of_mem hmemW
      have hqLt' : q < spec.nP := by rwa [h.params_len] at hqLt
      obtain ⟨tyq, htyq⟩ := openPisAtFvars_fvar_idx hop0 q hqLt'
      simp only [Nat.zero_add] at htyq
      have hqEq : w.params[q] = .fvar q tyq :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem hqLt, htyq])
      rw [hqEq] at hqGet
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (l.1, l.2) = (q, tyq) from by
        have := Expr.fvar.inj hqGet; exact Prod.ext this.1.symm this.2.symm)
      obtain ⟨_, hwsQ, _, _, _⟩ := hO0.var l.1 (.fvar l.1 l.2) htyq
      have hdomQ := hO0.doms l.1 (.fvar l.1 l.2) htyq
      simp only [Expr.fvarTypeD] at hwsQ hdomQ
      have hgetQ : (Params B ψ).reverse[spec.nP - 1 - l.1]? =
          some ((Params B ψ).reverse.getD (spec.nP - 1 - l.1) default) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_reverse, hParLen]; omega)]; rfl
      exact ⟨hqLt', hwsQ, _, hdomQ, hgetQ, fun σ hσ => hO0.okΓ l.1 hqLt' σ hσ⟩
    exact ⟨ty, hgetP, hfrP, hcpP⟩
  have hParFull : ∀ p, p < spec.nP → ∃ ty, w.params[p]? = some (.fvar p ty) ∧
      Rules.Frame spec.posCtx.hi (.fvar p ty) ∧
      CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) (.fvar p ty) := by
    intro p hp
    obtain ⟨ty, hget, hfr, hcp⟩ := hParOk p hp
    have hwk := hcp.weaken_append (HoleTys B ψ).reverse
    have hhl : (HoleTys B ψ).reverse.length = spec.members.length := by simp [HoleTys]
    rw [hhl, ← hhi] at hwk
    exact ⟨ty, hget, ⟨hfr.1.mono (by omega), hfr.2.1, hfr.2.2⟩, hwk⟩
  -- Step 2: hole fvars from `holes_ok` + `synM`
  refine ⟨hParFull, fun m hm => ?_⟩
  obtain ⟨synM, instM, hsynM, hinstM, hholeM⟩ := h.holes_ok m hm
  obtain ⟨mem, synM', _, bsM, sM, tqM, hmem, hsynM', _, _, _, hstripM, hsEqM, hopTqM, _, _⟩ :=
    h.formers_ok m hm
  obtain rfl := Option.some.inj (hsynM.symm.trans hsynM')
  obtain ⟨mem', synM'', hmem', hsynM'', hdenM, hlenM, _, hwdM, _, hfvM, hlbM, hlpsM, hresM⟩ :=
    B.syn_reads m hm ψ
  obtain rfl := Option.some.inj (hmem.symm.trans hmem')
  obtain rfl := Option.some.inj (hsynM.symm.trans hsynM'')
  have hgetMem : spec.members.getD m default = mem := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
  obtain ⟨bsI, hstripInst⟩ := stripPis_uInstPisWith (by rw [h.params_len]; exact hstripM) hinstM
  have hpFrN : ∀ a ∈ w.params, Rules.Frame spec.nP a := fun a ha => by
    obtain ⟨p, hpLt, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ty, hget, hfr, _⟩ := hParOk p (by rwa [← h.params_len])
    have heq : w.params[p] = .fvar p ty := Option.some.inj (by rw [← List.getElem?_eq_getElem hpLt, hget])
    rwa [heq]
  have hpCPN : ∀ a ∈ w.params, CtxOkPrefix u₁.mp.base2 ψ' spec.nP (Params B ψ).reverse a := fun a ha => by
    obtain ⟨p, hpLt, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ty, hget, _, hcp⟩ := hParOk p (by rwa [← h.params_len])
    have heq : w.params[p] = .fvar p ty := Option.some.inj (by rw [← List.getElem?_eq_getElem hpLt, hget])
    rwa [heq]
  have hfrSynM : Rules.Frame spec.nP synM :=
    ⟨Expr.WScoped.of_not_hasFvar hfvM, hlbM,
     fun l hl => by rw [fvarLeaves_eq_nil_of_not_hasFvar hfvM] at hl; exact nomatch hl⟩
  have hfrInst : Rules.Frame spec.nP instM := uInstPisWith_frame w.params hinstM hfrSynM hpFrN
  have hcpInstN : CtxOkPrefix u₁.mp.base2 ψ' spec.nP (Params B ψ).reverse instM := by
    refine ⟨by simp [hParLen], fun l hl => ?_⟩
    rcases uInstPisWith_fvarLeaves w.params hinstM l hl with h1 | ⟨a, ha, h1⟩
    · rw [fvarLeaves_eq_nil_of_not_hasFvar hfvM] at h1; exact nomatch h1
    · exact (hpCPN a ha).2 l h1
  -- `denoteMeta u₁ ... spec.nP instM = some (mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ)))`
  obtain ⟨fvsPM, restPM, _, hopPM, _, _, _, _⟩ := openPisAtFvars_add_inv hopTqM
  have heqFvar : ExprEqFvarTy instM restPM :=
    uInstPisWith_exprEqFvarTy_openPisAtFvars spec.nP 0 (.refl synM) h.params_len
      (fun i hi => by
        obtain ⟨ty, hget, _, _⟩ := hParOk i hi
        exact ⟨ty, by simpa using hget⟩)
      hinstM hopPM
  have hdenM₁ : denoteMeta u₁.mp.base2.acval env₁ ψ' 0 synM =
      some (mkPisAV (B.abSyn m ψ) (.sort (B.wSort ψ))) :=
    hmono synM 0 _ (constsBound_of_constsResolve _ hresM)
      (by rw [denoteMeta_restrictLP u.mp.base2 ψ 0 hlpsM]; exact hdenM)
  obtain ⟨abPM, bPM, hstPM, hdenRestPM, _, _⟩ := denoteMeta_openPis spec.nP hopPM hdenM₁
  have hsplitSyn : B.abSyn m ψ = (B.abSyn m ψ).take spec.nP ++ (B.abSyn m ψ).drop spec.nP :=
    (List.take_append_drop _ _).symm
  have hstOwn : stripPisAV spec.nP (mkPisAV (B.abSyn m ψ) (.sort (B.wSort ψ))) =
      some ((B.abSyn m ψ).take spec.nP, mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ))) := by
    have h1 := stripPisAV_mkPisAV ((B.abSyn m ψ).take spec.nP)
      (mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ)))
    rw [← mkPisAV_append, ← hsplitSyn, List.length_take, hlenM,
      show min spec.nP (spec.nP + mem.nIdx) = spec.nP by omega] at h1
    exact h1
  have hbPM : bPM = mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ)) :=
    (Prod.mk.inj (Option.some.inj (hstPM.symm.trans hstOwn))).2
  rw [hbPM] at hdenRestPM
  have hdenInstN : denoteMeta u₁.mp.base2.acval env₁ ψ' spec.nP instM =
      some (mkPisAV ((B.abSyn m ψ).drop spec.nP) (.sort (B.wSort ψ))) := by
    rw [denoteMeta_eq_of_exprEqFvarTy spec.nP heqFvar]
    simpa only [Nat.zero_add] using hdenRestPM
  have hdenInstM : denoteMeta u₁.mp.base2.acval env₁ ψ' (spec.nP + m) instM =
      some ((HoleTys B ψ).getD m default) := by
    have h1 := denoteMeta_weaken_add u₁.mp.base2 (φ := ψ') m hfrInst.1
    rw [hdenInstN] at h1
    simpa [HoleTys, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm] using h1
  have hcpInstHi : CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) instM := by
    have hwk := hcpInstN.weaken_append (HoleTys B ψ).reverse
    have hhl : (HoleTys B ψ).reverse.length = spec.members.length := by simp [HoleTys]
    rwa [hhl, ← hhi] at hwk
  refine ⟨synM, instM, bsI, sM, hsynM, hinstM, hholeM, by rwa [hgetMem], hsEqM, hfrInst.1,
    ⟨by simp only [Expr.WScoped]; exact ⟨by omega, hfrInst.1.mono (by omega)⟩, rfl, fun l hl => ?_⟩,
    ⟨hΔlen, fun l hl => ?_⟩⟩
  · simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact hfrInst.2.1
    · exact hfrInst.2.2 l hl
  · simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hl
    · refine ⟨by omega, hfrInst.1.mono (by omega), (HoleTys B ψ).getD m default, hdenInstM, ?_, ?_⟩
      · dsimp only
        have hhl0 : (HoleTys B ψ).length = spec.members.length := by simp [HoleTys]
        have hhl : (HoleTys B ψ).reverse.length = spec.members.length := by simp [HoleTys]
        rw [Δh, List.getElem?_append_left (by omega)]
        rw [List.getElem?_reverse (by omega)]
        simp only [HoleTys, List.length_map, List.length_range, List.getElem?_map,
          List.getElem?_range (show spec.members.length - 1 - (spec.posCtx.hi - 1 - (spec.nP + m)) < spec.members.length by omega)]
        have hpos : spec.members.length - 1 - (spec.posCtx.hi - 1 - (spec.nP + m)) = m := by omega
        rw [hpos, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
        rfl
      · intro τ hτ
        have hdrop : ((Δh B ψ).drop (spec.posCtx.hi - (spec.nP + m))).drop m = (Params B ψ).reverse := by
          have hhl : (HoleTys B ψ).reverse.length = spec.members.length := by simp [HoleTys]
          rw [List.drop_drop, show spec.posCtx.hi - (spec.nP + m) + m = (HoleTys B ψ).reverse.length by omega]
          exact List.drop_left
        have hsatP : Sat V (Params B ψ).reverse (shiftFrame m τ) := by
          rw [← hdrop]; exact sat_drop hτ
        have hsatM : Sat V (((B.abSyn m ψ).take spec.nP).map (·.2.2)).reverse (shiftFrame m τ) :=
          (B.params_agree m hm ψ (shiftFrame m τ)).mp hsatP
        have hspM : SpineFit (shiftE spec.nP 0 (shiftFrame m τ))
            (((B.abSyn m ψ).take spec.nP).map (·.2.2)) (Semantics.frameIdx spec.nP (shiftFrame m τ)) := by
          have h1 := spineFit_frameIdx_of_sat hsatM
          have hlen1 : (((B.abSyn m ψ).take spec.nP).map (·.2.2)).length = spec.nP := by simp [hlenM]
          rwa [hlen1] at h1
        have hlenFr : (Semantics.frameIdx spec.nP (shiftFrame m τ)).length = spec.nP := by
          simp [Semantics.frameIdx]
        have hwdD := wellDenotedV_mkPisAV_drop (as := Semantics.frameIdx spec.nP (shiftFrame m τ))
          (by rw [hlenFr, hlenM]; omega) (hwdM (shiftE spec.nP 0 (shiftFrame m τ)))
          (by rw [hlenFr]; exact hspM)
        rw [hlenFr, consList_frameIdx] at hwdD
        have hsh : shiftE m 0 τ = shiftFrame m τ := by funext idx; simp [shiftE, shiftFrame]
        simp only [HoleTys, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
          Option.map_some, Option.getD_some]
        exact ⟨by rw [WellDenoted_liftN, hsh]; exact hwdD.1,
               by rw [AnnotValid_liftN, hsh]; exact hwdD.2⟩
    · exact hcpInstHi.2 l hl

/-- Satisfiability of `Δh B ψ` at any hole frame `consList ((List.range k).map holeVal) ρp`
built from `X ∈ InTupleSpace`. -/
private theorem sat_Δh_of_inTupleSpace {env env₂ : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (_h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    {ψ : LevelParam → Nat} {ρp : Nat → V} {X : Nat → V}
    (hρp : Sat V (Params B ψ).reverse ρp)
    (hX : InTupleSpace (B.wSort ψ) spec.members.length
      (fun c => idxSet (uComp spec c ψ) ρp (IdsMem B c ψ)) X)
    (hIdEq : ∀ m, m < spec.members.length →
      (∀ vs, SpineFit ρp (IdsMem B m ψ) vs ↔ SpineFit ρp (IdsSyn B m ψ) vs) ∧
      (∀ g : List V → V, holeFam ρp (IdsMem B m ψ) g = holeFam ρp (IdsSyn B m ψ) g)) :
    let holeVal := fun m => holeFam ρp (IdsMem B m ψ) fun vs => app (X m) (tupW (uComp spec m ψ) vs)
    Sat V (Δh B ψ) (consList ((List.range spec.members.length).map holeVal) ρp) := by
  intro holeVal
  have hmemHole : ∀ m, m < spec.members.length →
      holeVal m ∈ˢ interp V (consList ((List.range m).map holeVal) ρp) ((HoleTys B ψ).getD m default) := by
    intro m hm
    obtain ⟨_, _, _, _, _, _, hbitsS, _, _, _, _, _, _⟩ := B.syn_reads m hm ψ
    have hsh : shiftE m 0 (consList ((List.range m).map holeVal) ρp) = ρp := by
      simpa using shiftE_consList ((List.range m).map holeVal) ρp
    simp only [HoleTys, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
      Option.map_some, Option.getD_some]
    rw [interp_liftN, hsh]
    change holeFam ρp (IdsMem B m ψ) _ ∈ˢ _
    rw [(hIdEq m hm).2]
    refine holeFam_mem_mkPisAV (fun d hd => hbitsS d (List.mem_of_mem_drop hd)) fun vs hfit => ?_
    exact famSpace_app (hX m hm) (tupW_mem ((hIdEq m hm).1 vs |>.mpr hfit))
  have go : ∀ n, n ≤ spec.members.length →
      Sat V (((HoleTys B ψ).take n).reverse ++ (Params B ψ).reverse)
        (consList ((List.range n).map holeVal) ρp) := by
    intro n
    induction n with
    | zero => intro _; simpa [consList] using hρp
    | succ n ih =>
      intro hn
      have hih := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, consList_append,
        consList_cons, consList_nil]
      have htake : (HoleTys B ψ).take (n + 1) = (HoleTys B ψ).take n ++ [(HoleTys B ψ).getD n default] := by
        have hlenH : (HoleTys B ψ).length = spec.members.length := by simp [HoleTys]
        rw [List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append]
      exact Sat_cons V hih (hmemHole n (by omega))
  have hfull := go spec.members.length (Nat.le_refl _)
  have htakeAll : (HoleTys B ψ).take spec.members.length = HoleTys B ψ :=
    List.take_of_length_le (by simp [HoleTys])
  rwa [htakeAll] at hfull

/-! ### `PosTeleD` graded walk + Arm 1 & Arm 2 `TeleSmallSat` -/

private theorem teleSmallSat_zero :
    ∀ (Δ Fs : List AnnotTerm), TeleSmallSat V 0 Δ Fs
  | _, [] => trivial
  | Δ, F :: Fs => ⟨fun _ _ h0 => absurd rfl h0, teleSmallSat_zero (F :: Δ) Fs⟩

private theorem teleSmallSat_of_sat_bound {wSort : Nat} :
    ∀ (Δ Fs : List AnnotTerm),
      (∀ k, k < Fs.length → ∀ ρ : Nat → V, Sat V ((Fs.take k).reverse ++ Δ) ρ →
        SmallAt wSort (interp V ρ (Fs.getD k default))) →
      TeleSmallSat V wSort Δ Fs
  | _, [], _ => trivial
  | Δ, F :: Fs, hall =>
    ⟨fun ρ hρ => by simpa using hall 0 (by simp) ρ (by simpa using hρ),
     teleSmallSat_of_sat_bound (F :: Δ) Fs fun k hk ρ hρ => by
       have := hall (k + 1) (by simp; omega) ρ (by
         simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hρ)
       simpa using this⟩

/-- Extended `posTeleD_redJ`: returns `openPisAtFvars`, exact head `.bvar`, `FieldsEqOn`,
per-field `WellDenotedV`, `FieldsBelow`, and result-app `WellDenotedV` in one pass. -/
private theorem posTeleD_open_and_graded {J : JudgementsW md} {env : Env md} {m : EnvModel V env}
    {φ : LevelParam → Nat} (hJ : JudgeSoundW J m) {ctx : PosCtx md} {base : Nat} :
    ∀ {nF j mm : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)},
      PosTeleD J env ctx base nF j cur ords nfs mm resArgs →
      Rules.Frame (base + j) cur →
      ∀ {Δa : List AnnotTerm} {cura : AnnotTerm},
        CtxOk m φ (base + j) Δa cur →
        denoteMeta m.acval env φ (base + j) cur = some cura →
        Rules.Graded V Δa cura →
        ∃ (ab : List (Nat × Nat × AnnotTerm)) (domAs nfAs resAs : List AnnotTerm)
          (fvs : List (Expr md)) (hty : Expr md),
          cura = mkPisAV ab (AnnotTerm.mkAppN (.bvar (base + j + nF - 1 - (ctx.nP + mm))) resAs) ∧
          Ix.Kernel.openPisAtFvars nF cur (base + j) =
            some (fvs, Expr.mkAppN (.fvar (ctx.nP + mm) hty) resArgs) ∧
          (∀ k a, fvs[k]? = some a →
            denoteMeta m.acval env φ (base + j + k) a.fvarTypeD = some (ab.getD k default).2.2) ∧
          ab.map (·.2.2) = domAs ∧
          domAs.length = nF ∧ nfAs.length = nF ∧
          resAs.length = ctx.holeAr mm ∧
          FieldsEqOn V Δa domAs nfAs ∧
          (∀ i, i < nF → ∀ σ : Nat → V, Sat V ((nfAs.take i).reverse ++ Δa) σ →
            WellDenotedV V σ (nfAs.getD i default)) ∧
          FieldsBelow (base + j) nfAs ∧
          (∀ i, i < nF → ∃ nf nfa,
            nfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
            denoteMeta m.acval env φ (base + j + i) nf = some nfa ∧
            Rules.Frame (base + j + i) nf ∧
            CtxOk m φ (base + j + i) ((nfAs.take i).reverse ++ Δa) nf) ∧
          DenoteMetaSpine m.acval env φ (base + j + nF) resArgs resAs ∧
          (∀ a ∈ resArgs, Expr.WScoped (base + j + nF) a) ∧
          (∀ r ∈ resAs, Term.bvarsBelow (base + j + nF) r.erase) ∧
          (∀ σ : Nat → V, Sat V (nfAs.reverse ++ Δa) σ →
            WellDenotedV V σ (AnnotTerm.mkAppN (.bvar (base + j + nF - 1 - (ctx.nP + mm))) resAs)) := by
  intro nF j mm cur ords nfs resArgs ht
  match ht with
  | .nil (hty := hty) (resArgs := resArgs) hmm hlen _ =>
    intro hfr Δa cura _ hcur hg
    obtain ⟨hdB, as, hhd, has, rfl⟩ := denoteMeta_mkAppN_inv hcur
    rw [denoteMeta_fvar, Option.some.injEq] at hhd
    subst hhd
    have hwsArgs : ∀ a ∈ resArgs, Expr.WScoped (base + j) a := by
      have go : ∀ {f : Expr md} {xs : List (Expr md)},
          Expr.WScoped (base + j) (Expr.mkAppN f xs) → ∀ a ∈ xs, Expr.WScoped (base + j) a := by
        intro f xs
        induction xs generalizing f with
        | nil => intro _ _ ha; exact nomatch ha
        | cons x xs ih =>
          intro hws a ha
          dsimp only [Expr.mkAppN] at hws
          rcases List.mem_cons.mp ha with rfl | ha'
          · have hfx : Expr.WScoped (base + j) (.app f a) := by
              have go2 : ∀ {g : Expr md} {ys : List (Expr md)},
                  Expr.WScoped (base + j) (Expr.mkAppN g ys) → Expr.WScoped (base + j) g := by
                intro g ys
                induction ys generalizing g with
                | nil => exact id
                | cons y ys ihy =>
                  intro h2; exact (by simpa only [Expr.WScoped] using ihy h2 : Expr.WScoped (base + j) g ∧ _).1
              exact go2 hws
            exact (by simpa only [Expr.WScoped] using hfx : _ ∧ Expr.WScoped (base + j) a).2
          · exact ih hws a ha'
      exact go hfr.1
    have hlbArgs : ∀ a ∈ resArgs, a.looseBVarsBounded 0 = true := by
      have go : ∀ {f : Expr md} {xs : List (Expr md)},
          (Expr.mkAppN f xs).looseBVarsBounded 0 = true → ∀ a ∈ xs, a.looseBVarsBounded 0 = true := by
        intro f xs
        induction xs generalizing f with
        | nil => intro _ _ ha; exact nomatch ha
        | cons x xs ih =>
          intro hlb a ha
          dsimp only [Expr.mkAppN] at hlb
          rcases List.mem_cons.mp ha with rfl | ha'
          · have hfx : (Expr.app f a).looseBVarsBounded 0 = true := by
              have go2 : ∀ {g : Expr md} {ys : List (Expr md)},
                  (Expr.mkAppN g ys).looseBVarsBounded 0 = true → g.looseBVarsBounded 0 = true := by
                intro g ys
                induction ys generalizing g with
                | nil => exact id
                | cons y ys ihy =>
                  intro h2
                  exact (by simpa only [Expr.looseBVarsBounded, Bool.and_eq_true] using ihy h2 : _ ∧ _).1
              exact go2 hlb
            exact (by simpa only [Expr.looseBVarsBounded, Bool.and_eq_true] using hfx : _ ∧ _).2
          · exact ih hlb a ha'
      exact go hfr.2.1
    have hresBel : ∀ r ∈ as, Term.bvarsBelow (base + j) r.erase := by
      have go : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
          DenoteMetaSpine m.acval env φ (base + j) xs ys →
          (∀ a ∈ xs, Expr.WScoped (base + j) a) →
          (∀ a ∈ xs, a.looseBVarsBounded 0 = true) →
          ∀ r ∈ ys, Term.bvarsBelow (base + j) r.erase := by
        intro xs ys hsp
        induction hsp with
        | nil => intro _ _ _ hr; exact nomatch hr
        | cons h1 _ ih =>
          intro hws' hlb' r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact denote_bvarsBelow m.cval_closed (base + j) _ (hws' _ (.head _)) (hlb' _ (.head _))
              (denoteMeta_erase m.acval_erase (base + j) _ h1)
          · exact ih (fun a ha => hws' a (.tail _ ha)) (fun a ha => hlb' a (.tail _ ha)) r hr'
      exact go has hwsArgs hlbArgs
    refine ⟨[], [], [], as, [], hty, by simp [mkPisAV], rfl, (fun _ _ h => nomatch h),
      rfl, rfl, rfl, by rw [← denoteMetaSpine_length_eq has, hlen], trivial,
      (fun _ hi => by omega), trivial, (fun _ hi => by omega), by simpa using has,
      by simpa using hwsArgs, by simpa using hresBel,
      fun σ hσ => by simpa using hg σ (by simpa using hσ)⟩
  | .cons (nF := nF') (dom := dom) (body := body) (domNf := domNf) (mb := mb)
      (ord := ord) (ords := ords) (restNfs := restNfs) (resArgs := resArgs) hfd _ _ hrest =>
    intro hfr Δa cura hC hcur hg
    obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hcur
    have hCDom : CtxOk m φ (base + j) Δa dom :=
      hC.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hCBody : CtxOk m φ (base + j) Δa body :=
      hC.of_subset fun l hl => by simp [Expr.fvarLeaves, hl]
    have hwsP : Expr.WScoped (base + j) dom ∧ Expr.WScoped (base + j) body := by
      simpa only [Expr.WScoped] using hfr.1
    have hfrDom : Rules.Frame (base + j) dom :=
      ⟨hwsP.1, ((Bool.and_eq_true _ _).mp hfr.2.1).1,
       fun l hl => hfr.2.2 l (by simp [Expr.fvarLeaves, hl])⟩
    have hgDom : Rules.Graded V Δa da := fun ρ hρ =>
      ⟨((WellDenoted_pi V ρ _ _ da ba).mp (hg ρ hρ).1).1,
       ((AnnotValid_pi V ρ _ _ da ba).mp (hg ρ hρ).2).1⟩
    have hgBody : Rules.Graded V (da :: Δa) ba := fun ρ hρ => by
      have h0 : ρ 0 ∈ˢ interp V (fun k => ρ (k + 1)) da := by
        have := hρ 0 da rfl; simpa using this
      have htl : Sat V Δa (fun k => ρ (k + 1)) := Sat_tail hρ
      have hcons : cons (ρ 0) (fun k => ρ (k + 1)) = ρ := by funext i; cases i <;> rfl
      have h1 := ((WellDenoted_pi V _ _ _ da ba).mp (hg _ htl).1).2 (ρ 0) h0
      have h2 := ((AnnotValid_pi V _ _ _ da ba).mp (hg _ htl).2).2.1 (ρ 0) h0
      rw [hcons] at h1 h2; exact ⟨h1, h2⟩
    have hfrOpen : Rules.Frame (base + (j + 1)) (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      refine ⟨hwsP.1.instantiate1 0 hwsP.2,
        Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 ((Bool.and_eq_true _ _).mp hfr.2.1).2, ?_⟩
      intro l hl
      rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
      · exact hfr.2.2 l (by simp [Expr.fvarLeaves, hl'])
      · simp only [Expr.fvarLeaves, List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact hfrDom.2.1
        · exact hfr.2.2 l (by simp [Expr.fvarLeaves, hl'])
    have hCOpen : CtxOk m φ (base + (j + 1)) (da :: Δa)
        (body.instantiate1 (.fvar (base + j) dom)) := by
      rw [show base + (j + 1) = base + j + 1 by omega]
      exact CtxOk.open hCBody hCDom hda hgDom
    have hba' : denoteMeta m.acval env φ (base + (j + 1))
        (body.instantiate1 (.fvar (base + j) dom)) = some ba := by
      rwa [show base + (j + 1) = base + j + 1 by omega]
    obtain ⟨hfrNf, hsubNf, dnfa, hdnfa, hgNf, heqDom⟩ := posFieldD_redJ hJ hfd hfrDom hCDom hda hgDom
    have hCNf : CtxOk m φ (base + j) Δa domNf := hCDom.of_subset hsubNf
    have hdnfaBel : Term.bvarsBelow (base + j) dnfa.erase :=
      denote_bvarsBelow m.cval_closed (base + j) domNf hfrNf.1 hfrNf.2.1
        (denoteMeta_erase m.acval_erase (base + j) domNf hdnfa)
    obtain ⟨abRest, domAs, nfAs, resAs, fvsRest, hty, hbaEq, hopRest, hreadRest, hmapRest,
        hlenD, hlenN, hlenR, hfeq, hwdRest, hbelRest, hstep, hresSp, hresWs, hresBel, hresWd⟩ :=
      posTeleD_open_and_graded hJ hrest hfrOpen hCOpen hba' hgBody
    have hiffCons : ∀ σ : Nat → V, Sat V (dnfa :: Δa) σ ↔ Sat V (da :: Δa) σ :=
      fun _ => ⟨sat_cons_congr fun τ hτ => (heqDom τ hτ).symm, sat_cons_congr heqDom⟩
    have hiffApp : ∀ (pre : List AnnotTerm) (σ : Nat → V),
        Sat V (pre ++ dnfa :: Δa) σ ↔ Sat V (pre ++ da :: Δa) σ := by
      intro pre
      induction pre with
      | nil => exact hiffCons
      | cons P pre ihp =>
        intro σ
        have hcons : cons (σ 0) (fun k => σ (k + 1)) = σ := by funext i; cases i <;> rfl
        constructor
        · intro hs
          have h1 := Sat_cons V ((ihp _).mp (Sat_tail hs)) (by simpa using hs 0 P rfl)
          rwa [hcons] at h1
        · intro hs
          have h1 := Sat_cons V ((ihp _).mpr (Sat_tail hs)) (by simpa using hs 0 P rfl)
          rwa [hcons] at h1
    have hCtxSwap : ∀ (d' : Nat) (pre : List AnnotTerm) (e' : Expr md),
        CtxOk m φ d' (pre ++ da :: Δa) e' → CtxOk m φ d' (pre ++ dnfa :: Δa) e' := by
      intro d' pre e' hCe
      refine ⟨by simpa [List.length_append] using hCe.1, fun l hl => ?_⟩
      obtain ⟨hlt, hfb, A', B', hd', hget, heq', hwd'⟩ := hCe.2 l hl
      by_cases hpos : d' - 1 - l.1 = pre.length
      · have hB : B' = da := by
          rw [hpos, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at hget
          exact hget.symm
        subst hB
        refine ⟨hlt, hfb, A', dnfa, hd', by
          rw [hpos, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
          fun σ hσ => ?_, fun σ hσ => hwd' σ ((hiffApp pre σ).mp hσ)⟩
        have hsatD : Sat V Δa (shiftFrame (pre.length + 1) σ) := by
          have hsd := sat_drop (Δ := pre ++ dnfa :: Δa) (k := pre.length + 1) hσ
          have hdrop : (pre ++ dnfa :: Δa).drop (pre.length + 1) = Δa := by
            rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append,
              show pre.length + 1 - pre.length = 1 by omega]; rfl
          rwa [hdrop] at hsd
        rw [heq' σ ((hiffApp pre σ).mp hσ), hpos]
        exact heqDom _ hsatD
      · refine ⟨hlt, hfb, A', B', hd', ?_,
          fun σ hσ => heq' σ ((hiffApp pre σ).mp hσ),
          fun σ hσ => hwd' σ ((hiffApp pre σ).mp hσ)⟩
        by_cases hltP : d' - 1 - l.1 < pre.length
        · rw [List.getElem?_append_left hltP] at hget ⊢; exact hget
        · have hgt : pre.length < d' - 1 - l.1 := by omega
          rw [List.getElem?_append_right (by omega)] at hget ⊢
          have hsub : d' - 1 - l.1 - pre.length = (d' - 1 - l.1 - pre.length - 1) + 1 := by omega
          rw [hsub] at hget ⊢
          exact hget
    refine ⟨(0, pwBit φ mb.pw, da) :: abRest, da :: domAs, dnfa :: nfAs, resAs,
      .fvar (base + j) dom :: fvsRest, hty, ?_, ?_, ?_, by simp [hmapRest],
      by simp [hlenD], by simp [hlenN], hlenR, ⟨heqDom, hfeq⟩, ?_,
      ⟨hdnfaBel, by rwa [show base + j + 1 = base + (j + 1) by omega]⟩, ?_,
      by rwa [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega],
      by rwa [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega],
      by rwa [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega], ?_⟩
    · simp only [mkPisAV, hbaEq, show base + (j + 1) + nF' = base + j + (nF' + 1) by omega]
    · simp only [Ix.Kernel.openPisAtFvars]
      rw [show base + j + 1 = base + (j + 1) by omega, hopRest]
    · intro k a hka
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hka
        subst hka; simpa [Expr.fvarTypeD] using hda
      | succ k =>
        have h1 := hreadRest k a (by simpa using hka)
        rw [show base + (j + 1) + k = base + j + (k + 1) by omega] at h1
        simpa using h1
    · intro i hi σ hσ
      cases i with
      | zero => exact hgNf σ (by simpa using hσ)
      | succ i =>
        have hσ' : Sat V ((nfAs.take i).reverse ++ da :: Δa) σ :=
          (hiffApp (nfAs.take i).reverse σ).mp (by
            simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hσ)
        simpa using hwdRest i (by omega) σ hσ'
    · intro i hi
      cases i with
      | zero => exact ⟨domNf, dnfa, rfl, rfl, by simpa using hdnfa, by simpa using hfrNf, by simpa using hCNf⟩
      | succ i =>
        obtain ⟨nf, nfa, h1, h2, h3, h4, h5⟩ := hstep i (by omega)
        refine ⟨nf, nfa, by simpa using h1, by simpa using h2,
          by rwa [show base + j + (i + 1) = base + (j + 1) + i by omega],
          by rwa [show base + j + (i + 1) = base + (j + 1) + i by omega], ?_⟩
        rw [show base + j + (i + 1) = base + (j + 1) + i by omega]
        simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using
          hCtxSwap (base + (j + 1) + i) (nfAs.take i).reverse nf h5
    · intro σ hσ
      have hσ' : Sat V (nfAs.reverse ++ da :: Δa) σ :=
        (hiffApp nfAs.reverse σ).mp (by simpa [List.reverse_cons, List.append_assoc] using hσ)
      have h1 := hresWd σ hσ'
      rwa [show base + (j + 1) + nF' = base + j + (nF' + 1) by omega] at h1

/-- Arm-2 syntactic inversion: inferring `Expr.mkAppN (.fvar idx hty) args` when `hty` strips
`args.length` Pis to `.sort s` yields `.sort s` identically (via `Rules.Red.rigid`). -/
private theorem infer_mkAppN_stripPis_sort {env : Env md} {d : Nat} :
    ∀ {args : List (Expr md)} {f t : Expr md} {s : Level},
      (∀ tf, Rules.Infer env .full d f tf → ∃ bs, tf.stripPis args.length = some (bs, .sort s)) →
      Rules.Infer env .full d (Expr.mkAppN f args) t →
      t = .sort s
  | [], _, t, s, hf, hinf => by
    obtain ⟨bs, hst⟩ := hf t hinf
    cases t <;> simp [Expr.stripPis] at hst
    exact congrArg Expr.sort hst.2
  | a :: as, f, t, s, hf, hinf => by
    refine infer_mkAppN_stripPis_sort (args := as) (f := .app f a) (s := s) ?_ hinf
    intro t1 h1
    obtain ⟨tf, ty, body, mt, ta, htf, hred, _, _, rfl⟩ := Rules.Infer.app_inv h1
    obtain ⟨bs, hst⟩ := hf tf htf
    cases tf with
    | forallE ty0 body0 mt0 =>
      simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs0, _⟩, hst0, heq⟩ := hst
      cases heq
      have hrig := Rules.Red.rigid hred rfl
      obtain ⟨_, rfl, _⟩ := Expr.forallE.inj hrig
      exact stripPis_instantiate1 (a := a) (k := 0) hst0
    | _ => simp [Expr.stripPis] at hst

private def retypeFV (d : Nat) (dom : Expr md) : Expr md → Expr md :=
  uReplaceFVars fun j => if j == d then some (.fvar d dom) else none

private theorem retypeFV_eq_inst_abs (d : Nat) (dom : Expr md) :
    ∀ (e : Expr md) (k : Nat), e.looseBVarsBounded k = true →
      (e.abstract1 d k).instantiate1 (.fvar d dom) k = retypeFV d dom e
  | .bvar i, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars,
      show i ≠ k by omega, show ¬ (i > k) by omega, ite_false]
  | .fvar j ty, k, _ => by
    simp only [Expr.abstract1, retypeFV, uReplaceFVars]
    by_cases hjd : j = d
    · subst hjd; simp
    · have hbeq : (j == d) = false := beq_false_of_ne hjd
      simp [hjd, hbeq]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [retypeFV_eq_inst_abs d dom f k h.1, retypeFV_eq_inst_abs d dom a k h.2]; rfl
  | .lam t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [retypeFV_eq_inst_abs d dom t k h.1, retypeFV_eq_inst_abs d dom b (k + 1) h.2]; rfl
  | .forallE t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [retypeFV_eq_inst_abs d dom t k h.1, retypeFV_eq_inst_abs d dom b (k + 1) h.2]; rfl
  | .letE t v b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [retypeFV_eq_inst_abs d dom t k h.1.1, retypeFV_eq_inst_abs d dom v k h.1.2,
      retypeFV_eq_inst_abs d dom b (k + 1) h.2]; rfl
  | .proj _ _ e, k, h => by
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [retypeFV_eq_inst_abs d dom e k h]; rfl

private theorem inst_abs_abs_comm {d d' : Nat} (hne : d ≠ d') (dom : Expr md) :
    ∀ (e : Expr md) (j k : Nat), e.looseBVarsBounded j = true →
      ((e.abstract1 d' j).abstract1 d (k + 1 + j)).instantiate1 (.fvar d dom) (k + 1 + j) =
      (retypeFV d dom e).abstract1 d' j
  | .bvar i, j, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars,
      show i ≠ k + 1 + j by omega, show ¬ (i > k + 1 + j) by omega, ite_false]
  | .fvar idx ty, j, k, _ => by
    by_cases h1 : idx = d'
    · subst h1
      have hbeq : (idx == d) = false := beq_false_of_ne hne.symm
      simp [Expr.abstract1, retypeFV, uReplaceFVars, hbeq, show ¬ (j > k + 1 + j) by omega]
    · by_cases h2 : idx = d
      · subst h2
        simp [Expr.abstract1, retypeFV, uReplaceFVars, hne]
      · have hbeq2 : (idx == d) = false := beq_false_of_ne h2
        simp [Expr.abstract1, retypeFV, uReplaceFVars, h1, h2, hbeq2]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, j, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [inst_abs_abs_comm hne dom f j k h.1, inst_abs_abs_comm hne dom a j k h.2]; rfl
  | .lam t b _, j, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [inst_abs_abs_comm hne dom t j k h.1,
      show k + 1 + j + 1 = k + 1 + (j + 1) by omega,
      inst_abs_abs_comm hne dom b (j + 1) k h.2]; rfl
  | .forallE t b _, j, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [inst_abs_abs_comm hne dom t j k h.1,
      show k + 1 + j + 1 = k + 1 + (j + 1) by omega,
      inst_abs_abs_comm hne dom b (j + 1) k h.2]; rfl
  | .letE t v b _, j, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [inst_abs_abs_comm hne dom t j k h.1.1, inst_abs_abs_comm hne dom v j k h.1.2,
      show k + 1 + j + 1 = k + 1 + (j + 1) by omega,
      inst_abs_abs_comm hne dom b (j + 1) k h.2]; rfl
  | .proj _ _ e, j, k, h => by
    simp only [Expr.abstract1, Expr.instantiate1, retypeFV, uReplaceFVars]
    rw [inst_abs_abs_comm hne dom e j k h]; rfl

private def SamePiPrefix : Nat → Expr md → Expr md → Prop
  | 0, _, _ => True
  | n + 1, .forallE t₁ b₁ _, .forallE t₂ b₂ _ => t₁ = t₂ ∧ SamePiPrefix n b₁ b₂
  | _ + 1, _, _ => False

private theorem SamePiPrefix.trans :
    ∀ {n : Nat} {e₁ e₂ e₃ : Expr md},
      SamePiPrefix n e₁ e₂ → SamePiPrefix n e₂ e₃ → SamePiPrefix n e₁ e₃
  | 0, _, _, _, _, _ => trivial
  | _ + 1, .forallE _ _ _, .forallE _ _ _, .forallE _ _ _, h1, h2 =>
    ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem SamePiPrefix.abstract1 (d : Nat) :
    ∀ {n : Nat} {e₁ e₂ : Expr md} (k : Nat),
      SamePiPrefix n e₁ e₂ → SamePiPrefix n (e₁.abstract1 d k) (e₂.abstract1 d k)
  | 0, _, _, _, _ => trivial
  | _ + 1, .forallE _ _ _, .forallE _ _ _, k, ⟨ht, hb⟩ =>
    ⟨congrArg (fun x => x.abstract1 d k) ht, hb.abstract1 d (k + 1)⟩

private theorem SamePiPrefix.instantiate1 (v : Expr md) :
    ∀ {n : Nat} {e₁ e₂ : Expr md} (k : Nat),
      SamePiPrefix n e₁ e₂ → SamePiPrefix n (e₁.instantiate1 v k) (e₂.instantiate1 v k)
  | 0, _, _, _, _ => trivial
  | _ + 1, .forallE _ _ _, .forallE _ _ _, k, ⟨ht, hb⟩ =>
    ⟨congrArg (fun x => x.instantiate1 v k) ht, hb.instantiate1 v (k + 1)⟩

private theorem SamePiPrefix.openPisAtFvars_fvs :
    ∀ {n d : Nat} {e₁ e₂ : Expr md} {fvs : List (Expr md)} {r₁ : Expr md},
      SamePiPrefix n e₁ e₂ →
      Ix.Kernel.openPisAtFvars n e₁ d = some (fvs, r₁) →
      ∃ r₂, Ix.Kernel.openPisAtFvars n e₂ d = some (fvs, r₂)
  | 0, _, _, e₂, _, _, _, hop => by
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    exact ⟨e₂, by simp [Ix.Kernel.openPisAtFvars, hop.1]⟩
  | _ + 1, d, .forallE t₁ _ _, .forallE t₂ _ _, _, _, ⟨ht, hb⟩, hop => by
    subst ht
    simp only [Ix.Kernel.openPisAtFvars] at hop
    split at hop
    · next fvs' r₁' hop' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      obtain ⟨r₂, hop2⟩ := (hb.instantiate1 (.fvar d t₁) 0).openPisAtFvars_fvs hop'
      exact ⟨r₂, by simp [Ix.Kernel.openPisAtFvars, hop2]⟩
    · exact nomatch hop

private def PiPrefixBounded : Nat → Nat → Expr md → Prop
  | 0, _, _ => True
  | n + 1, k, .forallE t b _ => t.looseBVarsBounded k = true ∧ PiPrefixBounded n (k + 1) b
  | _ + 1, _, _ => False

private theorem PiPrefixBounded.abstract1 (d : Nat) :
    ∀ {n k : Nat} {e : Expr md},
      PiPrefixBounded n k e → PiPrefixBounded n (k + 1) (e.abstract1 d k)
  | 0, _, _, _ => trivial
  | _ + 1, k, .forallE t _ _, ⟨ht, hb⟩ =>
    ⟨Ix.Kernel.looseBVarsBounded_abstract1 t k ht, hb.abstract1 d⟩

private theorem piPrefixBounded_closeTelescope :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (absRes : Expr md),
      (∀ p ∈ bs, p.1.looseBVarsBounded 0 = true) →
      PiPrefixBounded bs.length 0 (Ix.Kernel.closeTelescope bs d absRes)
  | [], _, _, _ => trivial
  | (_, _) :: rest, d, absRes, hlb =>
    ⟨hlb _ (.head _),
     (piPrefixBounded_closeTelescope rest (d + 1) absRes fun p hp => hlb p (.tail _ hp)).abstract1 d⟩

private theorem inst_abs_abs_samePiPrefix {d d' : Nat} (hne : d ≠ d') (dom : Expr md) :
    ∀ {n j k : Nat} {e : Expr md},
      PiPrefixBounded n j e →
      SamePiPrefix n
        (((e.abstract1 d' j).abstract1 d (k + 1 + j)).instantiate1 (.fvar d dom) (k + 1 + j))
        (((e.abstract1 d (k + j)).instantiate1 (.fvar d dom) (k + j)).abstract1 d' j)
  | 0, _, _, _, _ => trivial
  | n + 1, j, k, .forallE t b _, ⟨htLb, hb⟩ => by
    have htLbK : t.looseBVarsBounded (k + j) = true :=
      Ix.Kernel.Expr.looseBVarsBounded_mono (by omega) htLb
    have hdomEq : ((t.abstract1 d' j).abstract1 d (k + 1 + j)).instantiate1 (.fvar d dom) (k + 1 + j) =
        ((t.abstract1 d (k + j)).instantiate1 (.fvar d dom) (k + j)).abstract1 d' j := by
      rw [inst_abs_abs_comm hne dom t j k htLb, retypeFV_eq_inst_abs d dom t (k + j) htLbK]
    refine ⟨hdomEq, ?_⟩
    have hih := inst_abs_abs_samePiPrefix (n := n) (j := j + 1) (k := k) hne dom hb
    simpa [Expr.abstract1, Expr.instantiate1, show k + 1 + j + 1 = k + 1 + (j + 1) by omega,
      show k + j + 1 = k + (j + 1) by omega] using hih

private theorem closeTelescope_retype_samePiPrefix (d : Nat) (dom : Expr md) :
    ∀ (bs : List (Expr md × BinderMeta)) (d' k : Nat) (absRes : Expr md),
      d < d' →
      (∀ p ∈ bs, p.1.looseBVarsBounded 0 = true) →
      SamePiPrefix bs.length
        (((Ix.Kernel.closeTelescope bs d' absRes).abstract1 d k).instantiate1 (.fvar d dom) k)
        (Ix.Kernel.closeTelescope (bs.map fun p => (retypeFV d dom p.1, p.2)) d' absRes)
  | [], _, _, _, _, _ => trivial
  | p0 :: rest, d', k, absRes, hlt, hlb => by
    simp only [List.length_cons, List.map_cons, Ix.Kernel.closeTelescope, Expr.abstract1, Expr.instantiate1]
    have hp0Lb : p0.1.looseBVarsBounded k = true :=
      Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le k) (hlb p0 (.head _))
    have hrestLb : ∀ p ∈ rest, p.1.looseBVarsBounded 0 = true := fun p hp => hlb p (.tail _ hp)
    refine ⟨retypeFV_eq_inst_abs d dom p0.1 k hp0Lb, ?_⟩
    have hpb := piPrefixBounded_closeTelescope rest (d' + 1) absRes hrestLb
    have h1 := inst_abs_abs_samePiPrefix (j := 0) (k := k) (Nat.ne_of_lt hlt) dom hpb
    simp only [Nat.add_zero] at h1
    have h2 := (closeTelescope_retype_samePiPrefix d dom rest (d' + 1) k absRes (by omega) hrestLb).abstract1 d' 0
    exact h1.trans h2

private theorem retypeFV_frame {d d' : Nat} {dom e : Expr md} (hlt : d < d')
    (hfrD : Rules.Frame d dom) (hfrE : Rules.Frame d' e) :
    Rules.Frame d' (retypeFV d dom e) := by
  have hfW : ∀ i r, (if i == d then some (Expr.fvar d dom) else none) = some r →
      Expr.WScoped d' r ∧ r.looseBVarsBounded 0 = true := by
    intro i r hr
    split at hr
    · cases hr
      exact ⟨by simp only [Expr.WScoped]; exact ⟨hlt, hfrD.1⟩, rfl⟩
    · exact nomatch hr
  refine ⟨uReplaceFVars_wscoped (fun i r hr => (hfW i r hr).1) (fun i ty hm _ =>
      Ix.Kernel.Expr.WScoped_leaves _ hfrE.1 (i, ty) hm),
    uReplaceFVars_looseBVarsBounded (fun i r hr => (hfW i r hr).2) hfrE.2.1, fun l hl => ?_⟩
  rcases uReplaceFVars_fvarLeaves hl with ⟨i, r, hfi, hlr⟩ | hle
  · split at hfi
    · cases hfi
      simp only [Expr.fvarLeaves, List.mem_cons] at hlr
      rcases hlr with rfl | hlr
      · exact hfrD.2.1
      · exact hfrD.2.2 l hlr
    · exact nomatch hfi
  · exact hfrE.2.2 l hle

private theorem retypeFV_exprEqFvarTy (d : Nat) (dom : Expr md) (e : Expr md) :
    ExprEqFvarTy (retypeFV d dom e) e := by
  induction e with
  | bvar i => exact .bvar i
  | sort u => exact .sort u
  | const n us => exact .const n us
  | lit l => exact .lit l
  | fvar j ty =>
    simp only [retypeFV, uReplaceFVars]
    by_cases hjd : j = d
    · subst hjd; simp; exact .fvar j dom ty
    · have hbeq : (j == d) = false := beq_false_of_ne hjd
      simp [hbeq]; exact .fvar j ty ty
  | app _ _ iha ihb => exact .app iha ihb
  | lam _ _ _ iht ihb => exact .lam iht ihb
  | forallE _ _ _ iht ihb => exact .forallE iht ihb
  | letE _ _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | proj _ _ _ ih => exact .proj ih

private theorem retypeFV_ctxOk {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat}
    {d : Nat} {Δ pre : List AnnotTerm} {nf0 : AnnotTerm} {dom e : Expr md}
    (_hΔ : Δ.length = d)
    (hC0 : CtxOk m φ d Δ dom) (hws0 : Expr.WScoped d dom)
    (hden0 : denoteMeta m.acval env φ d dom = some nf0) (hg0 : Rules.Graded V Δ nf0)
    (hCe : CtxOk m φ (d + 1 + pre.length) (pre ++ nf0 :: Δ) e) :
    CtxOk m φ (d + 1 + pre.length) (pre ++ nf0 :: Δ) (retypeFV d dom e) := by
  refine ⟨hCe.1, fun l hl => ?_⟩
  rcases uReplaceFVars_fvarLeaves hl with ⟨i, r, hfi, hlr⟩ | hle
  · split at hfi
    · cases hfi
      simp only [Expr.fvarLeaves, List.mem_cons] at hlr
      rcases hlr with rfl | hlr
      · have hdenLift : denoteMeta m.acval env φ (d + 1 + pre.length) dom =
            some (nf0.liftN (pre.length + 1) 0) := by
          have h1 := denoteMeta_weaken_add m (φ := φ) (pre.length + 1) hws0
          rw [show d + (pre.length + 1) = d + 1 + pre.length by omega, hden0] at h1
          simpa using h1
        refine ⟨by omega, hws0.fvarsBelow, nf0.liftN (pre.length + 1) 0, nf0, hdenLift, ?_, ?_, ?_⟩
        · rw [show d + 1 + pre.length - 1 - d = pre.length by omega,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        · intro ρ _
          rw [interp_liftN]
          congr 1; funext j; simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]; congr 1; omega
        · intro ρ hρ
          have hsatD : Sat V Δ (shiftFrame (pre.length + 1) ρ) := by
            have h1 := sat_drop (Δ := pre ++ nf0 :: Δ) (k := pre.length + 1) hρ
            have hdrop : (pre ++ nf0 :: Δ).drop (pre.length + 1) = Δ := by
              rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append,
                show pre.length + 1 - pre.length = 1 by omega]; rfl
            rwa [hdrop] at h1
          have hsh : shiftE (pre.length + 1) 0 ρ = shiftFrame (pre.length + 1) ρ := by
            funext j; simp [shiftE, shiftFrame]
          exact ⟨by rw [WellDenoted_liftN, hsh]; exact (hg0 _ hsatD).1,
                 by rw [AnnotValid_liftN, hsh]; exact (hg0 _ hsatD).2⟩
      · obtain ⟨hlt, hfb, A, B, hdenA, hget, heqA, hwdA⟩ := hC0.2 l hlr
        have hwsL : Expr.WScoped d l.2 :=
          ((Ix.Kernel.Expr.WScoped_leaves _ hws0 l hlr).2).mono (Nat.le_of_lt hlt)
        have hdenLift : denoteMeta m.acval env φ (d + 1 + pre.length) l.2 =
            some (A.liftN (pre.length + 1) 0) := by
          have h1 := denoteMeta_weaken_add m (φ := φ) (pre.length + 1) hwsL
          rw [show d + (pre.length + 1) = d + 1 + pre.length by omega, hdenA] at h1
          simpa using h1
        refine ⟨by omega, hfb, A.liftN (pre.length + 1) 0, B, hdenLift, ?_, ?_, ?_⟩
        · rw [show d + 1 + pre.length - 1 - l.1 = pre.length + 1 + (d - 1 - l.1) by omega,
            List.getElem?_append_right (by omega),
            show pre.length + 1 + (d - 1 - l.1) - pre.length = (d - 1 - l.1) + 1 by omega]
          simpa using hget
        · intro ρ hρ
          have hsatD : Sat V Δ (shiftFrame (pre.length + 1) ρ) := by
            have h1 := sat_drop (Δ := pre ++ nf0 :: Δ) (k := pre.length + 1) hρ
            have hdrop : (pre ++ nf0 :: Δ).drop (pre.length + 1) = Δ := by
              rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append,
                show pre.length + 1 - pre.length = 1 by omega]; rfl
            rwa [hdrop] at h1
          have hsh : shiftE (pre.length + 1) 0 ρ = shiftFrame (pre.length + 1) ρ := by
            funext j; simp [shiftE, shiftFrame]
          rw [interp_liftN, hsh, heqA _ hsatD]
          congr 1; funext j; simp only [shiftFrame]; congr 1; omega
        · intro ρ hρ
          have hsatD : Sat V Δ (shiftFrame (pre.length + 1) ρ) := by
            have h1 := sat_drop (Δ := pre ++ nf0 :: Δ) (k := pre.length + 1) hρ
            have hdrop : (pre ++ nf0 :: Δ).drop (pre.length + 1) = Δ := by
              rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append,
                show pre.length + 1 - pre.length = 1 by omega]; rfl
            rwa [hdrop] at h1
          have hsh : shiftE (pre.length + 1) 0 ρ = shiftFrame (pre.length + 1) ρ := by
            funext j; simp [shiftE, shiftFrame]
          exact ⟨by rw [WellDenoted_liftN, hsh]; exact (hwdA _ hsatD).1,
                 by rw [AnnotValid_liftN, hsh]; exact (hwdA _ hsatD).2⟩
    · exact nomatch hfi
  · exact hCe.2 l hle

/-- Arm 1 helper: given `openPisAtFvars n (closeTelescope bs d absRes) d = some xqAbs`,
each `xqAbs.1[i].fvarTypeD` preserves `Rules.Frame (d + i)`, `CtxOk`, and `denoteMeta` from `bs[i].1`. -/
private theorem openPisAtFvars_closeTelescope_ok {env : Env md} {m : EnvModel V env}
    {φ : LevelParam → Nat} :
    ∀ (n d : Nat) {bs : List (Expr md × BinderMeta)} {absRes : Expr md}
      {fvs : List (Expr md)} {res' : Expr md} {Δ nfAs : List AnnotTerm},
      Δ.length = d → bs.length = n → nfAs.length = n →
      Ix.Kernel.openPisAtFvars n (Ix.Kernel.closeTelescope bs d absRes) d = some (fvs, res') →
      (∀ i, i < n → ∃ p nfa, bs[i]? = some p ∧ nfAs[i]? = some nfa ∧
        Rules.Frame (d + i) p.1 ∧
        CtxOk m φ (d + i) ((nfAs.take i).reverse ++ Δ) p.1 ∧
        denoteMeta m.acval env φ (d + i) p.1 = some nfa ∧
        Rules.Graded V ((nfAs.take i).reverse ++ Δ) nfa) →
      ∀ i, i < n → ∃ fv nfa, fvs[i]? = some fv ∧ nfAs[i]? = some nfa ∧
        Rules.Frame (d + i) fv.fvarTypeD ∧
        CtxOk m φ (d + i) ((nfAs.take i).reverse ++ Δ) fv.fvarTypeD ∧
        denoteMeta m.acval env φ (d + i) fv.fvarTypeD = some nfa := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ i hi; exact nomatch hi
  | succ n ih =>
    intro d bs absRes fvs res' Δ nfAs hΔlen hlenB hlenN hop hall i hi
    cases bs with
    | nil => simp at hlenB
    | cons p0 rest =>
      cases nfAs with
      | nil => simp at hlenN
      | cons nf0 nfRest =>
        simp only [Ix.Kernel.closeTelescope, Ix.Kernel.openPisAtFvars] at hop
        split at hop
        · next fvs' res'' hop' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          obtain ⟨p0', nf0', hp0', hnf0', hfr0, hC0, hden0, hg0⟩ := hall 0 (Nat.zero_lt_succ n)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp0' hnf0'
          subst hp0'; subst hnf0'
          simp only [Nat.add_zero, List.take_zero, List.reverse_nil, List.nil_append] at hfr0 hC0 hden0 hg0
          cases i with
          | zero =>
            exact ⟨.fvar d p0.1, nf0, rfl, rfl, by simpa [Expr.fvarTypeD] using hfr0,
              by simpa [Expr.fvarTypeD] using hC0, by simpa [Expr.fvarTypeD] using hden0⟩
          | succ i =>
            have hrestLb : ∀ p ∈ rest, p.1.looseBVarsBounded 0 = true := fun p hp => by
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
              obtain ⟨pk, _, hpk, _, hfrk, _, _, _⟩ := hall (k + 1) (by simp at hlenB; omega)
              have hget : rest[k]? = some rest[k] := List.getElem?_eq_getElem hk
              obtain rfl := Option.some.inj (by simpa [hget] using hpk)
              exact hfrk.2.1
            have hsame := closeTelescope_retype_samePiPrefix d p0.1 rest (d + 1) 0 absRes
              (Nat.lt_succ_self d) hrestLb
            have hlenR : rest.length = n := by simpa using hlenB
            obtain ⟨res2, hop2⟩ := (hlenR ▸ hsame).openPisAtFvars_fvs hop'
            have hall' : ∀ k, k < n → ∃ p nfa,
                (rest.map fun x => (retypeFV d p0.1 x.1, x.2))[k]? = some p ∧
                nfRest[k]? = some nfa ∧
                Rules.Frame (d + 1 + k) p.1 ∧
                CtxOk m φ (d + 1 + k) ((nfRest.take k).reverse ++ nf0 :: Δ) p.1 ∧
                denoteMeta m.acval env φ (d + 1 + k) p.1 = some nfa ∧
                Rules.Graded V ((nfRest.take k).reverse ++ nf0 :: Δ) nfa := by
              intro k hk
              obtain ⟨pk, nfk, hpk, hnfk, hfrk, hCk, hdenk, hgk⟩ := hall (k + 1) (by omega)
              simp only [List.getElem?_cons_succ] at hpk hnfk
              rw [show d + (k + 1) = d + 1 + k by omega] at hfrk hCk hdenk
              have hctxEq : ((nf0 :: nfRest).take (k + 1)).reverse ++ Δ =
                  (nfRest.take k).reverse ++ nf0 :: Δ := by
                simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
              rw [hctxEq] at hCk hgk
              have hlenPre : ((nfRest.take k).reverse).length = k := by
                simp only [List.length_reverse, List.length_take]; simp at hlenN; omega
              refine ⟨(retypeFV d p0.1 pk.1, pk.2), nfk, by simp [hpk], hnfk,
                retypeFV_frame (by omega) hfr0 hfrk,
                by
                  have hC' := retypeFV_ctxOk hΔlen hC0 hfr0.1 hden0 hg0 (by rwa [hlenPre])
                  rwa [hlenPre] at hC',
                by rw [denoteMeta_eq_of_exprEqFvarTy (d + 1 + k) (retypeFV_exprEqFvarTy d p0.1 pk.1)]; exact hdenk,
                hgk⟩
            obtain ⟨fv, nfa, hfv, hnfa, hfrI, hCI, hdenI⟩ :=
              ih (d + 1) (by simp [hΔlen]) (by simp [hlenR]) (by simpa using hlenN) hop2 hall' i (by omega)
            refine ⟨fv, nfa, by simpa using hfv, by simpa using hnfa,
              by rwa [show d + (i + 1) = d + 1 + i by omega],
              by
                rw [show d + (i + 1) = d + 1 + i by omega]
                simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hCI,
              by rwa [show d + (i + 1) = d + 1 + i by omega]⟩
        · exact nomatch hop

/-! ### `denoteMeta_back_consInfos`, `fvar_ty_eq_of_openPisAtFvars`, and `extractCtorBundle` -/

private theorem findProj?_consInfos_nonproj {env : Env md} :
    ∀ (cs : List (ConstantInfo md)),
      (∀ c ∈ cs, env.find? c.name = none) →
      (cs.map ConstantInfo.name).Nodup →
      (∀ c ∈ cs, ∀ tbl, c ≠ .projInfo tbl) →
      ∀ s i, (consInfos env cs).findProj? s i = env.findProj? s i
  | [], _, _, _, _, _ => rfl
  | c :: cs, hfr, hnd, hnp, s, i => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? c.name = none := hfr c (.head _)
    have hstep := findProj?_consInfos_nonproj (env := ⟨c :: env.consts⟩) cs
      (fun c' hc' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq => exact absurd (heq ▸ List.mem_map_of_mem hc') hnd.1
        · exact hfr c' (.tail _ hc'))
      hnd.2 (fun c' hc' => hnp c' (.tail _ hc')) s i
    rw [consInfos_cons, hstep]
    unfold Ix.Kernel.Env.findProj?
    rw [Ix.Kernel.Env.find?_cons]
    by_cases hc : c.name = Ix.Kernel.projTableName s
    · simp only [hc, ↓reduceIte]
      have hnone : env.find? (Ix.Kernel.projTableName s) = none := hc ▸ hfr0
      rw [hnone]
      cases c with
      | projInfo tbl => exact absurd rfl (hnp (.projInfo tbl) (.head _) tbl)
      | _ => rfl
    · simp [hc]

private theorem find?_consInfos_of_not_mem {env : Env md} :
    ∀ (cs : List (ConstantInfo md)) {n : Key md},
      n ∉ cs.map ConstantInfo.name →
      (consInfos env cs).find? n = env.find? n
  | [], _, _ => rfl
  | c :: cs, n, hnm => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    rw [consInfos_cons, find?_consInfos_of_not_mem (env := ⟨c :: env.consts⟩) cs hnm.2,
      Ix.Kernel.Env.find?_cons]
    simp [Ne.symm hnm.1]

/-- If two `acval` maps agree outside a list of fresh, non-reserved, non-proj constants `cs`,
and `strLitSupported` does not draw its builders from `cs`, then `denoteMeta` at `consInfos env cs`
agrees on every term with `uNestOcc (cs.map name) 0 0 e = false`. -/
private theorem denoteMeta_acval_congr_consInfos {env : Env md}
    {ac₁ ac₂ : Key md → (LevelParam → Nat) → AnnotTerm}
    (cs : List (ConstantInfo md))
    (hwf : Ix.Kernel.EnvWF env)
    (hpok : ProjOkT env)
    (hfr : ∀ c ∈ cs, env.find? c.name = none)
    (hnd : (cs.map ConstantInfo.name).Nodup)
    (hnp : ∀ c ∈ cs, ∀ tbl, c ≠ .projInfo tbl)
    (hnres : ∀ c ∈ cs, Ix.Kernel.reservedBasisNames.contains c.name = false)
    (hStrLit : Ix.Kernel.strLitSupported (consInfos env cs) = true →
      Ix.Kernel.stringOfListName ∉ cs.map ConstantInfo.name ∧
      Ix.Kernel.listNilName ∉ cs.map ConstantInfo.name ∧
      Ix.Kernel.listConsName ∉ cs.map ConstantInfo.name ∧
      Ix.Kernel.charOfNatName ∉ cs.map ConstantInfo.name)
    (hag : ∀ n, n ∉ cs.map ConstantInfo.name → ac₁ n = ac₂ n)
    (ψ : LevelParam → Nat) {e : Expr md} (d : Nat)
    (hocc : uNestOcc (cs.map ConstantInfo.name) 0 0 e = false) :
    denoteMeta ac₁ (consInfos env cs) ψ d e = denoteMeta ac₂ (consInfos env cs) ψ d e := by
  have hnotMemOfRes : ∀ n, Ix.Kernel.reservedBasisNames.contains n = true → n ∉ cs.map ConstantInfo.name := by
    intro n hr hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    rw [hnres c hc] at hr; exact nomatch hr
  match e with
  | .bvar _ | .sort _ | .fvar _ _ => simp [denoteMeta.eq_def]
  | .const n us =>
    simp only [uNestOcc, List.contains_eq_mem, decide_eq_false_iff_not] at hocc
    simp only [denoteMeta, hag n hocc]
  | .lit l =>
    cases l with
    | natVal n =>
      have h0 : ac₁ Ix.Kernel.natZeroName = ac₂ Ix.Kernel.natZeroName :=
        hag _ (hnotMemOfRes _ (by simp [Ix.Kernel.reservedBasisNames]))
      have h1 : ac₁ Ix.Kernel.natSuccName = ac₂ Ix.Kernel.natSuccName :=
        hag _ (hnotMemOfRes _ (by simp [Ix.Kernel.reservedBasisNames]))
      simp only [denoteMeta, h0, h1]
    | strVal s =>
      simp only [denoteMeta]
      split
      · next hss =>
        obtain ⟨hs0, hs1, hs2, hs4⟩ := hStrLit hss
        have hs3 : Ix.Kernel.charName ∉ cs.map ConstantInfo.name := by
          intro hm
          obtain ⟨c0, hc0, hcn0⟩ := List.mem_map.mp hm
          have hnoneChar : env.find? Ix.Kernel.charName = none := hcn0 ▸ hfr c0 hc0
          simp only [Ix.Kernel.strLitSupported, Bool.and_eq_true] at hss
          have hconOk := hss.2
          rw [find?_consInfos_of_not_mem cs hs4] at hconOk
          cases hf : env.find? Ix.Kernel.charOfNatName with
          | none => rw [hf] at hconOk; simp [Ix.Kernel.charOfNatTyOk] at hconOk
          | some ci =>
            rw [hf] at hconOk
            simp only [Ix.Kernel.charOfNatTyOk, Bool.and_eq_true] at hconOk
            have hres := (hwf ci (List.mem_of_find?_eq_some hf)).2.2.1
            cases hty : ci.toConstantVal.type with
            | forallE dom body mb =>
              rw [hty] at hconOk hres
              cases dom with
              | const c1 us1 =>
                cases us1 with
                | nil =>
                  cases body with
                  | const c2 us2 =>
                    cases us2 with
                    | nil =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hconOk
                      simp only [Expr.constsResolve, Bool.and_eq_true, hconOk.2.2, hnoneChar,
                        Option.isSome_none, Bool.false_eq_true] at hres
                      exact hres.2
                    | cons _ _ => simp at hconOk
                  | _ => simp at hconOk
                | cons _ _ => simp at hconOk
              | _ => simp at hconOk
            | _ => rw [hty] at hconOk; simp at hconOk
        have h0 := hag _ hs0
        have h1 := hag _ hs1
        have h2 := hag _ hs2
        have h3 := hag _ hs3
        have h4 := hag _ hs4
        have h5 := hag _ (hnotMemOfRes Ix.Kernel.natZeroName (by simp [Ix.Kernel.reservedBasisNames]))
        have h6 := hag _ (hnotMemOfRes Ix.Kernel.natSuccName (by simp [Ix.Kernel.reservedBasisNames]))
        rw [h0, h1, h2, h3, h4, h5, h6]
      · rfl
  | .app f a =>
    simp only [uNestOcc, Bool.or_eq_false_iff] at hocc
    rw [denoteMeta_app, denoteMeta_app,
      denoteMeta_acval_congr_consInfos cs hwf hpok hfr hnd hnp hnres hStrLit hag ψ d hocc.1,
      denoteMeta_acval_congr_consInfos cs hwf hpok hfr hnd hnp hnres hStrLit hag ψ d hocc.2]
  | .lam t b _ =>
    simp only [uNestOcc, Bool.or_eq_false_iff] at hocc
    have hoccB : uNestOcc (cs.map ConstantInfo.name) 0 0 (b.instantiate1 (.fvar d t) 0) = false := by
      have go : ∀ (e0 : Expr md) (k : Nat),
          uNestOcc (cs.map ConstantInfo.name) 0 0 e0 = false →
          uNestOcc (cs.map ConstantInfo.name) 0 0 (e0.instantiate1 (.fvar d t) k) = false := by
        intro e0
        induction e0 with
        | bvar i =>
          intro k _; simp only [Expr.instantiate1]
          split
          · simp [uNestOcc]
          · split <;> rfl
        | sort _ | fvar _ _ | lit _ => intro _ h; exact h
        | const _ _ => intro _ h; exact h
        | app f' a' ihf iha =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp [Expr.instantiate1, uNestOcc, ihf k h.1, iha k h.2]
        | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp [Expr.instantiate1, uNestOcc, iht k h.1, ihb (k + 1) h.2]
        | letE t' v' b' _ iht ihv ihb =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp [Expr.instantiate1, uNestOcc, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
        | proj _ _ s' ihs =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp only [Expr.instantiate1, uNestOcc, h.1, ihs k h.2, Bool.or_self]
      exact go b 0 hocc.2
    rw [denoteMeta_lam, denoteMeta_lam,
      denoteMeta_acval_congr_consInfos cs hwf hpok hfr hnd hnp hnres hStrLit hag ψ d hocc.1,
      denoteMeta_acval_congr_consInfos cs hwf hpok hfr hnd hnp hnres hStrLit hag ψ (d + 1) hoccB]
  | .forallE t b _ =>
    simp only [uNestOcc, Bool.or_eq_false_iff] at hocc
    have hoccB : uNestOcc (cs.map ConstantInfo.name) 0 0 (b.instantiate1 (.fvar d t) 0) = false := by
      have go : ∀ (e0 : Expr md) (k : Nat),
          uNestOcc (cs.map ConstantInfo.name) 0 0 e0 = false →
          uNestOcc (cs.map ConstantInfo.name) 0 0 (e0.instantiate1 (.fvar d t) k) = false := by
        intro e0
        induction e0 with
        | bvar i =>
          intro k _; simp only [Expr.instantiate1]
          split
          · simp [uNestOcc]
          · split <;> rfl
        | sort _ | fvar _ _ | lit _ => intro _ h; exact h
        | const _ _ => intro _ h; exact h
        | app f' a' ihf iha =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp [Expr.instantiate1, uNestOcc, ihf k h.1, iha k h.2]
        | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp [Expr.instantiate1, uNestOcc, iht k h.1, ihb (k + 1) h.2]
        | letE t' v' b' _ iht ihv ihb =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp [Expr.instantiate1, uNestOcc, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
        | proj _ _ s' ihs =>
          intro k h; simp only [uNestOcc, Bool.or_eq_false_iff] at h
          simp only [Expr.instantiate1, uNestOcc, h.1, ihs k h.2, Bool.or_self]
      exact go b 0 hocc.2
    rw [denoteMeta_forallE, denoteMeta_forallE,
      denoteMeta_acval_congr_consInfos cs hwf hpok hfr hnd hnp hnres hStrLit hag ψ d hocc.1,
      denoteMeta_acval_congr_consInfos cs hwf hpok hfr hnd hnp hnres hStrLit hag ψ (d + 1) hoccB]
  | .letE _ _ _ _ => simp [denoteMeta.eq_def]
  | .proj s idx sub =>
    simp only [uNestOcc, Bool.or_eq_false_iff] at hocc
    rw [denoteMeta.eq_def, denoteMeta.eq_def]
    dsimp only
    rw [denoteMeta_acval_congr_consInfos cs hwf hpok hfr hnd hnp hnres hStrLit hag ψ d hocc.2]
    cases denoteMeta ac₂ (consInfos env cs) ψ d sub with
    | none => rfl
    | some sa =>
      cases hfp : (consInfos env cs).findProj? s idx with
      | none => rfl
      | some entry =>
        dsimp only [projNodeAV?]
        split
        · rfl
        · next hgt =>
          have hfp0 : env.findProj? s idx = some entry := by
            rwa [findProj?_consInfos_nonproj cs hfr hnd hnp s idx] at hfp
          have hch := hpok.chain_isSome hfp0 hgt
          have hnotMem : Ix.Kernel.projChainKey s idx ∉ cs.map ConstantInfo.name := fun hm => by
            obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hm
            have hnone := hfr c hc
            rw [hcn] at hnone; rw [hnone] at hch; exact nomatch hch
          rw [hag _ hnotMem]
termination_by e.sizeB
decreasing_by
  all_goals simp only [Expr.sizeB]
  all_goals try rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar _ _) rfl]
  all_goals omega

private theorem fvar_ty_eq_of_openPisAtFvars {idx : Nat} {ty₀ : Expr md} :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      idx < d →
      (∀ ty', (idx, ty') ∈ e.fvarLeaves → ty' = ty₀) →
      Ix.Kernel.openPisAtFvars n e d = some (fvs, rest) →
      ∀ ty', (idx, ty') ∈ rest.fvarLeaves → ty' = ty₀
  | 0, _, _, _, _, _, hinv, hop, ty', hl => by
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.2] at hl
    exact hinv ty' hl
  | n + 1, d, .forallE dom body _, rest, fvs, hlt, hinv, hop, ty', hl => by
    simp only [Ix.Kernel.openPisAtFvars] at hop
    split at hop
    · next fvs' rest' hop' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      refine fvar_ty_eq_of_openPisAtFvars (by omega) (fun ty'' h'' => ?_) hop' ty' hl
      rcases Expr.fvarLeaves_instantiate1 body 0 h'' with h1 | h1
      · exact hinv ty'' (by simp [Expr.fvarLeaves, h1])
      · simp only [Expr.fvarLeaves, List.mem_cons] at h1
        rcases h1 with h1 | h1
        · obtain ⟨heq, _⟩ := Prod.mk.inj h1; omega
        · exact hinv ty'' (by simp [Expr.fvarLeaves, h1])
    · exact nomatch hop
  | _ + 1, _, .bvar _, _, _, _, _, hop, _, _ | _ + 1, _, .fvar _ _, _, _, _, _, hop, _, _
  | _ + 1, _, .sort _, _, _, _, _, hop, _, _ | _ + 1, _, .const _ _, _, _, _, _, hop, _, _
  | _ + 1, _, .app _ _, _, _, _, _, hop, _, _ | _ + 1, _, .lam _ _ _, _, _, _, _, hop, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, hop, _, _ | _ + 1, _, .lit _, _, _, _, _, hop, _, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, hop, _, _ => by simp [Ix.Kernel.openPisAtFvars] at hop

private theorem fvar_mem_mkAppN_leaves (idx : Nat) (ty : Expr md) :
    ∀ (args : List (Expr md)), (idx, ty) ∈ (Expr.mkAppN (.fvar idx ty) args).fvarLeaves := by
  have go : ∀ (args : List (Expr md)) (f : Expr md),
      (idx, ty) ∈ f.fvarLeaves → (idx, ty) ∈ (Expr.mkAppN f args).fvarLeaves := by
    intro args
    induction args with
    | nil => intro f hf; exact hf
    | cons a args ih =>
      intro f hf
      exact ih (.app f a) (by simp [Expr.fvarLeaves, hf])
  intro args
  exact go args (.fvar idx ty) (by simp [Expr.fvarLeaves])

/-- Extracted per-constructor semantic bundle evaluated strictly at `restrictLP spec.lps ψ`. -/
private structure CtorBundle {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse) where
  abCur : Nat → Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)
  fields : Nat → Nat → (LevelParam → Nat) → List AnnotTerm
  resIdx : Nat → Nat → (LevelParam → Nat) → List AnnotTerm
  abCur_restrict : ∀ m j ψ, abCur m j (restrictLP spec.lps ψ) = abCur m j ψ
  fields_restrict : ∀ m j ψ, fields m j (restrictLP spec.lps ψ) = fields m j ψ
  resIdx_restrict : ∀ m j ψ, resIdx m j (restrictLP spec.lps ψ) = resIdx m j ψ
  ctor_data : ∀ m (_hm : m < spec.members.length) (mem : UniformMemberSpec md),
    spec.members[m]? = some mem →
    ∀ j (_hj : j < mem.ctors.length) (c : UniformCtorSpec md),
      mem.ctors[j]? = some c →
      ∀ ψ : LevelParam → Nat,
        let ψ' := restrictLP spec.lps ψ
        let env₁ := envAfterFormers spec env
        (abCur m j ψ).length = c.nF ∧
        (fields m j ψ).length = c.nF ∧
        (resIdx m j ψ).length = mem.nIdx ∧
        denoteMeta u₁.mp.base2.acval env₁ ψ' spec.posCtx.hi c.openedCur =
          some (mkPisAV (abCur m j ψ)
            (AnnotTerm.mkAppN (.bvar (c.nF + (spec.members.length - 1 - m))) (resIdx m j ψ))) ∧
        (∃ canon, uNestCanonCrest spec.memberNames (spec.lps.map .param) spec.nP c.cv.type = some canon ∧
          uNestOcc spec.memberNames 0 0 canon = false ∧
          ConstsBound env₁ canon ∧
          denoteMeta u₁.mp.base2.acval env₁ ψ' spec.posCtx.hi canon =
            some (mkPisAV (abCur m j ψ)
              (AnnotTerm.mkAppN (.bvar (c.nF + (spec.members.length - 1 - m))) (resIdx m j ψ)))) ∧
        FieldsEqOn V (Δh B ψ) ((abCur m j ψ).map (·.2.2)) (fields m j ψ) ∧
        (∀ i, i < c.nF → ∀ σ : Nat → V, Sat V (((fields m j ψ).take i).reverse ++ Δh B ψ) σ →
          WellDenotedV V σ ((fields m j ψ).getD i default)) ∧
        TeleSmallSat V (B.wSort ψ) (Δh B ψ) (fields m j ψ) ∧
        FieldsBelow spec.posCtx.hi (fields m j ψ) ∧
        (∀ r ∈ resIdx m j ψ, Term.bvarsBelow (spec.posCtx.hi + c.nF) r.erase) ∧
        (∀ σ : Nat → V, Sat V ((fields m j ψ).reverse ++ Δh B ψ) σ →
          (∀ r ∈ resIdx m j ψ, WellDenotedV V σ r) ∧
          SpineFit (shiftE (c.nF + spec.members.length) 0 σ) (IdsSyn B m ψ)
            ((resIdx m j ψ).map (interp V σ))) ∧
        Rules.Frame spec.posCtx.hi c.openedCur ∧
        CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) c.openedCur ∧
        Rules.Graded V (Δh B ψ) (mkPisAV (abCur m j ψ)
          (AnnotTerm.mkAppN (.bvar (c.nF + (spec.members.length - 1 - m))) (resIdx m j ψ))) ∧
        (∀ i, i < c.nF → ∃ nf nfa,
          c.domNfs[i]? = some nf ∧ (fields m j ψ)[i]? = some nfa ∧
          denoteMeta u₁.mp.base2.acval env₁ ψ' (spec.posCtx.hi + i) nf = some nfa ∧
          Rules.Frame (spec.posCtx.hi + i) nf) ∧
        DenoteMetaSpine u₁.mp.base2.acval env₁ ψ' (spec.posCtx.hi + c.nF) c.resArgs (resIdx m j ψ) ∧
        (∀ a ∈ c.resArgs, Expr.WScoped (spec.posCtx.hi + c.nF) a)

private noncomputable def extractCtorBundle {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem)))) :
    CtorBundle B u₁ := by
  let env₁ := envAfterFormers spec env
  have hJ₁ : JudgeSoundW (rulesJW (md := md)) u₁.mp.base2 := judgeSoundW_rulesJW u₁.mp
  have hS₁ : ∀ ψ, SortClaimJ (rulesJ (md := md)) u₁.mp.base2 ψ := sortClaim_rulesJ_of u₁.mp
  have hhi : spec.posCtx.hi = spec.nP + spec.members.length := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs]
  have hrestrict_idem : ∀ ψ : LevelParam → Nat,
      restrictLP spec.lps (restrictLP spec.lps ψ) = restrictLP spec.lps ψ := fun ψ =>
    restrictLP_eq fun p hp => restrictLP_mem ψ hp
  have hPerCtor : ∀ m (hm : m < spec.members.length) (j : Nat) (ψ : LevelParam → Nat),
      ∃ (ab : List (Nat × Nat × AnnotTerm)) (nfAs resAs : List AnnotTerm),
        ∀ (mem : UniformMemberSpec md), spec.members[m]? = some mem →
        ∀ (c : UniformCtorSpec md), mem.ctors[j]? = some c →
          let ψ' := restrictLP spec.lps ψ
          ab.length = c.nF ∧ nfAs.length = c.nF ∧ resAs.length = mem.nIdx ∧
          denoteMeta u₁.mp.base2.acval env₁ ψ' spec.posCtx.hi c.openedCur =
            some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (c.nF + (spec.members.length - 1 - m))) resAs)) ∧
          (∃ canon, uNestCanonCrest spec.memberNames (spec.lps.map .param) spec.nP c.cv.type = some canon ∧
            uNestOcc spec.memberNames 0 0 canon = false ∧
            ConstsBound env₁ canon ∧
            denoteMeta u₁.mp.base2.acval env₁ ψ' spec.posCtx.hi canon =
              some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (c.nF + (spec.members.length - 1 - m))) resAs))) ∧
          FieldsEqOn V (Δh B ψ) (ab.map (·.2.2)) nfAs ∧
          (∀ i, i < c.nF → ∀ σ : Nat → V, Sat V ((nfAs.take i).reverse ++ Δh B ψ) σ →
            WellDenotedV V σ (nfAs.getD i default)) ∧
          TeleSmallSat V (B.wSort ψ) (Δh B ψ) nfAs ∧
          FieldsBelow spec.posCtx.hi nfAs ∧
          (∀ r ∈ resAs, Term.bvarsBelow (spec.posCtx.hi + c.nF) r.erase) ∧
          (∀ σ : Nat → V, Sat V (nfAs.reverse ++ Δh B ψ) σ →
            (∀ r ∈ resAs, WellDenotedV V σ r) ∧
            SpineFit (shiftE (c.nF + spec.members.length) 0 σ) (IdsSyn B m ψ)
              (resAs.map (interp V σ))) ∧
          Rules.Frame spec.posCtx.hi c.openedCur ∧
          CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) c.openedCur ∧
          Rules.Graded V (Δh B ψ) (mkPisAV ab
            (AnnotTerm.mkAppN (.bvar (c.nF + (spec.members.length - 1 - m))) resAs)) ∧
          (∀ i, i < c.nF → ∃ nf nfa,
            c.domNfs[i]? = some nf ∧ nfAs[i]? = some nfa ∧
            denoteMeta u₁.mp.base2.acval env₁ ψ' (spec.posCtx.hi + i) nf = some nfa ∧
            Rules.Frame (spec.posCtx.hi + i) nf) ∧
          DenoteMetaSpine u₁.mp.base2.acval env₁ ψ' (spec.posCtx.hi + c.nF) c.resArgs resAs ∧
          (∀ a ∈ c.resArgs, Expr.WScoped (spec.posCtx.hi + c.nF) a) := by
    intro m hm j ψ
    let ψ' := restrictLP spec.lps ψ
    obtain ⟨mem, synM, ss, hmem, hsynM, _, _, hctors⟩ := h.ctors_ok m hm
    by_cases hj : j < mem.ctors.length
    · obtain ⟨c, sorts, cbs, cbody, cq, tq, xq, tyC, sC, hc, _, hrunC, _, _, _, _, _, _, _, _, _, _, _, _,
        hcrest, ⟨canon, hcanon, hocc⟩, hinfC, hsortC, hpt, _, harms⟩ := hctors j hj
      obtain ⟨hParF, hHoleF⟩ := openedCur_frame_ctxOkPrefix u h B u₁ hac₁ ψ
      have hΔlen : (Δh B ψ).length = spec.posCtx.hi := Δh_length B h ψ
      obtain ⟨_, _, _, _, hlbC0, hfvC0, hannC, _, hresC, _, _, _, _⟩ := hrunC
      obtain ⟨hfvC, hlbC⟩ := (judgeFrames_rulesJ env₁).annot_syntax hannC hfvC0 hlbC0
      -- Link `c.openedCur` and `canon` via `uReplaceFVars (uNestKeyMap w.params w.holes)`
      have hcurEq : c.openedCur = uReplaceFVars (uNestKeyMap w.params w.holes) canon := by
        simp only [uNestCrest, h.params_len, hcanon, Option.map_some, Option.some.injEq] at hcrest
        exact hcrest.symm
      have hcanonMeta : (∀ i ty, (i, ty) ∈ canon.fvarLeaves → i < spec.posCtx.hi) ∧
          canon.looseBVarsBounded 0 = true ∧ ConstsBound env₁ canon := by
        have hcbC : ConstsBound env₁ canon :=
          uNestCanonCrest_constsBound (constsBound_of_constsResolve _ hresC) hcanon
        simp only [uNestCanonCrest, Option.map_eq_some_iff] at hcanon
        obtain ⟨e0, he0, rfl⟩ := hcanon
        have he0Fv : ∀ i ty, (i, ty) ∈ e0.fvarLeaves → i < spec.posCtx.hi := by
          intro i ty hmemL
          rcases uInstPisWith_fvarLeaves (uNestPhs spec.nP) he0 (i, ty) hmemL with h1 | ⟨a, ha, h1⟩
          · rw [fvarLeaves_eq_nil_of_not_hasFvar hfvC] at h1; exact nomatch h1
          · exact Nat.lt_of_lt_of_le (uNestPhs_fvarLeaves_lt a ha i ty h1) (by omega)
        have he0Lb : e0.looseBVarsBounded 0 = true :=
          uInstPisWith_looseBVarsBounded (uNestPhs spec.nP)
            (fun a ha => by simp only [uNestPhs, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rfl)
            hlbC he0
        refine ⟨uReplaceApps_fvarLeaves_lt (fun c' vs' r hsub i ty hmemL => ?_) he0Fv,
          uReplaceApps_looseBVarsBounded (fun c' vs' r hsub => ?_) he0Lb, hcbC⟩
        · simp only [uNestCanonSub] at hsub
          split at hsub
          · simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨m', hm', rfl⟩ := hsub
            simp only [Expr.fvarLeaves, List.mem_cons, List.not_mem_nil, or_false] at hmemL
            obtain ⟨rfl, _⟩ := Prod.mk.inj hmemL
            have hlt := (findIdx?_eq_some_getElem hm').1
            simp only [UniformBlockSpec.memberNames, List.length_map] at hlt
            omega
          · exact nomatch hsub
        · simp only [uNestCanonSub] at hsub
          split at hsub
          · simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨_, _, rfl⟩ := hsub; rfl
          · exact nomatch hsub
      have hKeyMap : ∀ i r, uNestKeyMap w.params w.holes i = some r →
          Rules.Frame spec.posCtx.hi r ∧
          CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) r := by
        intro i r hfi
        simp only [uNestKeyMap, h.params_len] at hfi
        by_cases hil : i < spec.nP
        · simp only [hil, ↓reduceIte] at hfi
          obtain ⟨ty, hget, hfrP, hcpP⟩ := hParF i hil
          obtain rfl := Option.some.inj (hget.symm.trans hfi)
          exact ⟨hfrP, hcpP⟩
        · simp only [hil, ↓reduceIte] at hfi
          have hmlt : i - spec.nP < spec.members.length := Classical.byContradiction fun hge => by
            have hnone : w.holes[i - spec.nP]? = none := List.getElem?_eq_none (by rw [h.holes_len]; omega)
            rw [hnone] at hfi; exact nomatch hfi
          obtain ⟨_, instM, _, _, _, _, hhole, _, _, _, hfrH, hcpH⟩ := hHoleF (i - spec.nP) hmlt
          obtain rfl := Option.some.inj (hhole.symm.trans hfi)
          exact ⟨hfrH, hcpH⟩
      have hKeyTot : ∀ i, i < spec.posCtx.hi → (uNestKeyMap w.params w.holes i).isSome = true := by
        intro i hi
        simp only [uNestKeyMap, h.params_len]
        by_cases hil : i < spec.nP
        · simp [hil, List.getElem?_eq_getElem (by rw [h.params_len]; exact hil)]
        · simp only [hil, ↓reduceIte]
          have hmlt : i - spec.nP < w.holes.length := by rw [h.holes_len]; omega
          simp [List.getElem?_eq_getElem hmlt]
      have hKeySameIdx : ∀ i, i < spec.posCtx.hi →
          ∃ ty, uNestKeyMap w.params w.holes i = some (.fvar i ty) := by
        intro i hi
        simp only [uNestKeyMap, h.params_len]
        by_cases hil : i < spec.nP
        · obtain ⟨ty, hget, _, _⟩ := hParF i hil
          exact ⟨ty, by simp [hil, hget]⟩
        · obtain ⟨_, instM, _, _, _, _, hhole, _, _, _, _, _⟩ := hHoleF (i - spec.nP) (by omega)
          exact ⟨instM, by simp [hil, show spec.nP + (i - spec.nP) = i by omega] at hhole ⊢; exact hhole⟩
      have hfrCur : Rules.Frame spec.posCtx.hi c.openedCur := by
        rw [hcurEq]
        refine ⟨uReplaceFVars_wscoped (fun i r hr => (hKeyMap i r hr).1.1) (fun i ty hm hnone => by
            have := hKeyTot i (hcanonMeta.1 i ty hm); rw [hnone] at this; exact nomatch this),
          uReplaceFVars_looseBVarsBounded (fun i r hr => (hKeyMap i r hr).1.2.1) hcanonMeta.2.1,
          fun l hl => ?_⟩
        obtain ⟨i, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hcanonMeta.1 hl
        exact (hKeyMap i r hfi).1.2.2 l hlr
      have hCPCur : CtxOkPrefix u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) c.openedCur := by
        rw [hcurEq]
        refine ⟨hΔlen, fun l hl => ?_⟩
        obtain ⟨i, r, _, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hcanonMeta.1 hl
        exact (hKeyMap i r hfi).2.2 l hlr
      have hCCur : CtxOk u₁.mp.base2 ψ' spec.posCtx.hi (Δh B ψ) c.openedCur := hCPCur.toCtxOk
      obtain ⟨cura, hcura⟩ := hJ₁.accepted ψ' hinfC hfrCur.1 hfrCur.2.1 hfrCur.2.2
      obtain ⟨tya, htya⟩ := hJ₁.reads ψ' hinfC hfrCur.1 hfrCur.2.1 hfrCur.2.2 hCCur hcura
      have hInfCur := hJ₁.infer ψ' hinfC hfrCur.1 hfrCur.2.1 hfrCur.2.2 hCCur hcura htya
      have hgCur : Rules.Graded V (Δh B ψ) cura := fun τ hτ => ⟨(hInfCur.1 τ hτ).1, (hInfCur.1 τ hτ).2⟩
      -- Walk `PosTeleD`
      obtain ⟨ab, domAs, nfAs, resAs, fvsCur, hty, hcuraEq, hopCur, hreadCur, hmapAb,
          hdomLen, hnfLen, hresLen, hFeq, hnfWd, hnfBel, hstepFull, hresSp, hresWs, hresBel, hresWd⟩ :=
        posTeleD_open_and_graded hJ₁ hpt (by simpa only [Nat.add_zero] using hfrCur)
          (by simpa only [Nat.add_zero] using hCCur) (by simpa only [Nat.add_zero] using hcura) hgCur
      have hidxBvar : spec.posCtx.hi + 0 + c.nF - 1 - (spec.posCtx.nP + m) =
          c.nF + (spec.members.length - 1 - m) := by
        simp only [UniformBlockSpec.posCtx] at hhi ⊢; omega
      rw [hidxBvar] at hcuraEq hresWd
      have habLen : ab.length = c.nF := by rw [← List.length_map (f := (·.2.2)), hmapAb, hdomLen]
      have hresLenM : resAs.length = mem.nIdx := by
        rw [hresLen]
        simp only [UniformBlockSpec.posCtx, PosCtx.holeAr, PosCtx.k, UniformBlockSpec.memberNames,
          UniformBlockSpec.memberNIdxs, List.length_map, hm, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_map, hmem]
        rfl
      have hcanonDen : denoteMeta u₁.mp.base2.acval env₁ ψ' spec.posCtx.hi canon =
          some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (c.nF + (spec.members.length - 1 - m))) resAs)) := by
        rw [← denoteMeta_eq_of_exprEqFvarTy spec.posCtx.hi
          (uReplaceFVars_exprEqFvarTy_of_sameIdx hKeySameIdx hcanonMeta.1), ← hcurEq, hcura, hcuraEq]
      -- Prove `TeleSmallSat V (B.wSort ψ) (Δh B ψ) nfAs` from Arm 1 or Arm 2
      have hSmall : TeleSmallSat V (B.wSort ψ) (Δh B ψ) nfAs := by
        by_cases hw0 : B.wSort ψ = 0
        · rw [hw0]; exact teleSmallSat_zero _ _
        · have hisPropFalse : spec.isProp = false := by
            cases hp : spec.isProp with
            | false => rfl
            | true =>
              exfalso
              have hbeq := h.isProp_ok
              rw [hp] at hbeq
              have heq := Level.isEquiv_sound (beq_iff_eq.mp hbeq.symm) ψ'
              exact hw0 (by simpa [B.wSort_eq, ψ', Level.eval] using heq)
          rcases harms with ⟨absBms, absRes, xqAbs, absSorts, hbmLen, hopAbs, hbfsAbs⟩ | hsCLe
          · -- Arm 1: `closeTelescope` + `BlockFieldSortsJ`
            have hdomNfsLen : c.domNfs.length = c.nF := by
              let rec go : ∀ {nF' l' mm' : Nat} {cur' : Expr md} {ords' : List Bool} {nfs' rA' : List (Expr md)},
                  PosTeleD (rulesJW (md := md)) env₁ spec.posCtx spec.posCtx.hi nF' l' cur' ords' nfs' mm' rA' →
                  nfs'.length = nF'
                | _, _, _, _, _, _, _, .nil _ _ _ => rfl
                | _, _, _, _, _, _, _, .cons _ _ _ hrest => by simp [go hrest]
              exact go hpt
            have hzipLen : (c.domNfs.zip absBms).length = c.nF := by
              simp [List.length_zip, hdomNfsLen, hbmLen]
            have hokAbs := openPisAtFvars_closeTelescope_ok c.nF spec.posCtx.hi
              hΔlen hzipLen hnfLen hopAbs (fun i hi => by
                obtain ⟨nf, nfa, hnf, hnfa, hdenNf, hfrNf, hCNf⟩ := hstepFull i hi
                have hbmSome : ∃ bm, absBms[i]? = some bm :=
                  ⟨_, List.getElem?_eq_getElem (by omega)⟩
                obtain ⟨bm, hbm⟩ := hbmSome
                have hzipGet : (c.domNfs.zip absBms)[i]? = some (nf, bm) := by
                  rw [List.getElem?_eq_getElem (by omega), List.getElem_zip]
                  congr 1
                  exact Prod.ext
                    (Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hnf]))
                    (Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hbm]))
                have hgetEq : nfAs.getD i default = nfa := by
                  rw [List.getD_eq_getElem?_getD, hnfa]; rfl
                refine ⟨(nf, bm), nfa, hzipGet, hnfa, by simpa using hfrNf, by simpa using hCNf,
                  by simpa using hdenNf, fun σ hσ => by rw [← hgetEq]; exact hnfWd i hi σ hσ⟩)
            refine teleSmallSat_of_sat_bound (Δh B ψ) nfAs fun k hk σ hσ => ?_
            have hkLt : k < c.nF := by rwa [← hnfLen]
            obtain ⟨fv, nfa, hfv, hnfa, hfrFv, hCFv, hdenFv⟩ := hokAbs k hkLt
            obtain ⟨fv', ty, uL, hfv', _, hinfF, hsortF, hleF, _⟩ := hbfsAbs.2 k hkLt
            obtain rfl := Option.some.inj (hfv.symm.trans hfv')
            have hrow := sortRowJ (hS₁ ψ') hinfF hsortF hfrFv.1 hfrFv.2.1 hfrFv.2.2 hCFv hdenFv σ hσ
            have hgetEq : nfAs.getD k default = nfa := by rw [List.getD_eq_getElem?_getD, hnfa]; rfl
            rw [hgetEq]
            intro _
            have hleW : Level.eval ψ' uL ≤ B.wSort ψ := by
              rw [B.wSort_eq]; exact hleF hisPropFalse ψ'
            exact univ_mono hleW _ hrow.2
          · -- Arm 2: `sC ≤ spec.resSort` + `piBitsJ` + `infer_mkAppN_stripPis_sort` + `piDomsJ` + `teleBound_walkJ`
            have hsC_le : Level.eval ψ' sC ≤ B.wSort ψ := by
              rw [B.wSort_eq]; exact hsCLe hisPropFalse ψ'
            obtain ⟨_, instM, bsI, sM, _, _, hholeM, hstripI, hsMEq, hwsInstM, _, _⟩ := hHoleF m hm
            -- Show `hty = instM` from fvar-leaf invariance of `c.openedCur`
            have hleafInv : ∀ ty', (spec.nP + m, ty') ∈ c.openedCur.fvarLeaves → ty' = instM := by
              intro ty' hl
              rw [hcurEq] at hl
              obtain ⟨i, r, hi, hfi, hlr⟩ := uReplaceFVars_fvarLeaves_of_total hKeyTot hcanonMeta.1 hl
              simp only [uNestKeyMap, h.params_len] at hfi
              by_cases hil : i < spec.nP
              · simp only [hil, ↓reduceIte] at hfi
                obtain ⟨ty, hget, hfrP, _⟩ := hParF i hil
                obtain rfl := Option.some.inj (hget.symm.trans hfi)
                simp only [Expr.fvarLeaves, List.mem_cons] at hlr
                rcases hlr with h1 | h1
                · obtain ⟨heq, _⟩ := Prod.mk.inj h1; omega
                · have hwsP : Expr.WScoped i ty := (by simpa only [Expr.WScoped] using hfrP.1 : _ ∧ _).2
                  have := Expr.fvarLeaves_lt_of_wscoped hwsP _ h1; omega
              · simp only [hil, ↓reduceIte] at hfi
                obtain ⟨_, instI, _, _, _, _, hholeI, _, _, hwsInstI, _, _⟩ := hHoleF (i - spec.nP) (by omega)
                obtain rfl := Option.some.inj (hholeI.symm.trans hfi)
                simp only [Expr.fvarLeaves, List.mem_cons] at hlr
                rcases hlr with h1 | h1
                · obtain ⟨heqIdx, heqTy⟩ := Prod.mk.inj h1
                  have hmEq : i - spec.nP = m := by omega
                  subst hmEq
                  have hInstEq : instI = instM := by
                    have h2 := Option.some.inj (hholeI.symm.trans hholeM)
                    exact (Expr.fvar.inj h2).2
                  exact heqTy.trans hInstEq
                · have := Expr.fvarLeaves_lt_of_wscoped hwsInstI _ h1; omega
            have htyEq : hty = instM :=
              fvar_ty_eq_of_openPisAtFvars (idx := spec.nP + m) (d := spec.posCtx.hi) (by omega) hleafInv
                (by simpa only [Nat.add_zero, UniformBlockSpec.posCtx] using hopCur) hty
                (fvar_mem_mkAppN_leaves (spec.nP + m) hty c.resArgs)
            rw [htyEq] at hopCur
            have hgetMem : spec.members.getD m default = mem := by
              rw [List.getD_eq_getElem?_getD, hmem]; rfl
            rw [hgetMem] at hstripI
            have hresArgsLen : c.resArgs.length = mem.nIdx := by
              rw [denoteMetaSpine_length_eq hresSp, hresLenM]
            -- `piBitsJ` + `infer_mkAppN_stripPis_sort` prove `Level.eval ψ' sC ≠ 0`
            obtain ⟨tb, vb, hinfB, hsortB, hvb0, _⟩ :=
              piBitsJ judgeInv_rulesJ c.nF (by simpa only [Nat.add_zero] using hopCur) hinfC hsortC
            have htbEq : tb = .sort sM :=
              infer_mkAppN_stripPis_sort (args := c.resArgs) (f := .fvar (spec.posCtx.nP + m) instM)
                (fun tf htf => by
                  rw [Rules.Infer.fvar_inv htf, hresArgsLen]; exact ⟨bsI, hstripI⟩)
                hinfB
            rw [htbEq] at hsortB
            have hvbEq : vb = sM := Rules.Red.sort_eq hsortB
            have hsC_ne0 : Level.eval ψ' sC ≠ 0 := by
              intro h0
              have hv0 := (hvb0 ψ').mp h0
              rw [hvbEq, hsMEq ψ'] at hv0
              exact hw0 (by rwa [B.wSort_eq])
            have hinfD : ∀ k a, fvsCur[k]? = some a → ∃ (t' : Expr md) (u' : Level),
                rulesJ.infer env₁ (spec.posCtx.hi + k) a.fvarTypeD t' ∧
                rulesJ.sort env₁ (spec.posCtx.hi + k) t' u' ∧
                Level.eval ψ' u' ≤ B.wSort ψ := by
              intro k a hka
              obtain ⟨t', u', h1, h2, h3⟩ :=
                piDomsJ judgeInv_rulesJ c.nF (by simpa only [Nat.add_zero] using hopCur) hinfC hsortC k a hka
              exact ⟨t', u', h1, h2, Nat.le_trans (h3 ψ' hsC_ne0) hsC_le⟩
            have hwalk := teleBound_walkJ ψ' (hS₁ ψ') (w := B.wSort ψ) c.nF
              (by simpa only [Nat.add_zero] using hopCur) habLen hCCur hfrCur.1 hfrCur.2.1 hfrCur.2.2
              (by simpa only [Nat.add_zero] using hreadCur) hinfD
            have hSmallDom : TeleSmallSat V (B.wSort ψ) (Δh B ψ) domAs := by
              refine teleSmallSat_of_sat_bound (Δh B ψ) domAs fun k hk σ hσ => ?_
              have hkLt : k < c.nF := by rwa [← hdomLen]
              have h1 := hwalk k hkLt σ (by rw [← hmapAb] at hσ; rw [List.map_take]; exact hσ)
              have hgetEq : domAs.getD k default = (ab.getD k default).2.2 := by
                rw [← hmapAb, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
                cases hg : ab[k]? with
                | none => exact absurd hg (by rw [List.getElem?_eq_getElem (by omega)]; simp)
                | some _ => rfl
              rw [hgetEq]
              exact fun _ => h1.2
            exact hSmallDom.of_fieldsEqOn hFeq
      -- `resIdx` `WellDenotedV` + `SpineFit` against `IdsSyn B m ψ`
      have hResFit : ∀ σ : Nat → V, Sat V (nfAs.reverse ++ Δh B ψ) σ →
          (∀ r ∈ resAs, WellDenotedV V σ r) ∧
          SpineFit (shiftE (c.nF + spec.members.length) 0 σ) (IdsSyn B m ψ)
            (resAs.map (interp V σ)) := by
        intro σ hσ
        have hwdApp := hresWd σ hσ
        have hwdArgs := (wellDenotedV_mkAppN_inv hwdApp).2
        refine ⟨hwdArgs, ?_⟩
        obtain ⟨mem', _, hmem', _, _, hlenS, hbitsS, _, _, _, _, _, _⟩ := B.syn_reads m hm ψ
        obtain rfl := Option.some.inj (hmem.symm.trans hmem')
        have hposIdx : ∀ d ∈ (B.abSyn m ψ).drop spec.nP, d.2.1 ≠ 0 :=
          fun d hd => hbitsS d (List.mem_of_mem_drop hd)
        have hholePos : c.nF + (spec.members.length - 1 - m) < (nfAs.reverse ++ Δh B ψ).length := by
          simp only [List.length_append, List.length_reverse, hnfLen, hΔlen]; omega
        have hholeGet : (nfAs.reverse ++ Δh B ψ)[c.nF + (spec.members.length - 1 - m)]? =
            some ((HoleTys B ψ).getD m default) := by
          rw [List.getElem?_append_right (by simp [hnfLen]), List.length_reverse, hnfLen,
            Nat.add_sub_cancel_left, Δh, List.getElem?_append_left (by simp [HoleTys]; omega),
            List.getElem?_reverse (by simp [HoleTys]; omega)]
          simp only [HoleTys, List.length_map, List.length_range, List.getElem?_map,
            List.getElem?_range (show spec.members.length - 1 - (spec.members.length - 1 - m) < spec.members.length by omega)]
          have hpos : spec.members.length - 1 - (spec.members.length - 1 - m) = m := by omega
          rw [hpos, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]; rfl
        have hholeMem := hσ (c.nF + (spec.members.length - 1 - m)) ((HoleTys B ψ).getD m default) hholeGet
        simp only [HoleTys, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
          Option.map_some, Option.getD_some, interp_liftN] at hholeMem
        have hshEq : shiftE m 0 (fun j => σ (j + (c.nF + (spec.members.length - 1 - m)) + 1)) =
            shiftE (c.nF + spec.members.length) 0 σ := by
          funext idx; simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]; congr 1; omega
        rw [hshEq] at hholeMem
        have hsp := spineFit_of_wellDenoted_mkAppN_pi_gen
          (σ := shiftE (c.nF + spec.members.length) 0 σ)
          (ab := (B.abSyn m ψ).drop spec.nP) (ret := .sort (B.wSort ψ))
          (f := .bvar (c.nF + (spec.members.length - 1 - m))) (as := resAs)
          (by simp [hlenS, hresLenM]) hposIdx hwdApp.1 (by simpa [interp_bvar] using hholeMem)
        exact hsp
      refine ⟨ab, nfAs, resAs, fun mem' hmem' c' hc' => ?_⟩
      obtain rfl := Option.some.inj (hmem.symm.trans hmem')
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      exact ⟨habLen, hnfLen, hresLenM, by rwa [hcuraEq] at hcura,
        ⟨canon, hcanon, hocc, hcanonMeta.2.2, hcanonDen⟩, by rwa [hmapAb], hnfWd, hSmall,
        by simpa only [Nat.add_zero] using hnfBel,
        by simpa only [Nat.add_zero] using hresBel, hResFit, hfrCur, hCPCur,
        by rwa [hcuraEq] at hgCur,
        fun i hi => by
          obtain ⟨nf, nfa, h1, h2, h3, h4, _⟩ := hstepFull i hi
          exact ⟨nf, nfa, h1, h2, by simpa only [Nat.add_zero] using h3,
            by simpa only [Nat.add_zero] using h4⟩,
        by simpa only [Nat.add_zero] using hresSp,
        by simpa only [Nat.add_zero] using hresWs⟩
    · refine ⟨[], [], [], fun mem' hmem' c' hc' => ?_⟩
      obtain rfl := Option.some.inj (hmem.symm.trans hmem')
      exact absurd (List.getElem?_eq_some_iff.mp hc').1 hj
  -- Package into `CtorBundle` strictly evaluated at `restrictLP spec.lps ψ`
  let pick : (m : Nat) → (j : Nat) → (LevelParam → Nat) →
      List (Nat × Nat × AnnotTerm) × List AnnotTerm × List AnnotTerm := fun m j ψ =>
    if hm : m < spec.members.length then
      let h1 := hPerCtor m hm j (restrictLP spec.lps ψ)
      let h2 := Classical.choose_spec h1
      let h3 := Classical.choose_spec h2
      (Classical.choose h1, Classical.choose h2, Classical.choose h3)
    else ([], [], [])
  have hΔh_restrict : ∀ ψ, Δh B (restrictLP spec.lps ψ) = Δh B ψ := fun ψ => by
    unfold Δh HoleTys Params
    have h1 : B.abSyn 0 (restrictLP spec.lps ψ) = B.abSyn 0 ψ := B.abSyn_restrict 0 ψ
    have h2 : B.wSort (restrictLP spec.lps ψ) = B.wSort ψ := by
      rw [B.wSort_eq, B.wSort_eq, hrestrict_idem]
    rw [h1, h2]
    congr 1; congr 1; apply List.map_congr_left
    intro m _; rw [B.abSyn_restrict m ψ]
  have hIdsSyn_restrict : ∀ m ψ, IdsSyn B m (restrictLP spec.lps ψ) = IdsSyn B m ψ := fun m ψ => by
    unfold IdsSyn; rw [B.abSyn_restrict m ψ]
  have hwSort_restrict : ∀ ψ, B.wSort (restrictLP spec.lps ψ) = B.wSort ψ := fun ψ => by
    rw [B.wSort_eq, B.wSort_eq, hrestrict_idem]
  refine
    { abCur := fun m j ψ => (pick m j ψ).1
      fields := fun m j ψ => (pick m j ψ).2.1
      resIdx := fun m j ψ => (pick m j ψ).2.2
      abCur_restrict := fun m j ψ => by simp only [pick, hrestrict_idem]
      fields_restrict := fun m j ψ => by simp only [pick, hrestrict_idem]
      resIdx_restrict := fun m j ψ => by simp only [pick, hrestrict_idem]
      ctor_data := fun m hm mem hmem j _hj c hc ψ => by
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (hPerCtor m hm j (restrictLP spec.lps ψ)))) mem hmem c hc
        dsimp only [pick]
        rw [dif_pos hm]
        generalize Classical.choose (Classical.choose_spec (Classical.choose_spec
          (hPerCtor m hm j (restrictLP spec.lps ψ)))) = resAs at hspec ⊢
        generalize Classical.choose (Classical.choose_spec
          (hPerCtor m hm j (restrictLP spec.lps ψ))) = nfAs at hspec ⊢
        generalize Classical.choose (hPerCtor m hm j (restrictLP spec.lps ψ)) = ab at hspec ⊢
        dsimp only [env₁] at hspec ⊢
        simp only [hrestrict_idem, hΔh_restrict, hIdsSyn_restrict, hwSort_restrict] at hspec
        exact hspec }

end DummyAndCtors

/-! ## Section 4: Joint monotone operator `stepBody` and `LfpDatum` construction -/

section JointOperatorAndLfpDatum

variable {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}

private theorem shiftE_one_consList_cons {α : Type _} (fs : List α) (t : α) (ρ : Nat → α) :
    shiftE 1 fs.length (consList fs (cons t ρ)) = consList fs ρ := by
  funext i
  simp only [shiftE]
  split
  · next hi =>
    exact consList_get_lt fs (cons t ρ) ρ i hi
  · next hge =>
    have h1 : i + 1 ≥ fs.length := by omega
    rw [consList_get_ge fs (cons t ρ) (i + 1) h1,
      consList_get_ge fs ρ i (by omega),
      show i + 1 - fs.length = (i - fs.length) + 1 by omega]
    rfl

private theorem shiftE_add_one_consList {α : Type _} (fs : List α) (g : α) (ρ : Nat → α) :
    shiftE (fs.length + 1) 0 (consList fs (cons g ρ)) = ρ := by
  funext i
  simp only [shiftE, Nat.not_lt_zero, ↓reduceIte]
  rw [show i + (fs.length + 1) = (i + 1) + fs.length by omega, consList_apply_add]
  rfl

private theorem liftFields_idxOk_valid {u : Nat} {ρp : Nat → V} {G : V} :
    ∀ {Ids : List AnnotTerm},
      IdxOk u ρp Ids → FieldsValid ρp Ids →
      IdxOk u (cons G ρp) (liftFields 1 0 Ids) ∧ FieldsValid (cons G ρp) (liftFields 1 0 Ids) := by
  have go : ∀ (k : Nat) (Ids : List AnnotTerm) (σ : Nat → V),
      IdxOk u (shiftE 1 k σ) Ids → FieldsValid (shiftE 1 k σ) Ids →
      IdxOk u σ (liftFields 1 k Ids) ∧ FieldsValid σ (liftFields 1 k Ids) := by
    intro k Ids
    induction Ids generalizing k with
    | nil => intro _ _ _; exact ⟨⟨trivial, trivial⟩, trivial⟩
    | cons F Fs ih =>
      intro σ hI hV
      have hsh : ∀ a, shiftE 1 (k + 1) (cons a σ) = cons a (shiftE 1 k σ) :=
        fun a => (cons_shiftE a 1 k σ).symm
      refine ⟨⟨⟨by rw [WellDenoted_liftN]; exact hI.1.1,
          fun hu => by rw [interp_liftN]; exact hI.1.2.1 hu,
          fun a ha => by
            rw [interp_liftN] at ha
            exact (ih (k + 1) (cons a σ) (by rw [hsh]; exact ⟨hI.1.2.2 a ha, hI.2.2 a ha⟩)
              (by rw [hsh]; exact hV.2 a ha)).1.1⟩,
        ⟨by rw [interp_liftN]; exact hI.2.1,
         fun a ha => by
           rw [interp_liftN] at ha
           exact (ih (k + 1) (cons a σ) (by rw [hsh]; exact ⟨hI.1.2.2 a ha, hI.2.2 a ha⟩)
             (by rw [hsh]; exact hV.2 a ha)).1.2⟩⟩,
        ⟨by rw [AnnotValid_liftN]; exact hV.1,
         fun a ha => by
           rw [interp_liftN] at ha
           exact (ih (k + 1) (cons a σ) (by rw [hsh]; exact ⟨hI.1.2.2 a ha, hI.2.2 a ha⟩)
             (by rw [hsh]; exact hV.2 a ha)).2⟩⟩
  intro Ids hI hV
  have hsh0 : shiftE 1 0 (cons G ρp) = ρp := by
    rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
  exact go 0 Ids (cons G ρp) (hsh0.symm ▸ hI) (hsh0.symm ▸ hV)

private theorem bvarsBelow_substAV_of_below {τ : Nat → AnnotTerm} {K M : Nat}
    (hτ : ∀ j, j < K → Term.bvarsBelow M (τ j).erase) :
    ∀ (e : AnnotTerm) (k : Nat), Term.bvarsBelow (k + K) e.erase →
      Term.bvarsBelow (k + M) (AnnotTerm.substAV τ e k).erase := by
  intro e
  induction e with
  | bvar i =>
    intro k hb
    have hi : i < k + K := hb
    by_cases hlt : i < k
    · rw [AnnotTerm.substAV_bvar_lt τ hlt]; show i < k + M; omega
    · rw [AnnotTerm.substAV_bvar_ge τ (by omega), AnnotTerm.erase_liftN]
      have h1 := VExprAux.bvarsBelow_liftN k (τ (i - k)).erase M 0 (hτ (i - k) (by omega))
      rwa [Nat.add_comm] at h1
  | sort _ | const _ _ | prf => intro _ _; trivial
  | app _ _ ihf iha => intro k hb; exact ⟨ihf k hb.1, iha k hb.2⟩
  | lam _ _ _ ihA ihb =>
    intro k hb
    refine ⟨ihA k hb.1, ?_⟩
    have := ihb (k + 1) (by rw [show k + 1 + K = k + K + 1 by omega]; exact hb.2)
    rwa [show k + 1 + M = k + M + 1 by omega] at this
  | pi _ _ _ _ ihA ihB =>
    intro k hb
    refine ⟨ihA k hb.1, ?_⟩
    have := ihB (k + 1) (by rw [show k + 1 + K = k + K + 1 by omega]; exact hb.2)
    rwa [show k + 1 + M = k + M + 1 by omega] at this
  | eqE _ _ iha ihb => intro k hb; exact ⟨iha k hb.1, ihb k hb.2⟩
  | fst _ ihe | snd _ ihe | bgraph _ _ ihe => intro k hb; exact ihe k hb
  | chain _ _ ihg ihe => intro k hb; exact ⟨fun j => ihg j k (hb.1 j), ihe k hb.2⟩

private theorem jointIdxAV_below {uI K : Nat} {us : List Nat} {Idss : List (List AnnotTerm)}
    (hIds : ∀ c, c < Idss.length → FieldsBelow K (Idss.getD c [])) :
    Term.bvarsBelow K (jointIdxAV uI us Idss).erase := by
  have hTs : ∀ T ∈ compIdxTysAV us Idss, Term.bvarsBelow K T.erase := by
    intro T hT
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hT
    exact towerBodyAV_below (hIds c (List.mem_range.mp hc))
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  exact caseAVAt_below (K := K) (d := 1) hTs (show 0 < K + 1 by omega)

private theorem jointInjAV_below {uI K d : Nat} {us : List Nat} {Idss : List (List AnnotTerm)}
    {tag payload : AnnotTerm}
    (hIds : ∀ c, c < Idss.length → FieldsBelow K (Idss.getD c []))
    (htag : Term.bvarsBelow (K + d) tag.erase)
    (hpay : Term.bvarsBelow (K + d) payload.erase) :
    Term.bvarsBelow (K + d) (jointInjAV uI us Idss d tag payload).erase := by
  have hTs : ∀ T ∈ compIdxTysAV us Idss, Term.bvarsBelow K T.erase := by
    intro T hT
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hT
    exact towerBodyAV_below (hIds c (List.mem_range.mp hc))
  unfold jointInjAV
  refine ⟨⟨⟨⟨trivial, trivial⟩, trivial, ?_⟩, htag⟩, hpay⟩
  have hc := caseAVAt_below (w := uI) (K := K) (d := d + 1) (kx := .bvar 0) hTs (show 0 < K + (d + 1) by omega)
  rwa [show K + (d + 1) = K + d + 1 by omega] at hc

private theorem depCaseAV_below {uI w K : Nat} :
    ∀ {Ts fs : List AnnotTerm} {d : Nat} {k : AnnotTerm},
      (∀ T ∈ Ts, Term.bvarsBelow K T.erase) →
      (∀ f ∈ fs, Term.bvarsBelow K f.erase) →
      Term.bvarsBelow (K + d) k.erase →
      Term.bvarsBelow (K + d) (depCaseAV uI w Ts fs d k).erase
  | [], _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | _ :: _, [], _, _, _, _, _ => ⟨trivial, trivial⟩
  | T :: Ts, f :: fs, d, k, hT, hf, hk => by
    unfold depCaseAV
    refine natRecAV_below ?_ ?_ ?_ hk
    · refine ⟨trivial, ?_, trivial⟩
      have h1 := caseAVAt_below (w := uI) (K := K) (d := d + 1) (kx := .bvar 0) hT (show 0 < K + (d + 1) by omega)
      rwa [show K + (d + 1) = K + d + 1 by omega] at h1
    · rw [AnnotTerm.erase_liftN]
      exact VExprAux.bvarsBelow_liftN d f.erase K 0 (hf f (.head _))
    · refine ⟨trivial, ⟨?_, trivial⟩, ?_⟩
      · have h1 := caseAVAt_below (w := uI) (K := K) (d := d + 1) (kx := .bvar 0) hT (show 0 < K + (d + 1) by omega)
        rwa [show K + (d + 1) = K + d + 1 by omega] at h1
      · have h2 := depCaseAV_below (uI := uI) (w := w) (K := K) (Ts := Ts) (fs := fs)
          (d := d + 2) (k := .bvar 1)
          (fun T' hT' => hT T' (.tail _ hT'))
          (fun f' hf' => hf f' (.tail _ hf'))
          (show 1 < K + (d + 2) by omega)
        rwa [show K + (d + 2) = K + d + 1 + 1 by omega] at h2

/-- Member `mm`'s hole lambda term read at `cons G ρp` (where `G : jointIdx → Sort w`). -/
private def holeAV (uI : Nat) (us : List Nat) (Idss : List (List AnnotTerm)) (mm : Nat) :
    AnnotTerm :=
  let Ids := Idss.getD mm []
  mkLamsAV ((liftFields 1 0 Ids).map fun F => (1, F))
    (.app (.bvar Ids.length)
      (jointInjAV uI us Idss (Ids.length + 1) (numeralAV mm)
        (mkTowerGo (us.getD mm 0) (liftFields 1 0 Ids))))

private theorem holeAV_facts {uI w mm : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} {G : V}
    (hCI : CompIdxsOk uI ρp us Idss) (hmm : mm < Idss.length)
    (hG : G ∈ˢ famSpace w (jointIdxSet uI Idss.length
      (fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])))) :
    let Is := fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])
    interp V (cons G ρp) (holeAV uI us Idss mm) =
      holeFam ρp (Idss.getD mm []) (fun vs => SetTheory.app (unpackJoint Is G mm) (tupW (us.getD mm 0) vs)) ∧
    WellDenotedV V (cons G ρp) (holeAV uI us Idss mm) := by
  intro Is
  let Ids := Idss.getD mm []
  let uM := us.getD mm 0
  let I := jointIdxSet uI Idss.length Is
  let body := AnnotTerm.app (.bvar Ids.length)
    (jointInjAV uI us Idss (Ids.length + 1) (numeralAV mm)
      (mkTowerGo uM (liftFields 1 0 Ids)))
  obtain ⟨_, hIdxOk, hIdxVal⟩ := hCI.2 mm hmm
  obtain ⟨hLiftIdx, hLiftVal⟩ := liftFields_idxOk_valid (G := G) hIdxOk hIdxVal
  have hbodyFacts : ∀ vs : List V, SpineFit ρp Ids vs →
      interp V (consList vs (cons G ρp)) body =
        SetTheory.app (unpackJoint Is G mm) (tupW uM vs) ∧
      WellDenotedV V (consList vs (cons G ρp)) body := by
    intro vs hsp
    have hlen : vs.length = Ids.length := hsp.length_eq
    have hspL : SpineFit (cons G ρp) (liftFields 1 0 Ids) vs := by
      rw [spineFit_liftFields 1, show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
      exact hsp
    have hsh : shiftE (Ids.length + 1) 0 (consList vs (cons G ρp)) = ρp := by
      rw [← hlen]; exact shiftE_add_one_consList vs G ρp
    have hbv : interp V (consList vs (cons G ρp)) (.bvar Ids.length) = G := by
      rw [interp_bvar, ← hlen, show vs.length = 0 + vs.length by omega, consList_apply_add]; rfl
    have hpayV : interp V (consList vs (cons G ρp)) (mkTowerGo uM (liftFields 1 0 Ids)) = tupW uM vs :=
      mkTowerGo_interp (fun _ => hLiftIdx.2) hspL
    have hpayMem : interp V (consList vs (cons G ρp)) (mkTowerGo uM (liftFields 1 0 Ids)) ∈ˢ Is mm := by
      rw [hpayV]; exact tupW_mem hsp
    have hpayOk : WellDenotedV V (consList vs (cons G ρp)) (mkTowerGo uM (liftFields 1 0 Ids)) :=
      ⟨mkTowerGo_wellDenoted hLiftIdx.1 hspL,
       mkTowerGo_validV hLiftVal (fun _ => hLiftIdx.2) hspL⟩
    obtain ⟨hinjV, hinjMem, hinjOk⟩ := jointInjAV_facts (V := V) (c := mm) hsh hCI hmm
      (interp_numeralAV mm _) ⟨numeralAV_wellDenoted mm _, numeralAV_validV mm _⟩ hpayMem hpayOk
    refine ⟨?_, ?_, ?_⟩
    · show SetTheory.app (interp V (consList vs (cons G ρp)) (.bvar Ids.length))
          (interp V (consList vs (cons G ρp)) _) = _
      rw [hbv, hinjV, hpayV, app_unpackJoint (tupW_mem hsp)]
    · show WellDenoted V (consList vs (cons G ρp)) (.app _ _)
      rw [WellDenoted_app]
      refine ⟨trivial, hinjOk.1, w + 1, I, fun _ => (univ w : V), ?_, hinjMem,
        fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
      rw [hbv, piR_pos (Nat.succ_ne_zero w)]
      exact hG
    · show AnnotValid V (consList vs (cons G ρp)) (.app _ _)
      rw [AnnotValid_app]; exact ⟨trivial, hinjOk.2⟩
  have go : ∀ (pre rest : List AnnotTerm) (vs : List V),
      Ids = pre ++ rest →
      SpineFit ρp pre vs →
      interp V (consList vs (cons G ρp))
          (mkLamsAV ((liftFields 1 pre.length rest).map fun F => (1, F)) body) =
        holeFam (consList vs ρp) rest
          (fun ws => SetTheory.app (unpackJoint Is G mm) (tupW uM (vs ++ ws))) ∧
      WellDenotedV V (consList vs (cons G ρp))
          (mkLamsAV ((liftFields 1 pre.length rest).map fun F => (1, F)) body) := by
    intro pre rest
    induction rest generalizing pre with
    | nil =>
      intro vs hEq hsp
      have hspFull : SpineFit ρp Ids vs := by simpa [hEq] using hsp
      simpa [mkLamsAV, holeFam] using hbodyFacts vs hspFull
    | cons F rest ih =>
      intro vs hEq hsp
      have hlen : vs.length = pre.length := hsp.length_eq
      have hFdom : interp V (consList vs (cons G ρp)) (F.liftN 1 pre.length) =
          interp V (consList vs ρp) F := by
        rw [interp_liftN, ← hlen, shiftE_one_consList_cons]
      have hFok : WellDenotedV V (consList vs (cons G ρp)) (F.liftN 1 pre.length) := by
        have hIdxOkIds : FieldsOkB uM ρp Ids := hIdxOk.1
        have hIdxValIds : FieldsValid ρp Ids := hIdxVal
        have hdrop := FieldsOkB.drop (Fs₁ := pre) (Fs₂ := F :: rest) (hEq ▸ hIdxOkIds) hsp
        have hdropV : FieldsValid (consList vs ρp) (F :: rest) := by
          have aux : ∀ {Fs₁ Fs₂ : List AnnotTerm} {ρ : Nat → V} {as : List V},
              FieldsValid ρ (Fs₁ ++ Fs₂) → SpineFit ρ Fs₁ as → FieldsValid (consList as ρ) Fs₂ := by
            intro Fs₁
            induction Fs₁ with
            | nil => intro _ _ as hv h; cases as with | nil => exact hv | cons _ _ => exact h.elim
            | cons A Fs₁ ihA =>
              intro Fs₂ ρ as hv h
              cases as with
              | nil => exact h.elim
              | cons a as => simpa [consList] using ihA (hv.2 a h.1) h.2
          exact aux (hEq ▸ hIdxValIds) hsp
        exact ⟨by rw [WellDenoted_liftN, ← hlen, shiftE_one_consList_cons]; exact hdrop.1,
               by rw [AnnotValid_liftN, ← hlen, shiftE_one_consList_cons]; exact hdropV.1⟩
      have hstep : ∀ a, a ∈ˢ interp V (consList vs ρp) F →
          interp V (cons a (consList vs (cons G ρp)))
            (mkLamsAV ((liftFields 1 (pre.length + 1) rest).map fun F => (1, F)) body) =
            holeFam (cons a (consList vs ρp)) rest
              (fun ws => SetTheory.app (unpackJoint Is G mm) (tupW uM (vs ++ a :: ws))) ∧
          WellDenotedV V (cons a (consList vs (cons G ρp)))
            (mkLamsAV ((liftFields 1 (pre.length + 1) rest).map fun F => (1, F)) body) := by
        intro a ha
        have hrec := ih (pre ++ [F]) (vs ++ [a])
          (by rw [hEq, List.append_assoc, List.singleton_append])
          (hsp.append ⟨ha, trivial⟩)
        rw [List.length_append, List.length_singleton, consList_append, consList_cons, consList_nil,
          consList_append, consList_cons, consList_nil] at hrec
        simpa [List.append_assoc] using hrec
      refine ⟨?_, ?_, ?_⟩
      · show lamR 1 (interp V (consList vs (cons G ρp)) (F.liftN 1 pre.length)) _ =
            lamR 1 (interp V (consList vs ρp) F) _
        rw [hFdom]
        exact lamR_congr fun a ha => (hstep a ha).1
      · show WellDenoted V (consList vs (cons G ρp)) (.lam 1 (F.liftN 1 pre.length) _)
        rw [WellDenoted_lam]
        let inner := mkLamsAV ((liftFields 1 (pre.length + 1) rest).map fun F => (1, F)) body
        refine ⟨hFok.1, fun a ha => (hstep a (hFdom ▸ ha)).2.1,
          fun a => upair (interp V (cons a (consList vs (cons G ρp))) inner)
            (interp V (cons a (consList vs (cons G ρp))) inner),
          fun a _ => mem_upair_left _ _, fun h0 => absurd h0 Nat.one_ne_zero⟩
      · show AnnotValid V (consList vs (cons G ρp)) (.lam 1 (F.liftN 1 pre.length) _)
        rw [AnnotValid_lam]
        exact ⟨hFok.2, fun a ha => (hstep a (hFdom ▸ ha)).2.2⟩
  simpa only [holeAV, consList, List.length_nil, List.nil_append] using go [] Ids [] rfl trivial

private theorem bvarsBelow_holeAV {uI K mm : Nat} {us : List Nat} {Idss : List (List AnnotTerm)}
    (hIds : ∀ c, c < Idss.length → FieldsBelow K (Idss.getD c []))
    (hmm : mm < Idss.length) :
    Term.bvarsBelow (K + 1) (holeAV uI us Idss mm).erase := by
  let Ids := Idss.getD mm []
  have hLF : FieldsBelow (K + 1) (liftFields 1 0 Ids) :=
    FieldsBelow_liftFields (Nat.zero_le K) (hIds mm hmm)
  have hLD : ∀ {Fs : List AnnotTerm} {k : Nat}, FieldsBelow k Fs → LamDomsBelow k (Fs.map fun F => (1, F)) := by
    intro Fs
    induction Fs with
    | nil => intro _ _; trivial
    | cons F Fs ih => intro k h; exact ⟨h.1, ih h.2⟩
  have hlenLF : (liftFields 1 0 Ids).length = Ids.length := liftFields_length 1 Ids 0
  unfold holeAV
  refine mkLamsAV_below (hLD hLF) ?_
  rw [List.length_map, hlenLF]
  refine ⟨show Ids.length < K + 1 + Ids.length by omega, ?_⟩
  have hinj := jointInjAV_below (uI := uI) (K := K) (d := Ids.length + 1) (us := us) (Idss := Idss)
    hIds (numeralAV_below mm (K + (Ids.length + 1)))
    (by
      have hmk := mkTowerGo_below (w := us.getD mm 0) (Fs := liftFields 1 0 Ids) (k := K + 1) hLF
      rwa [hlenLF, show K + 1 + Ids.length = K + (Ids.length + 1) by omega] at hmk)
  rwa [show K + (Ids.length + 1) = K + 1 + Ids.length by omega] at hinj

/-- Parallel substitution from `D.frame` into `cons t₀ (cons G ρp)`. -/
private def stepSubst (uI k : Nat) (us : List Nat) (Idss : List (List AnnotTerm)) :
    Nat → AnnotTerm :=
  fun i => if i < k then (holeAV uI us Idss (k - 1 - i)).liftN 1 0 else .bvar (i - k + 2)

private theorem substE_stepSubst {uI w k : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} {G t₀ : V}
    (hlen : Idss.length = k) (hCI : CompIdxsOk uI ρp us Idss)
    (hG : G ∈ˢ famSpace w (jointIdxSet uI Idss.length
      (fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])))) :
    let Is := fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])
    substE V (stepSubst uI k us Idss) 0 (cons t₀ (cons G ρp)) =
      consList ((List.range k).map fun m =>
        holeFam ρp (Idss.getD m []) (fun vs => SetTheory.app (unpackJoint Is G m) (tupW (us.getD m 0) vs))) ρp := by
  intro Is
  funext i
  simp only [substE, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, shiftE_zero_zero, stepSubst]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte]
    rw [interp_liftN, show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
    rw [(holeAV_facts hCI (by omega) hG).1]
    have hget := consList_range_map_get (fun m =>
      holeFam ρp (Idss.getD m []) (fun vs => SetTheory.app (unpackJoint Is G m) (tupW (us.getD m 0) vs)))
      ρp k (k - 1 - i) (by omega)
    rw [show k - 1 - (k - 1 - i) = i by omega] at hget
    exact hget.symm
  · simp only [hik, ↓reduceIte, interp_bvar]
    rw [consList_get_ge _ ρp i (by simp; omega), List.length_map, List.length_range]
    rfl

private theorem stepSubst_wellDenotedV {uI w k : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} {G t₀ : V}
    (hlen : Idss.length = k) (hCI : CompIdxsOk uI ρp us Idss)
    (hG : G ∈ˢ famSpace w (jointIdxSet uI Idss.length
      (fun c => idxSet (us.getD c 0) ρp (Idss.getD c [])))) :
    ∀ j, WellDenotedV V (cons t₀ (cons G ρp)) (stepSubst uI k us Idss j) := by
  intro j
  simp only [stepSubst]
  split
  · next hjk =>
    have hwd := (holeAV_facts hCI (mm := k - 1 - j) (by omega) hG).2
    exact ⟨by rw [WellDenoted_liftN, show (1 : Nat) = 0 + 1 from rfl,
        shiftE_succ_cons, shiftE_zero_zero]; exact hwd.1,
      by rw [AnnotValid_liftN, show (1 : Nat) = 0 + 1 from rfl,
        shiftE_succ_cons, shiftE_zero_zero]; exact hwd.2⟩
  · exact ⟨trivial, trivial⟩

/-- Parallel substitution across a field telescope at increasing cuts. -/
private def stepFields (τ : Nat → AnnotTerm) : Nat → List AnnotTerm → List AnnotTerm
  | _, [] => []
  | i, F :: Fs => AnnotTerm.substAV τ F i :: stepFields τ (i + 1) Fs

private theorem stepFields_length (τ : Nat → AnnotTerm) :
    ∀ (i : Nat) (Fs : List AnnotTerm), (stepFields τ i Fs).length = Fs.length
  | _, [] => rfl
  | i, _ :: Fs => by simp [stepFields, stepFields_length τ (i + 1) Fs]

private theorem stepFields_spineFit (τ : Nat → AnnotTerm) :
    ∀ (i : Nat) (Fs : List AnnotTerm) (ρ : Nat → V) (fs : List V),
      SpineFit ρ (stepFields τ i Fs) fs ↔ SpineFit (substE V τ i ρ) Fs fs
  | _, [], _, [] => Iff.rfl
  | _, [], _, _ :: _ => Iff.rfl
  | _, _ :: _, _, [] => Iff.rfl
  | i, F :: Fs, ρ, f :: fs => by
    simp only [stepFields, SpineFit, interp_substAV]
    rw [stepFields_spineFit τ (i + 1) Fs (cons f ρ) fs, ← cons_substE]

private theorem stepFields_fieldsOkB {w : Nat} {τ : Nat → AnnotTerm} :
    ∀ (i : Nat) (Fs : List AnnotTerm) (ρ : Nat → V),
      (∀ j, WellDenoted V (shiftE i 0 ρ) (τ j)) →
      FieldsOkB w (substE V τ i ρ) Fs →
      FieldsOkB w ρ (stepFields τ i Fs)
  | _, [], _, _, _ => trivial
  | i, F :: Fs, ρ, hτ, hok => by
    refine ⟨WellDenoted_substAV V F i ρ hτ hok.1,
      fun hw => by rw [interp_substAV]; exact hok.2.1 hw,
      fun a ha => ?_⟩
    rw [interp_substAV] at ha
    refine stepFields_fieldsOkB (i + 1) Fs (cons a ρ)
      (fun j => by rw [shiftE_succ_cons]; exact hτ j) ?_
    rw [← cons_substE]; exact hok.2.2 a ha

private theorem stepFields_fieldsValid {τ : Nat → AnnotTerm} :
    ∀ (i : Nat) (Fs : List AnnotTerm) (ρ : Nat → V),
      (∀ j, AnnotValid V (shiftE i 0 ρ) (τ j)) →
      FieldsValid (substE V τ i ρ) Fs →
      FieldsValid ρ (stepFields τ i Fs)
  | _, [], _, _, _ => trivial
  | i, F :: Fs, ρ, hτ, hv => by
    refine ⟨AnnotValid_substAV V F i ρ hτ hv.1, fun a ha => ?_⟩
    rw [interp_substAV] at ha
    refine stepFields_fieldsValid (i + 1) Fs (cons a ρ)
      (fun j => by rw [shiftE_succ_cons]; exact hτ j) ?_
    rw [← cons_substE]; exact hv.2 a ha

private theorem stepFields_fieldsBelow {τ : Nat → AnnotTerm} {K M : Nat}
    (hτ : ∀ j, j < K → Term.bvarsBelow M (τ j).erase) :
    ∀ (i : Nat) (Fs : List AnnotTerm),
      FieldsBelow (i + K) Fs → FieldsBelow (i + M) (stepFields τ i Fs)
  | _, [], _ => trivial
  | i, F :: Fs, hb =>
    ⟨bvarsBelow_substAV_of_below hτ F i hb.1,
     by
       have h1 := stepFields_fieldsBelow hτ (i + 1) Fs
         (by rw [show i + 1 + K = i + K + 1 by omega]; exact hb.2)
       rwa [show i + 1 + M = i + M + 1 by omega] at h1⟩

private theorem teleOfFields_eq_of_eq :
    ∀ {Fs₁ Fs₂ : List AnnotTerm} {ρ₁ ρ₂ : Nat → V}, Fs₁.length = Fs₂.length →
      (∀ vs : List V, vs.length < Fs₁.length → SpineFit ρ₁ (Fs₁.take vs.length) vs →
        interp V (consList vs ρ₁) (Fs₁.getD vs.length default) =
        interp V (consList vs ρ₂) (Fs₂.getD vs.length default)) →
      ∀ {w : Nat}, towerSet w (teleOfFields ρ₁ Fs₁) = towerSet w (teleOfFields ρ₂ Fs₂)
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | F₁ :: Fs₁, F₂ :: Fs₂, ρ₁, ρ₂, hlen, heq, w => by
    have h0 : interp V ρ₁ F₁ = interp V ρ₂ F₂ := by
      simpa [consList] using heq [] (by simp) trivial
    show sigmaSet w (interp V ρ₁ F₁) (fun a => towerSet w (teleOfFields (cons a ρ₁) Fs₁)) =
        sigmaSet w (interp V ρ₂ F₂) (fun a => towerSet w (teleOfFields (cons a ρ₂) Fs₂))
    rw [h0]
    refine sigmaSet_congr' fun a ha => ?_
    refine teleOfFields_eq_of_eq (by simpa using hlen) (fun vs hvs hsp => ?_)
    have h1 := heq (a :: vs) (by simp; omega) ⟨h0 ▸ ha, hsp⟩
    simpa [consList] using h1

private def rawEqs (nI nF : Nat) (Rs : List AnnotTerm) : List (AnnotTerm × AnnotTerm) :=
  (List.range nI).map fun l => ((Rs.getD l default).liftN 1 nF, projAV l (.bvar nF))

private def rawChain {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (c j : Nat) : List AnnotTerm :=
  let Fs := C.fields c j ψ
  liftFields 1 0 Fs ++ [idxEqAV (rawEqs ((IdssMem B ψ).getD c []).length Fs.length (C.resIdx c j ψ))]

private def rawChains {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (c : Nat) : List (List AnnotTerm) :=
  (List.range (spec.members.getD c default).ctors.length).map (rawChain B C ψ c)

private def stepEqs (τ : Nat → AnnotTerm) (nI nF : Nat) (Rs : List AnnotTerm) :
    List (AnnotTerm × AnnotTerm) :=
  (List.range nI).map fun l => (AnnotTerm.substAV τ (Rs.getD l default) nF, projAV l (.bvar nF))

private def stepChain {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (c j : Nat) : List AnnotTerm :=
  let τ := stepSubst (uJoint spec ψ) spec.members.length (usOf spec ψ) (IdssMem B ψ)
  let Fs := C.fields c j ψ
  stepFields τ 0 Fs ++ [idxEqAV (stepEqs τ ((IdssMem B ψ).getD c []).length Fs.length (C.resIdx c j ψ))]

private def stepChains {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (c : Nat) : List (List AnnotTerm) :=
  (List.range (spec.members.getD c default).ctors.length).map (stepChain B C ψ c)

private def compStepAV {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (c : Nat) : AnnotTerm :=
  .lam (B.wSort ψ + 1) ((idxTyAV ((usOf spec ψ).getD c 0) ((IdssMem B ψ).getD c [])).liftN 1 0)
    (sumBodyAV (B.wSort ψ) (stepChains B C ψ c))

private def stepBody {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) : AnnotTerm :=
  .app (depCaseAV (uJoint spec ψ) (B.wSort ψ)
      ((compIdxTysAV (usOf spec ψ) (IdssMem B ψ)).map (·.liftN 1 0))
      ((List.range spec.members.length).map (compStepAV B C ψ))
      1 (.fst (.bvar 0)))
    (.snd (.bvar 0))

/-- The block's `LfpDatum` `D` assembled from `FormerBundle` and `CtorBundle`.
Uses `(IdssMem B ψ).getD c []` and `(usOf spec ψ).getD c 0` so `D.idx ψ ρp` is
definitionally identical to `uniformFormerBodyAV_eq_lfpTuple`'s index family `Is`. -/
private noncomputable def blockLfpDatum {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁) : LfpDatum V md where
  names := spec.memberNames
  k := spec.members.length
  N := spec.members.length
  w := B.wSort
  params := Params B
  pars := ParsMem B
  ids := fun c ψ => (IdssMem B ψ).getD c []
  u := fun c ψ => (usOf spec ψ).getD c 0
  Φ := fun ψ ρp X c =>
    lamR (B.wSort ψ + 1) (idxSet ((usOf spec ψ).getD c 0) ρp ((IdssMem B ψ).getD c [])) fun t₀ =>
      sumSet (B.wSort ψ) (sumFibre (B.wSort ψ)
        (cons t₀ (consList ((List.range spec.members.length).map fun m =>
          holeFam ρp ((IdssMem B ψ).getD m []) fun vs =>
            SetTheory.app (X m) (tupW ((usOf spec ψ).getD m 0) vs)) ρp))
        (rawChains B C ψ c))
  inj := fun ψ _ j fs => injW (B.wSort ψ) j (if B.wSort ψ = 0 then pt else mkTower (fs ++ [pt]))
  nctors := fun c => (spec.members.getD c default).ctors.length
  ctorName := fun c j => ((spec.members.getD c default).ctors.getD j default).cv.name
  fields := fun ψ c j => C.fields c j ψ
  resIdx := fun ψ c j => C.resIdx c j ψ

private theorem blockLfpDatum_restrict {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁) (ψ : LevelParam → Nat) :
    let D := blockLfpDatum B C
    let ψ' := restrictLP spec.lps ψ
    D.w ψ' = D.w ψ ∧
    D.params ψ' = D.params ψ ∧
    (∀ c, D.pars c ψ' = D.pars c ψ) ∧
    (∀ c, D.ids c ψ' = D.ids c ψ) ∧
    (∀ c, D.u c ψ' = D.u c ψ) ∧
    usOf spec ψ' = usOf spec ψ ∧
    uJoint spec ψ' = uJoint spec ψ ∧
    IdssMem B ψ' = IdssMem B ψ ∧
    (∀ c j, D.fields ψ' c j = D.fields ψ c j) ∧
    (∀ c j, D.resIdx ψ' c j = D.resIdx ψ c j) ∧
    stepBody B C ψ' = stepBody B C ψ := by
  intro D ψ'
  have hrid : restrictLP spec.lps ψ' = ψ' := restrictLP_eq fun p hp => restrictLP_mem ψ hp
  have hwEq : B.wSort ψ' = B.wSort ψ := by rw [B.wSort_eq, B.wSort_eq, hrid]
  have hpEq : Params B ψ' = Params B ψ := by unfold Params; rw [B.abSyn_restrict]
  have hparsEq : ∀ c, ParsMem B c ψ' = ParsMem B c ψ := fun c => by
    unfold ParsMem; rw [B.abMem_restrict]
  have hIdssEq : IdssMem B ψ' = IdssMem B ψ := by
    unfold IdssMem IdsMem
    apply List.map_congr_left
    intro m _; rw [B.abMem_restrict]
  have husEq : usOf spec ψ' = usOf spec ψ := by
    unfold usOf uComp
    apply List.map_congr_left
    intro m _; rw [hrid]
  have huJEq : uJoint spec ψ' = uJoint spec ψ := by
    unfold uJoint; rw [husEq]
  have hstepEq : stepBody B C ψ' = stepBody B C ψ := by
    unfold stepBody compStepAV stepChains stepChain
    rw [hwEq, husEq, huJEq, hIdssEq]
    congr 1; congr 1
    apply List.map_congr_left
    intro c _
    congr 1; congr 1
    apply List.map_congr_left
    intro j _
    rw [C.fields_restrict, C.resIdx_restrict]
  exact ⟨hwEq, hpEq, hparsEq, fun c => by simp [D, blockLfpDatum, hIdssEq],
    fun c => by simp [D, blockLfpDatum, husEq], husEq, huJEq, hIdssEq,
    fun c j => C.fields_restrict c j ψ, fun c j => C.resIdx_restrict c j ψ, hstepEq⟩

private theorem fieldsOk_of_sat_and_small {w : Nat} :
    ∀ {Fs Δ : List AnnotTerm} {ρ : Nat → V},
      Sat V Δ ρ →
      (∀ i, i < Fs.length → ∀ σ : Nat → V, Sat V ((Fs.take i).reverse ++ Δ) σ →
        WellDenotedV V σ (Fs.getD i default)) →
      TeleSmallSat V w Δ Fs →
      FieldsOkB w ρ Fs ∧ FieldsValid ρ Fs
  | [], _, _, _, _, _ => ⟨trivial, trivial⟩
  | F :: Fs, Δ, ρ, hΔ, hwd, hsm => by
    have h0 := hwd 0 (by simp) ρ (by simpa using hΔ)
    have hrec : ∀ a, a ∈ˢ interp V ρ F → FieldsOkB w (cons a ρ) Fs ∧ FieldsValid (cons a ρ) Fs :=
      fun a ha =>
        fieldsOk_of_sat_and_small (Sat_cons V hΔ ha)
          (fun i hi σ hσ => by
            have := hwd (i + 1) (by simp; omega) σ (by
              simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hσ)
            simpa using this)
          hsm.2
    exact ⟨⟨h0.1, hsm.1 ρ hΔ, fun a ha => (hrec a ha).1⟩, ⟨h0.2, fun a ha => (hrec a ha).2⟩⟩

private theorem sat_consList_of_spineFit :
    ∀ {Fs Δ : List AnnotTerm} {ρ : Nat → V} {fs : List V},
      Sat V Δ ρ → SpineFit ρ Fs fs → Sat V (Fs.reverse ++ Δ) (consList fs ρ)
  | [], _, _, [], hΔ, _ => by simpa [consList] using hΔ
  | [], _, _, _ :: _, _, hsp => hsp.elim
  | _ :: _, _, _, [], _, hsp => hsp.elim
  | F :: Fs, Δ, ρ, f :: fs, hΔ, ⟨hf, hsp⟩ => by
    simpa [List.reverse_cons, List.append_assoc, consList] using
      sat_consList_of_spineFit (Sat_cons V hΔ hf) hsp

private theorem rawChain_ok_and_stepChain_eq {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁)
    {ψ : LevelParam → Nat} {ρp : Nat → V} (hρp : Sat V (Params B ψ).reverse ρp) :
    let D := blockLfpDatum B C
    let Is := fun c => D.idx ψ ρp c
    (∀ X, InTupleSpace (D.w ψ) D.N Is X → ∀ c, c < D.N → ∀ j, j < D.nctors c →
      FieldsOkB (D.w ψ) (D.frame ψ ρp X) (D.fields ψ c j) ∧
      FieldsValid (D.frame ψ ρp X) (D.fields ψ c j) ∧
      ∀ t₀, t₀ ∈ˢ Is c →
        FieldsOkB (D.w ψ) (cons t₀ (D.frame ψ ρp X)) (rawChain B C ψ c j)) ∧
    (∀ G, G ∈ˢ famSpace (D.w ψ) (jointIdxSet (uJoint spec ψ) D.k Is) →
      ∀ c, c < D.k → ∀ t₀, t₀ ∈ˢ Is c →
        SumFieldsOkB (D.w ψ) (cons t₀ (cons G ρp)) (stepChains B C ψ c) ∧
        SumFieldsValid (cons t₀ (cons G ρp)) (stepChains B C ψ c) ∧
        sumFibre (D.w ψ) (cons t₀ (cons G ρp)) (stepChains B C ψ c) =
          sumFibre (D.w ψ) (cons t₀ (D.frame ψ ρp (unpackJoint Is G))) (rawChains B C ψ c)) := by
  intro D Is
  obtain ⟨hCI, hIdEq⟩ := extractCompIdxsOk u h B u₁ hac₁ ψ ρp hρp
  have hIdssLen : (IdssMem B ψ).length = spec.members.length := by simp [IdssMem]
  have hFrameEq : ∀ X : Nat → V, D.frame ψ ρp X =
      consList ((List.range spec.members.length).map fun m =>
        holeFam ρp (IdsMem B m ψ) fun vs => SetTheory.app (X m) (tupW (uComp spec m ψ) vs)) ρp := by
    intro X
    unfold LfpDatum.frame LfpDatum.holeVal
    dsimp only [D, blockLfpDatum]
    congr 1
    apply List.map_congr_left
    intro m hm
    have hmLt : m < spec.members.length := List.mem_range.mp hm
    rw [IdssMem_getD B hmLt ψ, usOf_getD spec hmLt ψ]
  have hSatFrame : ∀ X, InTupleSpace (D.w ψ) D.N Is X → Sat V (Δh B ψ) (D.frame ψ ρp X) := by
    intro X hX
    rw [hFrameEq X]
    refine sat_Δh_of_inTupleSpace h B hρp (fun m hm => ?_) hIdEq
    have := hX m hm
    simpa only [Is, LfpDatum.idx, D, blockLfpDatum, usOf_getD spec hm ψ, IdssMem_getD B hm ψ] using this
  have hPart1 : ∀ X, InTupleSpace (D.w ψ) D.N Is X → ∀ c, c < D.N → ∀ j, j < D.nctors c →
      FieldsOkB (D.w ψ) (D.frame ψ ρp X) (D.fields ψ c j) ∧
      FieldsValid (D.frame ψ ρp X) (D.fields ψ c j) ∧
      ∀ t₀, t₀ ∈ˢ Is c →
        FieldsOkB (D.w ψ) (cons t₀ (D.frame ψ ρp X)) (rawChain B C ψ c j) := by
    intro X hX c hc j hj
    have hcSpec : c < spec.members.length := hc
    have hmemGet : spec.members[c]? = some (spec.members[c]) := List.getElem?_eq_getElem hcSpec
    have hgetMem : spec.members.getD c default = spec.members[c] := by
      rw [List.getD_eq_getElem?_getD, hmemGet]; rfl
    have hjMem : j < (spec.members[c]).ctors.length := by
      simpa only [D, blockLfpDatum, hgetMem] using hj
    have hctorGet : (spec.members[c]).ctors[j]? = some ((spec.members[c]).ctors[j]) :=
      List.getElem?_eq_getElem hjMem
    obtain ⟨_, hnfLen, hresLen, _, _, _, hnfWd, hSmall, _, _, hResFit, _, _, _, _, _, _⟩ :=
      C.ctor_data c hcSpec _ hmemGet j hjMem _ hctorGet ψ
    have hSatX : Sat V (Δh B ψ) (D.frame ψ ρp X) := hSatFrame X hX
    obtain ⟨hFok, hFval⟩ := fieldsOk_of_sat_and_small hSatX (by rwa [hnfLen]) hSmall
    refine ⟨hFok, hFval, fun t₀ ht₀ => ?_⟩
    have hsh0 : shiftE 1 0 (cons t₀ (D.frame ψ ρp X)) = D.frame ψ ρp X := by
      rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
    have hLiftOk : FieldsOkB (D.w ψ) (cons t₀ (D.frame ψ ρp X)) (liftFields 1 0 (D.fields ψ c j)) :=
      (FieldsOkB_liftFields (w := D.w ψ) (n := 1)).mpr (hsh0.symm ▸ hFok)
    have hIdsLenC : ((IdssMem B ψ).getD c []).length = (spec.members[c]).nIdx := by
      rw [IdssMem_getD B hcSpec ψ]
      obtain ⟨mem', hmem', _, _, _, hlenM, _⟩ := B.mem_reads c hcSpec ψ
      obtain rfl := Option.some.inj (hmemGet.symm.trans hmem')
      simp [IdsMem, hlenM]
    refine FieldsOkB_append_idxEq hLiftOk fun fs hspL => ?_
    have hspF : SpineFit (D.frame ψ ρp X) (D.fields ψ c j) fs := by
      have := (spineFit_liftFields 1 (σ := cons t₀ (D.frame ψ ρp X))).mp hspL
      rwa [hsh0] at this
    have hfsLen : fs.length = (C.fields c j ψ).length := hspF.length_eq
    have hSatFs : Sat V ((D.fields ψ c j).reverse ++ Δh B ψ) (consList fs (D.frame ψ ρp X)) :=
      sat_consList_of_spineFit hSatX hspF
    have hResWd := (hResFit _ hSatFs).1
    intro eq heq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp heq
    have hlLt : l < ((IdssMem B ψ).getD c []).length := List.mem_range.mp hl
    have hlRes : l < (C.resIdx c j ψ).length := by omega
    have hResMem : (C.resIdx c j ψ).getD l default ∈ C.resIdx c j ψ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlRes]; exact List.getElem_mem hlRes
    refine ⟨?_, ?_⟩
    · show WellDenoted V (consList fs (cons t₀ (D.frame ψ ρp X)))
        (((C.resIdx c j ψ).getD l default).liftN 1 (C.fields c j ψ).length)
      rw [WellDenoted_liftN, ← hfsLen, shiftE_one_consList_cons]
      exact (hResWd _ hResMem).1
    · have hbv : interp V (consList fs (cons t₀ (D.frame ψ ρp X))) (.bvar (C.fields c j ψ).length) = t₀ := by
        rw [interp_bvar, ← hfsLen, show fs.length = 0 + fs.length by omega, consList_apply_add]; rfl
      have hIdxBnd : FieldsBound ((usOf spec ψ).getD c 0) ρp ((IdssMem B ψ).getD c []) :=
        (hCI.2 c (by omega)).2.1.2
      exact projAV_wellDenoted_tower (w := (usOf spec ψ).getD c 0) (Fs := (IdssMem B ψ).getD c [])
        (ρ := ρp) trivial (by rw [hbv]; exact ht₀) hIdxBnd hlLt
  refine ⟨hPart1, fun G hG c hc t₀ ht₀ => ?_⟩
  have hX : InTupleSpace (D.w ψ) D.N Is (unpackJoint Is G) := unpackJoint_mem hCI.1 hG
  let τ := stepSubst (uJoint spec ψ) spec.members.length (usOf spec ψ) (IdssMem B ψ)
  have hG' : G ∈ˢ famSpace (D.w ψ) (jointIdxSet (uJoint spec ψ) (IdssMem B ψ).length
      (fun c => idxSet ((usOf spec ψ).getD c 0) ρp ((IdssMem B ψ).getD c []))) := by
    rw [hIdssLen]; exact hG
  have hτOk : ∀ j, WellDenotedV V (cons t₀ (cons G ρp)) (τ j) :=
    stepSubst_wellDenotedV hIdssLen hCI hG'
  have hSubstE0 : substE V τ 0 (cons t₀ (cons G ρp)) = D.frame ψ ρp (unpackJoint Is G) := by
    exact substE_stepSubst (t₀ := t₀) hIdssLen hCI hG'
  have hPerJ : ∀ j, j < D.nctors c →
      FieldsOkB (D.w ψ) (cons t₀ (cons G ρp)) (stepChain B C ψ c j) ∧
      FieldsValid (cons t₀ (cons G ρp)) (stepChain B C ψ c j) ∧
      towerSet (D.w ψ) (teleOfFields (cons t₀ (cons G ρp)) (stepChain B C ψ c j)) =
        towerSet (D.w ψ) (teleOfFields (cons t₀ (D.frame ψ ρp (unpackJoint Is G))) (rawChain B C ψ c j)) := by
    intro j hj
    have hcSpec : c < spec.members.length := hc
    have hmemGet : spec.members[c]? = some (spec.members[c]) := List.getElem?_eq_getElem hcSpec
    have hgetMem : spec.members.getD c default = spec.members[c] := by
      rw [List.getD_eq_getElem?_getD, hmemGet]; rfl
    have hjMem : j < (spec.members[c]).ctors.length := by simpa only [D, blockLfpDatum, hgetMem] using hj
    have hctorGet : (spec.members[c]).ctors[j]? = some ((spec.members[c]).ctors[j]) :=
      List.getElem?_eq_getElem hjMem
    obtain ⟨_, hnfLen, hresLen, _, _, _, _, _, _, _, hResFit, _, _, _, _, _, _⟩ :=
      C.ctor_data c hcSpec _ hmemGet j hjMem _ hctorGet ψ
    obtain ⟨hFok, hFval, _⟩ := hPart1 (unpackJoint Is G) hX c hc j hj
    have hSatX : Sat V (Δh B ψ) (D.frame ψ ρp (unpackJoint Is G)) := hSatFrame _ hX
    have hSFok : FieldsOkB (D.w ψ) (cons t₀ (cons G ρp)) (stepFields τ 0 (C.fields c j ψ)) :=
      stepFields_fieldsOkB 0 (C.fields c j ψ) (cons t₀ (cons G ρp))
        (fun i => by rw [shiftE_zero_zero]; exact (hτOk i).1) (by rw [hSubstE0]; exact hFok)
    have hSFval : FieldsValid (cons t₀ (cons G ρp)) (stepFields τ 0 (C.fields c j ψ)) :=
      stepFields_fieldsValid 0 (C.fields c j ψ) (cons t₀ (cons G ρp))
        (fun i => by rw [shiftE_zero_zero]; exact (hτOk i).2) (by rw [hSubstE0]; exact hFval)
    have hIdsLenC : ((IdssMem B ψ).getD c []).length = (spec.members[c]).nIdx := by
      rw [IdssMem_getD B hcSpec ψ]
      obtain ⟨mem', hmem', _, _, _, hlenM, _⟩ := B.mem_reads c hcSpec ψ
      obtain rfl := Option.some.inj (hmemGet.symm.trans hmem')
      simp [IdsMem, hlenM]
    have hEqOkVal : ∀ fs : List V, SpineFit (cons t₀ (cons G ρp)) (stepFields τ 0 (C.fields c j ψ)) fs →
        EqsOk (consList fs (cons t₀ (cons G ρp)))
          (stepEqs τ ((IdssMem B ψ).getD c []).length (C.fields c j ψ).length (C.resIdx c j ψ)) ∧
        AnnotValid V (consList fs (cons t₀ (cons G ρp)))
          (idxEqAV (stepEqs τ ((IdssMem B ψ).getD c []).length (C.fields c j ψ).length (C.resIdx c j ψ))) := by
      intro fs hspS
      have hspF : SpineFit (D.frame ψ ρp (unpackJoint Is G)) (C.fields c j ψ) fs := by
        have := (stepFields_spineFit τ 0 (C.fields c j ψ) (cons t₀ (cons G ρp)) fs).mp hspS
        rwa [hSubstE0] at this
      have hfsLen : fs.length = (C.fields c j ψ).length := hspF.length_eq
      have hSubstFs : substE V τ fs.length (consList fs (cons t₀ (cons G ρp))) =
          consList fs (D.frame ψ ρp (unpackJoint Is G)) := by
        have h1 := substE_consList V τ fs 0 (cons t₀ (cons G ρp))
        simpa only [Nat.add_zero, hSubstE0] using h1
      have hshFs : shiftE fs.length 0 (consList fs (cons t₀ (cons G ρp))) = cons t₀ (cons G ρp) :=
        shiftE_consList fs (cons t₀ (cons G ρp))
      have hSatFs : Sat V ((C.fields c j ψ).reverse ++ Δh B ψ) (consList fs (D.frame ψ ρp (unpackJoint Is G))) :=
        sat_consList_of_spineFit hSatX hspF
      have hResWd := (hResFit _ hSatFs).1
      have hEach : ∀ eq ∈ stepEqs τ ((IdssMem B ψ).getD c []).length (C.fields c j ψ).length (C.resIdx c j ψ),
          WellDenotedV V (consList fs (cons t₀ (cons G ρp))) eq.1 ∧
          WellDenotedV V (consList fs (cons t₀ (cons G ρp))) eq.2 := by
        intro eq heq
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp heq
        have hlLt : l < ((IdssMem B ψ).getD c []).length := List.mem_range.mp hl
        have hlRes : l < (C.resIdx c j ψ).length := by omega
        have hResMem : (C.resIdx c j ψ).getD l default ∈ C.resIdx c j ψ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlRes]; exact List.getElem_mem hlRes
        have hbv : interp V (consList fs (cons t₀ (cons G ρp))) (.bvar (C.fields c j ψ).length) = t₀ := by
          rw [interp_bvar, ← hfsLen, show fs.length = 0 + fs.length by omega, consList_apply_add]; rfl
        have hIdxBnd : FieldsBound ((usOf spec ψ).getD c 0) ρp ((IdssMem B ψ).getD c []) :=
          (hCI.2 c (by omega)).2.1.2
        refine ⟨⟨WellDenoted_substAV V _ _ _ (fun i => by rw [← hfsLen, hshFs]; exact (hτOk i).1)
            (by rw [← hfsLen, hSubstFs]; exact (hResWd _ hResMem).1),
          AnnotValid_substAV V _ _ _ (fun i => by rw [← hfsLen, hshFs]; exact (hτOk i).2)
            (by rw [← hfsLen, hSubstFs]; exact (hResWd _ hResMem).2)⟩,
          ⟨projAV_wellDenoted_tower (w := (usOf spec ψ).getD c 0) (Fs := (IdssMem B ψ).getD c [])
            (ρ := ρp) trivial (by rw [hbv]; exact ht₀) hIdxBnd hlLt,
           projAV_validV trivial⟩⟩
      exact ⟨fun eq heq => ⟨(hEach eq heq).1.1, (hEach eq heq).2.1⟩,
        idxEqAV_validV fun eq heq => ⟨(hEach eq heq).1.2, (hEach eq heq).2.2⟩⟩
    have hStepOk : FieldsOkB (D.w ψ) (cons t₀ (cons G ρp)) (stepChain B C ψ c j) :=
      FieldsOkB_append_idxEq hSFok fun fs hsp => (hEqOkVal fs hsp).1
    have hStepVal : FieldsValid (cons t₀ (cons G ρp)) (stepChain B C ψ c j) :=
      FieldsValid_append_one hSFval fun fs hsp => (hEqOkVal fs hsp).2
    have hTowerEq : towerSet (D.w ψ) (teleOfFields (cons t₀ (cons G ρp)) (stepChain B C ψ c j)) =
        towerSet (D.w ψ) (teleOfFields (cons t₀ (D.frame ψ ρp (unpackJoint Is G))) (rawChain B C ψ c j)) := by
      have hlen1 : (stepFields τ 0 (C.fields c j ψ)).length = (C.fields c j ψ).length :=
        stepFields_length τ 0 _
      have hlen2 : (liftFields 1 0 (C.fields c j ψ)).length = (C.fields c j ψ).length :=
        liftFields_length 1 _ 0
      have hlenSC : (stepChain B C ψ c j).length = (C.fields c j ψ).length + 1 := by
        dsimp only [stepChain]; rw [List.length_append, List.length_singleton, hlen1]
      have hlenRC : (rawChain B C ψ c j).length = (C.fields c j ψ).length + 1 := by
        dsimp only [rawChain]; rw [List.length_append, List.length_singleton, hlen2]
      refine teleOfFields_eq_of_eq (hlenSC.trans hlenRC.symm) fun vs hvs _ => ?_
      rw [hlenSC] at hvs
      by_cases hlt : vs.length < (C.fields c j ψ).length
      · have hgetS : (stepChain B C ψ c j).getD vs.length default =
            AnnotTerm.substAV τ ((C.fields c j ψ).getD vs.length default) vs.length := by
          have aux : ∀ (k : Nat) (Fs : List AnnotTerm) (i : Nat), i < Fs.length →
              (stepFields τ k Fs).getD i default = AnnotTerm.substAV τ (Fs.getD i default) (k + i) := by
            intro k Fs
            induction Fs generalizing k with
            | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
            | cons F Fs ih =>
              intro i hi
              cases i with
              | zero => simp [stepFields]
              | succ i =>
                simp only [stepFields, List.getD_cons_succ]
                rw [ih (k + 1) i (by simpa using hi), show k + 1 + i = k + (i + 1) by omega]
          dsimp only [stepChain]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen1]; exact hlt),
            ← List.getD_eq_getElem?_getD, aux 0 _ vs.length hlt, Nat.zero_add]
        have hgetR : (rawChain B C ψ c j).getD vs.length default =
            ((C.fields c j ψ).getD vs.length default).liftN 1 vs.length := by
          have aux : ∀ (k : Nat) (Fs : List AnnotTerm) (i : Nat), i < Fs.length →
              (liftFields 1 k Fs).getD i default = (Fs.getD i default).liftN 1 (k + i) := by
            intro k Fs
            induction Fs generalizing k with
            | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
            | cons F Fs ih =>
              intro i hi
              cases i with
              | zero => simp [liftFields]
              | succ i =>
                simp only [liftFields, List.getD_cons_succ]
                rw [ih (k + 1) i (by simpa using hi), show k + 1 + i = k + (i + 1) by omega]
          dsimp only [rawChain]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen2]; exact hlt),
            ← List.getD_eq_getElem?_getD, aux 0 _ vs.length hlt, Nat.zero_add]
        rw [hgetS, hgetR, interp_substAV, interp_liftN, shiftE_one_consList_cons]
        have hsubVs : substE V τ vs.length (consList vs (cons t₀ (cons G ρp))) =
            consList vs (D.frame ψ ρp (unpackJoint Is G)) := by
          have h1 := substE_consList V τ vs 0 (cons t₀ (cons G ρp))
          simpa only [Nat.add_zero, hSubstE0] using h1
        rw [hsubVs]
      · have heqLen : vs.length = (C.fields c j ψ).length := by omega
        have hgetS : (stepChain B C ψ c j).getD vs.length default =
            idxEqAV (stepEqs τ ((IdssMem B ψ).getD c []).length (C.fields c j ψ).length (C.resIdx c j ψ)) := by
          dsimp only [stepChain]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen1]; omega),
            show vs.length - (stepFields τ 0 (C.fields c j ψ)).length = 0 by omega]; rfl
        have hgetR : (rawChain B C ψ c j).getD vs.length default =
            idxEqAV (rawEqs ((IdssMem B ψ).getD c []).length (C.fields c j ψ).length (C.resIdx c j ψ)) := by
          dsimp only [rawChain]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen2]; omega),
            show vs.length - (liftFields 1 0 (C.fields c j ψ)).length = 0 by omega]; rfl
        rw [hgetS, hgetR, idxEqAV_interp, idxEqAV_interp]
        refine truthVal_congr ?_
        have hsubVs : substE V τ vs.length (consList vs (cons t₀ (cons G ρp))) =
            consList vs (D.frame ψ ρp (unpackJoint Is G)) := by
          have h1 := substE_consList V τ vs 0 (cons t₀ (cons G ρp))
          simpa only [Nat.add_zero, hSubstE0] using h1
        have hEachEq : ∀ l : Nat,
            interp V (consList vs (cons t₀ (cons G ρp)))
              (AnnotTerm.substAV τ ((C.resIdx c j ψ).getD l default) (C.fields c j ψ).length) =
            interp V (consList vs (cons t₀ (D.frame ψ ρp (unpackJoint Is G))))
              (((C.resIdx c j ψ).getD l default).liftN 1 (C.fields c j ψ).length) := fun l => by
          rw [← heqLen, interp_substAV, interp_liftN, hsubVs, shiftE_one_consList_cons]
        have hProjEq : ∀ l : Nat,
            interp V (consList vs (cons t₀ (cons G ρp))) (projAV l (.bvar (C.fields c j ψ).length)) =
            interp V (consList vs (cons t₀ (D.frame ψ ρp (unpackJoint Is G))))
              (projAV l (.bvar (C.fields c j ψ).length)) := fun l => by
          rw [projAV_interp, projAV_interp, interp_bvar, interp_bvar, ← heqLen,
            show vs.length = 0 + vs.length by omega, consList_apply_add, consList_apply_add]; rfl
        unfold EqAll stepEqs rawEqs
        constructor
        · intro hall e he
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
          have h1 := hall _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
          rwa [hEachEq l, hProjEq l] at h1
        · intro hall e he
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
          have h1 := hall _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
          rwa [← hEachEq l, ← hProjEq l] at h1
    exact ⟨hStepOk, hStepVal, hTowerEq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro Fs hFs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hFs
    exact (hPerJ j (List.mem_range.mp hj)).1
  · intro Fs hFs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hFs
    exact (hPerJ j (List.mem_range.mp hj)).2.1
  · funext j
    unfold sumFibre stepChains rawChains
    by_cases hj : j < D.nctors c
    · have hj' : j < (spec.members.getD c default).ctors.length := hj
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj']
      exact (hPerJ j hj).2.2
    · have hj' : ¬ (j < (spec.members.getD c default).ctors.length) := hj
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hj')]
      rfl

private theorem blockLfpDatum_maps {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (ρp : Nat → V) (hρp : Sat V (Params B ψ).reverse ρp) :
    let D := blockLfpDatum B C
    MapsTuple (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) := by
  intro D X hX c hc
  have h1 := (rawChain_ok_and_stepChain_eq u h B u₁ hac₁ C hρp).1 X hX c hc
  show D.Φ ψ ρp X c ∈ˢ piSet (D.idx ψ ρp c) (fun _ => univ (D.w ψ))
  rw [← piR_pos (Nat.succ_ne_zero (D.w ψ))]
  dsimp only [D, blockLfpDatum, LfpDatum.idx]
  refine lamR_mem fun t₀ ht₀ => sumSet_univ_of_okB (V := V) fun Fs hFs => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hFs
  exact (h1 j (List.mem_range.mp hj)).2.2 t₀ ht₀

private theorem blockLfpDatum_fibre {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (_h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (_hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (ρp : Nat → V) (_hρp : Sat V (Params B ψ).reverse ρp) :
    let D := blockLfpDatum B C
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X → ∀ c, c < D.N →
      ∀ t, t ∈ˢ D.idx ψ ρp c → ∀ x,
        x ∈ˢ SetTheory.app (D.Φ ψ ρp X c) t ↔
          ∃ j fs, D.HFits ψ ρp X t c j fs ∧ x = D.inj ψ c j fs := by
  intro D X _ c hc t ht x
  have hcSpec : c < spec.members.length := hc
  have hmemGet : spec.members[c]? = some (spec.members[c]) := List.getElem?_eq_getElem hcSpec
  have hgetMem : spec.members.getD c default = spec.members[c] := by
    rw [List.getD_eq_getElem?_getD, hmemGet]; rfl
  have hIdsLenC : (D.ids c ψ).length = (spec.members[c]).nIdx := by
    dsimp only [D, blockLfpDatum]
    rw [IdssMem_getD B hcSpec ψ]
    obtain ⟨mem', hmem', _, _, _, hlenM, _⟩ := B.mem_reads c hcSpec ψ
    obtain rfl := Option.some.inj (hmemGet.symm.trans hmem')
    simp [IdsMem, hlenM]
  have hsh0 : shiftE 1 0 (cons t (D.frame ψ ρp X)) = D.frame ψ ρp X := by
    rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
  have hApp : SetTheory.app (D.Φ ψ ρp X c) t =
      sumSet (D.w ψ) (sumFibre (D.w ψ) (cons t (D.frame ψ ρp X)) (rawChains B C ψ c)) := by
    exact app_lamR_pos (Nat.succ_ne_zero (B.wSort ψ)) ht
  rw [hApp]
  have hEqIff : ∀ j (hj : j < D.nctors c) (fs : List V),
      fs.length = (C.fields c j ψ).length →
      (EqAll (consList fs (cons t (D.frame ψ ρp X)))
        (rawEqs ((IdssMem B ψ).getD c []).length (C.fields c j ψ).length (C.resIdx c j ψ)) ↔
      ∀ l, l < (D.ids c ψ).length → ∃ e, (D.resIdx ψ c j)[l]? = some e ∧
        interp V (consList fs (D.frame ψ ρp X)) e = projS l t) := by
    intro j hj fs hfsLen
    have hjMem : j < (spec.members[c]).ctors.length := by simpa only [D, blockLfpDatum, hgetMem] using hj
    have hctorGet : (spec.members[c]).ctors[j]? = some ((spec.members[c]).ctors[j]) :=
      List.getElem?_eq_getElem hjMem
    obtain ⟨_, _, hresLen, _⟩ := C.ctor_data c hcSpec _ hmemGet j hjMem _ hctorGet ψ
    constructor
    · intro hall l hl
      have hlRes : l < (C.resIdx c j ψ).length := by omega
      refine ⟨(C.resIdx c j ψ).getD l default, by
        show (C.resIdx c j ψ)[l]? = some ((C.resIdx c j ψ).getD l default)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlRes]; rfl, ?_⟩
      have h1 := hall _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
      dsimp only at h1
      rw [interp_liftN, ← hfsLen, shiftE_one_consList_cons, projAV_interp, interp_bvar,
        show fs.length = 0 + fs.length by omega, consList_apply_add] at h1
      exact h1
    · intro hall eq heq
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp heq
      have hlLt : l < (D.ids c ψ).length := List.mem_range.mp hl
      obtain ⟨e, heGet, heEq⟩ := hall l hlLt
      have hgetE : (C.resIdx c j ψ).getD l default = e := by
        rw [List.getD_eq_getElem?_getD]; exact congrArg (Option.getD · default) heGet
      dsimp only
      rw [hgetE, interp_liftN, ← hfsLen, shiftE_one_consList_cons, projAV_interp, interp_bvar,
        show fs.length = 0 + fs.length by omega, consList_apply_add]
      exact heEq
  constructor
  · intro hx
    by_cases hw0 : D.w ψ = 0
    · rw [hw0] at hx
      obtain ⟨rfl, j, a, ha⟩ := sumSet_zero_elim hx
      by_cases hj : j < D.nctors c
      · have hj' : j < (spec.members.getD c default).ctors.length := hj
        have hgetRC : (rawChains B C ψ c)[j]? = some (rawChain B C ψ c j) := by
          unfold rawChains; rw [List.getElem?_map, List.getElem?_range hj']; rfl
        rw [sumFibre_of_getElem? hgetRC] at ha
        obtain ⟨_, fs, hspL, hall⟩ := restricted_member_zero ha
        have hspF : SpineFit (D.frame ψ ρp X) (D.fields ψ c j) fs := by
          have := (spineFit_liftFields 1 (σ := cons t (D.frame ψ ρp X))).mp hspL
          rwa [hsh0] at this
        refine ⟨j, fs, ⟨hj, hspF, (hEqIff j hj fs hspF.length_eq).mp hall⟩, ?_⟩
        dsimp only [D, blockLfpDatum] at hw0 ⊢
        rw [hw0, injW_zero]
      · have hj' : ¬ (j < (spec.members.getD c default).ctors.length) := hj
        have hnone : (rawChains B C ψ c)[j]? = none := by
          unfold rawChains
          rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hj')]; rfl
        unfold sumFibre at ha; rw [hnone] at ha; exact absurd ha (not_mem_empty _)
    · obtain ⟨j, a, ha, rfl⟩ := sumSet_elim hw0 hx
      by_cases hj : j < D.nctors c
      · have hj' : j < (spec.members.getD c default).ctors.length := hj
        have hgetRC : (rawChains B C ψ c)[j]? = some (rawChain B C ψ c j) := by
          unfold rawChains; rw [List.getElem?_map, List.getElem?_range hj']; rfl
        rw [sumFibre_of_getElem? hgetRC] at ha
        obtain ⟨hspL, _, hall, haEq⟩ := restricted_member_elim hw0 ha
        have hspF : SpineFit (D.frame ψ ρp X) (D.fields ψ c j)
            (projList (liftFields 1 0 (C.fields c j ψ)).length a) := by
          have := (spineFit_liftFields 1 (σ := cons t (D.frame ψ ρp X))).mp hspL
          rwa [hsh0] at this
        refine ⟨j, projList (liftFields 1 0 (C.fields c j ψ)).length a,
          ⟨hj, hspF, (hEqIff j hj _ hspF.length_eq).mp hall⟩, ?_⟩
        dsimp only [D, blockLfpDatum] at hw0 ⊢
        rw [injW_pos hw0]
        simp only [hw0, ↓reduceIte]
        rw [← haEq]
      · have hj' : ¬ (j < (spec.members.getD c default).ctors.length) := hj
        have hnone : (rawChains B C ψ c)[j]? = none := by
          unfold rawChains
          rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hj')]; rfl
        unfold sumFibre at ha; rw [hnone] at ha; exact absurd ha (not_mem_empty _)
  · rintro ⟨j, fs, ⟨hj, hspF, hall⟩, rfl⟩
    have hj' : j < (spec.members.getD c default).ctors.length := hj
    have hgetRC : (rawChains B C ψ c)[j]? = some (rawChain B C ψ c j) := by
      unfold rawChains; rw [List.getElem?_map, List.getElem?_range hj']; rfl
    have hspL : SpineFit (cons t (D.frame ψ ρp X)) (liftFields 1 0 (C.fields c j ψ)) fs :=
      (spineFit_liftFields 1).mpr (by rw [hsh0]; exact hspF)
    have hEqA := (hEqIff j hj fs hspF.length_eq).mpr hall
    have hmemF : (if D.w ψ = 0 then (pt : V) else mkTower (fs ++ [pt])) ∈ˢ
        sumFibre (D.w ψ) (cons t (D.frame ψ ρp X)) (rawChains B C ψ c) j := by
      rw [sumFibre_of_getElem? hgetRC]
      exact restricted_member_intro hspL hEqA
    exact injW_mem hmemF

private theorem blockLfpDatum_fitAcc {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (ρp : Nat → V) (hρp : Sat V (Params B ψ).reverse ρp) :
    let D := blockLfpDatum B C
    ∃ A, (D.w ψ ≠ 0 → A ∈ˢ (univ (D.w ψ) : V)) ∧ D.FitAcc ψ ρp A := by
  intro D
  let ψ' := restrictLP spec.lps ψ
  obtain ⟨hwEq, hpEq, _, hidsEq, huEq, _, _, _, hfEq, hrEq, _⟩ := blockLfpDatum_restrict B C ψ
  have hρp' : Sat V (Params B ψ').reverse ρp := by
    have hpEq' : Params B ψ' = Params B ψ := hpEq
    rwa [hpEq']
  obtain ⟨_, hIdEq'⟩ := extractCompIdxsOk u h B u₁ hac₁ ψ' ρp hρp'
  have hcov : ContCoverAt u₁.mp.base2 spec.posCtx ψ' (D.w ψ') :=
    ContCoverAt.ofEnvModelUEx u₁
      (fun n hn => List.mem_reverse.mp hn)
      (fun bs hbs => by
        simp only [UniformBlockSpec.posCtx, Option.some.injEq] at hbs
        subst hbs
        dsimp only [D, blockLfpDatum]
        rw [B.wSort_eq, restrictLP_eq fun p hp => restrictLP_mem ψ hp])
  have hdom : ∀ X, InTupleSpace (D.w ψ') D.N (D.idx ψ' ρp) X → Sat V (Δh B ψ') (D.frame ψ' ρp X) := by
    intro X hX
    have hFr : D.frame ψ' ρp X =
        consList ((List.range spec.members.length).map fun m =>
          holeFam ρp (IdsMem B m ψ') fun vs => SetTheory.app (X m) (tupW (uComp spec m ψ') vs)) ρp := by
      unfold LfpDatum.frame LfpDatum.holeVal
      dsimp only [D, blockLfpDatum]
      congr 1; apply List.map_congr_left
      intro m hm; have hmLt := List.mem_range.mp hm
      rw [IdssMem_getD B hmLt ψ', usOf_getD spec hmLt ψ']
    rw [hFr]
    refine sat_Δh_of_inTupleSpace h B hρp' (fun m hm => ?_) hIdEq'
    have := hX m hm
    simpa only [LfpDatum.idx, D, blockLfpDatum, usOf_getD spec hm ψ', IdssMem_getD B hm ψ'] using this
  have hPerCtor : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      ∃ A : V, SmallAt (D.w ψ') A ∧
        ∀ X, InTupleSpace (D.w ψ') D.N (D.idx ψ' ρp) X → ∀ (t : V) (fs : List V),
          D.HFits ψ' ρp X t c j fs → ∃ (B' : V) (g : V → Nat × V × V), B' ⊆ˢ A ∧
            (∀ b, b ∈ˢ B' → InTup D.N (D.idx ψ' ρp) X (g b)) ∧
            ∀ X', InTupleSpace (D.w ψ') D.N (D.idx ψ' ρp) X' →
              (∀ b, b ∈ˢ B' → InTup D.N (D.idx ψ' ρp) X' (g b)) →
              D.HFits ψ' ρp X' t c j fs := by
    intro c hc j hj
    have hcSpec : c < spec.members.length := hc
    obtain ⟨mem, _, _, hmem, _, _, _, hctors⟩ := h.ctors_ok c hcSpec
    have hgetMem : spec.members.getD c default = mem := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
    have hjMem : j < mem.ctors.length := by simpa only [D, blockLfpDatum, hgetMem] using hj
    obtain ⟨ct, _, _, _, _, _, _, _, _, hct, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hpt, _, _⟩ := hctors j hjMem
    obtain ⟨_, hnfLen, _, hcurDen, _, _, _, hSmall, _, _, _, hfrCur, hCPCur, hgCur, hstepNf,
      hresSp, hresWs⟩ := C.ctor_data c hcSpec mem hmem j hjMem ct hct ψ'
    have hrid : restrictLP spec.lps ψ' = ψ' := restrictLP_eq fun p hp => restrictLP_mem ψ hp
    rw [hrid] at hcurDen hCPCur hstepNf hresSp
    have hTotH : spec.posCtx.totalHoles = D.k := by
      simp [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, UniformBlockSpec.memberNames,
        D, blockLfpDatum]
    have hIdsAr : ∀ mm, mm < D.k → spec.posCtx.holeAr mm = (D.ids mm ψ').length := fun mm hmm => by
      have hmmSpec : mm < spec.members.length := hmm
      obtain ⟨mem', hmem', _, _, _, hlenM, _⟩ := B.mem_reads mm hmmSpec ψ'
      dsimp only [D, blockLfpDatum]
      rw [IdssMem_getD B hmmSpec ψ']
      simp only [UniformBlockSpec.posCtx, PosCtx.holeAr, PosCtx.k, UniformBlockSpec.memberNames,
        UniformBlockSpec.memberNIdxs, List.length_map, hmmSpec, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_map, hmem', Option.map_some, Option.getD_some,
        IdsMem, List.length_drop, hlenM]
      omega
    exact ctor_fitAcc_of_posTeleD (judgeSoundW_rulesJW u₁.mp) (D := D) (ρp := ρp)
      (ctx := spec.posCtx) (c := c) (j := j) (nF := ct.nF)
      hTotH (Nat.le_refl _) hIdsAr hpt hfrCur hCPCur.toCtxOk hcurDen hgCur
      hdom hstepNf hnfLen hSmall hresSp hresWs hcov (fun _ => hCPCur)
  obtain ⟨A, hAsmall, hAcc'⟩ := fitAcc_of_per_ctor (D := D) (ψ := ψ') (ρp := ρp) hPerCtor
  refine ⟨A, fun hw => by rw [← hwEq]; exact hAsmall (by rwa [hwEq]), ?_⟩
  let D' : LfpDatum V md :=
    { D with
      w := fun _ => D.w ψ'
      u := fun c _ => D.u c ψ'
      ids := fun c _ => D.ids c ψ'
      fields := fun _ c j => D.fields ψ' c j
      resIdx := fun _ c j => D.resIdx ψ' c j }
  have hAccD' : D'.FitAcc ψ ρp A := hAcc'
  exact LfpDatum.FitAcc.congr (D := D') (D' := D) hwEq rfl rfl huEq hidsEq
    (fun _ => rfl) (fun c j _ => hfEq c j) (fun c j _ => hrEq c j) hAccD'

private theorem blockLfpDatum_jointStepOk_and_hmatch {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (ρp : Nat → V) (hρp : Sat V (Params B ψ).reverse ρp) :
    let D := blockLfpDatum B C
    let Is := fun c => D.idx ψ ρp c
    JointStepOk (uJoint spec ψ) (D.w ψ) ρp (usOf spec ψ) (IdssMem B ψ) (stepBody B C ψ) ∧
    (∀ G, G ∈ˢ famSpace (D.w ψ) (jointIdxSet (uJoint spec ψ) (IdssMem B ψ).length Is) →
      ∀ c, c < (IdssMem B ψ).length → ∀ t, t ∈ˢ Is c →
        interp V (cons (inj c t) (cons G ρp)) (stepBody B C ψ) =
          SetTheory.app (D.Φ ψ ρp (unpackJoint Is G) c) t) := by
  intro D Is
  have hDk : D.k = spec.members.length := rfl
  obtain ⟨hCI, _⟩ := extractCompIdxsOk u h B u₁ hac₁ ψ ρp hρp
  have hIdssLen : (IdssMem B ψ).length = spec.members.length := by simp [IdssMem]
  have hStepPart := (rawChain_ok_and_stepChain_eq u h B u₁ hac₁ C hρp).2
  have hTys : ∀ G : V,
      ∀ T ∈ (compIdxTysAV (usOf spec ψ) (IdssMem B ψ)).map (·.liftN 1 0),
        interp V (cons G ρp) T ∈ˢ (univ (uJoint spec ψ) : V) ∧ WellDenotedV V (cons G ρp) T := by
    intro G T hT
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hT
    have hf := (compIdxTysAV_facts hCI).1 T₀ hT₀
    have hsh : shiftE 1 0 (cons G ρp) = ρp := by
      rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
    exact ⟨by rw [interp_liftN, hsh]; exact hf.1,
      by rw [WellDenoted_liftN, hsh]; exact hf.2.1,
      by rw [AnnotValid_liftN, hsh]; exact hf.2.2⟩
  have hCompStep : ∀ G, G ∈ˢ famSpace (D.w ψ) (jointIdxSet (uJoint spec ψ) D.k Is) →
      ∀ c (hc : c < D.k),
        interp V (cons G ρp) (compStepAV B C ψ c) = D.Φ ψ ρp (unpackJoint Is G) c ∧
        interp V (cons G ρp) (compStepAV B C ψ c) ∈ˢ
          piR (D.w ψ + 1) (Is c) (fun _ => univ (D.w ψ)) ∧
        WellDenotedV V (cons G ρp) (compStepAV B C ψ c) := by
    intro G hG c hc
    have hsh : shiftE 1 0 (cons G ρp) = ρp := by
      rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
    obtain ⟨_, hIdxC, hValC⟩ := hCI.2 c (by omega)
    have hIdxFacts := idxTyAV_facts hIdxC
    have hDomEq : interp V (cons G ρp) ((idxTyAV ((usOf spec ψ).getD c 0) ((IdssMem B ψ).getD c [])).liftN 1 0) =
        Is c := by
      rw [interp_liftN, hsh]; exact hIdxFacts.1
    have hDomOk : WellDenotedV V (cons G ρp)
        ((idxTyAV ((usOf spec ψ).getD c 0) ((IdssMem B ψ).getD c [])).liftN 1 0) :=
      ⟨by rw [WellDenoted_liftN, hsh]; exact hIdxFacts.2.2,
       by rw [AnnotValid_liftN, hsh]; exact towerBodyAV_validV hValC⟩
    have hEqΦ : interp V (cons G ρp) (compStepAV B C ψ c) = D.Φ ψ ρp (unpackJoint Is G) c := by
      show lamR (D.w ψ + 1) (interp V (cons G ρp) _) _ = lamR (D.w ψ + 1) (Is c) _
      rw [hDomEq]
      refine lamR_congr fun t₀ ht₀ => ?_
      obtain ⟨hOk, _, hFib⟩ := hStepPart G hG c hc t₀ ht₀
      dsimp only [D, blockLfpDatum, LfpDatum.frame, LfpDatum.holeVal] at hOk hFib ⊢
      rw [sumBodyAV_interp hOk, hFib]; rfl
    have hMem : interp V (cons G ρp) (compStepAV B C ψ c) ∈ˢ
        piR (D.w ψ + 1) (Is c) (fun _ => univ (D.w ψ)) := by
      rw [hEqΦ, piR_pos (Nat.succ_ne_zero _)]
      exact (blockLfpDatum_maps u h B u₁ hac₁ C ψ ρp hρp) _ (unpackJoint_mem hCI.1 hG) c hc
    refine ⟨hEqΦ, hMem, ?_, ?_⟩
    · show WellDenoted V (cons G ρp) (.lam (D.w ψ + 1) _ _)
      rw [WellDenoted_lam]
      refine ⟨hDomOk.1, fun t₀ ht₀ => ?_, fun _ => univ (D.w ψ), fun t₀ ht₀ => ?_,
        fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
      · rw [hDomEq] at ht₀
        exact sumBodyAV_wellDenoted (hStepPart G hG c hc t₀ ht₀).1
      · rw [hDomEq] at ht₀
        obtain ⟨hOk, _, _⟩ := hStepPart G hG c hc t₀ ht₀
        dsimp only [D, blockLfpDatum] at hOk ⊢
        rw [sumBodyAV_interp hOk]; exact sumSet_univ_of_okB (V := V) hOk
    · show AnnotValid V (cons G ρp) (.lam (D.w ψ + 1) _ _)
      rw [AnnotValid_lam]
      refine ⟨hDomOk.2, fun t₀ ht₀ => ?_⟩
      rw [hDomEq] at ht₀
      exact sumBodyAV_validV (hStepPart G hG c hc t₀ ht₀).2.1
  have hDepAt : ∀ G, G ∈ˢ famSpace (D.w ψ) (jointIdxSet (uJoint spec ψ) D.k Is) →
      ∀ c, c < D.k → ∀ t₀, t₀ ∈ˢ Is c →
        interp V (cons (inj c t₀) (cons G ρp)) (stepBody B C ψ) =
          SetTheory.app (D.Φ ψ ρp (unpackJoint Is G) c) t₀ ∧
        interp V (cons (inj c t₀) (cons G ρp)) (stepBody B C ψ) ∈ˢ (univ (D.w ψ) : V) ∧
        WellDenotedV V (cons (inj c t₀) (cons G ρp)) (stepBody B C ψ) := by
    intro G hG c hc t₀ ht₀
    have hsh : shiftE 1 0 (cons (inj c t₀) (cons G ρp)) = cons G ρp := by
      rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
    have hsh2 : shiftE 1 0 (cons G ρp) = ρp := by
      rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
    have hInjMem : inj c t₀ ∈ˢ sigmaSet (uJoint spec ψ) omega (natFibre (truncIdx D.k Is)) :=
      inj_mem_jointIdxSet hCI.1 hc ht₀
    have hBndF : ∀ k, k ∈ˢ (omega : V) → natFibre (truncIdx D.k Is) k ∈ˢ (univ (uJoint spec ψ) : V) := by
      intro k hk
      obtain ⟨i, rfl⟩ := mem_omega_iff.mp hk
      rw [natFibre_vnat]; unfold truncIdx
      by_cases hi : i < D.k
      · simp only [hi, ↓reduceIte]
        exact univ_mono (hCI.2 i (by omega)).1 _ (idxTyAV_facts (hCI.2 i (by omega)).2.1).2.1
      · simp only [hi, ↓reduceIte]; exact empty_mem_univ _
    have hFstOk : WellDenotedV V (cons (inj c t₀) (cons G ρp)) (.fst (.bvar 0)) := by
      refine ⟨?_, by rw [AnnotValid_fst]; trivial⟩
      rw [WellDenoted_fst]
      exact ⟨trivial, uJoint spec ψ, uJoint spec ψ, omega, natFibre (truncIdx D.k Is),
        by rw [interp_bvar, show (uJoint spec ψ).max (uJoint spec ψ) = uJoint spec ψ from Nat.max_eq_left (Nat.le_refl _)]; exact hInjMem,
        omega_mem_univ_pos hCI.1, hBndF⟩
    have hSndOk : WellDenotedV V (cons (inj c t₀) (cons G ρp)) (.snd (.bvar 0)) := by
      refine ⟨?_, by rw [AnnotValid_snd]; trivial⟩
      rw [WellDenoted_snd]
      exact ⟨trivial, uJoint spec ψ, uJoint spec ψ, omega, natFibre (truncIdx D.k Is),
        by rw [interp_bvar, show (uJoint spec ψ).max (uJoint spec ψ) = uJoint spec ψ from Nat.max_eq_left (Nat.le_refl _)]; exact hInjMem,
        omega_mem_univ_pos hCI.1, hBndF⟩
    have hFstV : interp V (cons (inj c t₀) (cons G ρp)) (.fst (.bvar 0)) = vnat c := by
      rw [interp_fst, interp_bvar]; exact sfst_inj _ _
    have hSndV : interp V (cons (inj c t₀) (cons G ρp)) (.snd (.bvar 0)) = t₀ := by
      rw [interp_snd, interp_bvar]; exact ssnd_inj _ _
    have hDep := depCaseAV_facts (uI := uJoint spec ψ) (w := B.wSort ψ)
      (Ts := (compIdxTysAV (usOf spec ψ) (IdssMem B ψ)).map (·.liftN 1 0))
      (fs := (List.range spec.members.length).map (compStepAV B C ψ))
      (d := 1) (k := .fst (.bvar 0)) (σ := cons (inj c t₀) (cons G ρp))
      (by simp [compIdxTysAV, hIdssLen])
      (fun T hT => by rw [hsh]; exact hTys G T hT)
      (fun i T f hiT hif => by
        rw [hsh]
        simp only [List.getElem?_map] at hiT hif
        have hiLt : i < spec.members.length := by
          cases hg : (List.range spec.members.length)[i]? with
          | none => rw [hg] at hif; exact nomatch hif
          | some _ => exact (List.getElem?_eq_some_iff.mp hg).1 |> (by simpa using ·)
        have hTEq : T = (idxTyAV ((usOf spec ψ).getD i 0) ((IdssMem B ψ).getD i [])).liftN 1 0 := by
          simp only [compIdxTysAV, List.getElem?_map, List.getElem?_range (by omega : i < (IdssMem B ψ).length)] at hiT
          exact (Option.some.inj hiT).symm
        have hFEq : f = compStepAV B C ψ i := by
          simp only [List.getElem?_range hiLt] at hif
          exact (Option.some.inj hif).symm
        rw [hTEq, hFEq, interp_liftN, hsh2, (idxTyAV_facts (hCI.2 i (by omega)).2.1).1]
        exact ⟨(hCompStep G hG i hiLt).2.1, (hCompStep G hG i hiLt).2.2⟩)
      hFstOk (by rw [hFstV]; exact vnat_mem_omega c)
    have hDepV : interp V (cons (inj c t₀) (cons G ρp))
        (depCaseAV (uJoint spec ψ) (B.wSort ψ)
          ((compIdxTysAV (usOf spec ψ) (IdssMem B ψ)).map (·.liftN 1 0))
          ((List.range spec.members.length).map (compStepAV B C ψ)) 1 (.fst (.bvar 0))) =
        D.Φ ψ ρp (unpackJoint Is G) c := by
      rw [hDep.2.1 c hFstV (by simp; exact hc), hsh, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range (by omega : c < spec.members.length)]
      exact (hCompStep G hG c hc).1
    have hAppEq : interp V (cons (inj c t₀) (cons G ρp)) (stepBody B C ψ) =
        SetTheory.app (D.Φ ψ ρp (unpackJoint Is G) c) t₀ := by
      unfold stepBody; rw [interp_app, hDepV, hSndV]
    refine ⟨hAppEq, ?_, ?_, ?_⟩
    · rw [hAppEq]
      exact famSpace_app ((blockLfpDatum_maps u h B u₁ hac₁ C ψ ρp hρp) _ (unpackJoint_mem hCI.1 hG) c hc) ht₀
    · unfold stepBody; rw [WellDenoted_app]
      refine ⟨hDep.2.2.1, hSndOk.1, D.w ψ + 1, Is c, fun _ => univ (D.w ψ),
        by rw [hDepV]; exact (blockLfpDatum_maps u h B u₁ hac₁ C ψ ρp hρp) _ (unpackJoint_mem hCI.1 hG) c hc,
        by rw [hSndV]; exact ht₀, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
    · unfold stepBody; rw [AnnotValid_app]; exact ⟨hDep.2.2.2, hSndOk.2⟩
  refine ⟨?_, ?_⟩
  · intro G hG t ht
    have hG' : G ∈ˢ famSpace (D.w ψ) (jointIdxSet (uJoint spec ψ) D.k Is) := by
      rw [lfpFamSpace_eq, hIdssLen] at hG; exact hG
    have ht' : t ∈ˢ jointIdxSet (uJoint spec ψ) D.k Is := by rw [hIdssLen] at ht; exact ht
    obtain ⟨c, t₀, hc, ht₀, rfl⟩ := jointIdxSet_elim hCI.1 ht'
    exact ⟨(hDepAt G hG' c hc t₀ ht₀).2.1, (hDepAt G hG' c hc t₀ ht₀).2.2⟩
  · intro G hG c hc t₀ ht₀
    have hG' : G ∈ˢ famSpace (D.w ψ) (jointIdxSet (uJoint spec ψ) D.k Is) := by
      rw [hIdssLen] at hG; exact hG
    exact (hDepAt G hG' c (by omega) t₀ ht₀).1

private theorem blockLfpDatum_hΦext {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (ψ : LevelParam → Nat) (ρp : Nat → V) :
    let D := blockLfpDatum B C
    let Is := fun c => D.idx ψ ρp c
    ∀ X Y, InTupleSpace (D.w ψ) (IdssMem B ψ).length Is X →
      InTupleSpace (D.w ψ) (IdssMem B ψ).length Is Y →
      (∀ c, c < (IdssMem B ψ).length → X c = Y c) →
      ∀ c, c < (IdssMem B ψ).length → D.Φ ψ ρp X c = D.Φ ψ ρp Y c := by
  intro D Is X Y _ _ hag c _
  have hIdssLen : (IdssMem B ψ).length = spec.members.length := by simp [IdssMem]
  dsimp only [D, blockLfpDatum]
  refine lamR_congr fun t₀ _ => ?_
  have hmapEq : ((List.range spec.members.length).map fun m =>
      holeFam ρp ((IdssMem B ψ).getD m []) fun vs =>
        SetTheory.app (X m) (tupW ((usOf spec ψ).getD m 0) vs)) =
      ((List.range spec.members.length).map fun m =>
        holeFam ρp ((IdssMem B ψ).getD m []) fun vs =>
          SetTheory.app (Y m) (tupW ((usOf spec ψ).getD m 0) vs)) := by
    apply List.map_congr_left
    intro m hm
    have hmLt : m < (IdssMem B ψ).length := by rw [hIdssLen]; exact List.mem_range.mp hm
    rw [hag m hmLt]
  rw [hmapEq]

private theorem bvarsBelow_stepBody {env env₂ : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (C : CtorBundle B u₁) (ψ : LevelParam → Nat) :
    Term.bvarsBelow (spec.nP + 2) (stepBody B C ψ).erase := by
  have hIdssLen : (IdssMem B ψ).length = spec.members.length := by simp [IdssMem]
  have hIdsBel : ∀ c, c < (IdssMem B ψ).length → FieldsBelow spec.nP ((IdssMem B ψ).getD c []) := by
    intro c hc
    have hcSpec : c < spec.members.length := by omega
    rw [IdssMem_getD B hcSpec ψ]
    obtain ⟨mem, _, _, _, _, hlenM, _, _, hdomsM, _, _⟩ := B.mem_reads c hcSpec ψ
    have hsplit : B.abMem c ψ = (B.abMem c ψ).take spec.nP ++ (B.abMem c ψ).drop spec.nP :=
      (List.take_append_drop _ _).symm
    have htakeLen : ((B.abMem c ψ).take spec.nP).length = spec.nP := by simp [hlenM]
    have hdropDoms : DomsBelow spec.nP ((B.abMem c ψ).drop spec.nP) := by
      have aux : ∀ {xs ys : List (Nat × Nat × AnnotTerm)} {k : Nat},
          DomsBelow k (xs ++ ys) → DomsBelow (k + xs.length) ys := by
        intro xs
        induction xs with
        | nil => intro _ _ hd; simpa using hd
        | cons _ xs ih =>
          intro ys k hd
          simpa [show k + (xs.length + 1) = k + 1 + xs.length by omega] using ih hd.2
      have h1 := aux (hsplit ▸ hdomsM)
      simpa [htakeLen] using h1
    have toFB : ∀ {ds : List (Nat × Nat × AnnotTerm)} {k : Nat},
        DomsBelow k ds → FieldsBelow k (ds.map (·.2.2)) := by
      intro ds
      induction ds with
      | nil => intro _ _; trivial
      | cons _ ds ih => intro k hd; exact ⟨hd.1, ih hd.2⟩
    exact toFB hdropDoms
  have hhi : spec.posCtx.hi = spec.nP + spec.members.length := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
      UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs]
  have hτBel : ∀ i, i < spec.posCtx.hi →
      Term.bvarsBelow (spec.nP + 2)
        (stepSubst (uJoint spec ψ) spec.members.length (usOf spec ψ) (IdssMem B ψ) i).erase := by
    intro i hi
    unfold stepSubst
    by_cases hik : i < spec.members.length
    · simp only [hik, ↓reduceIte, AnnotTerm.erase_liftN]
      have h1 := bvarsBelow_holeAV (uI := uJoint spec ψ) (K := spec.nP)
        (mm := spec.members.length - 1 - i) (us := usOf spec ψ) hIdsBel (by omega)
      have h2 := VExprAux.bvarsBelow_liftN 1 _ (spec.nP + 1) 0 h1
      rwa [show spec.nP + 1 + 1 = spec.nP + 2 by omega] at h2
    · simp only [hik, ↓reduceIte]
      show i - spec.members.length + 2 < spec.nP + 2
      omega
  have hTsBel : ∀ T ∈ (compIdxTysAV (usOf spec ψ) (IdssMem B ψ)).map (·.liftN 1 0),
      Term.bvarsBelow (spec.nP + 1) T.erase := by
    intro T hT
    obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hT
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hT₀
    rw [AnnotTerm.erase_liftN]
    exact VExprAux.bvarsBelow_liftN 1 _ spec.nP 0 (towerBodyAV_below (hIdsBel c (List.mem_range.mp hc)))
  have hFsBel : ∀ f ∈ (List.range spec.members.length).map (compStepAV B C ψ),
      Term.bvarsBelow (spec.nP + 1) f.erase := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have hcSpec : c < spec.members.length := List.mem_range.mp hc
    refine ⟨?_, ?_⟩
    · rw [AnnotTerm.erase_liftN]
      exact VExprAux.bvarsBelow_liftN 1 _ spec.nP 0 (towerBodyAV_below (hIdsBel c (by omega)))
    · refine sumBodyAV_below fun ch hch => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hch
      have hjLt : j < (spec.members.getD c default).ctors.length := List.mem_range.mp hj
      have hmemGet : spec.members[c]? = some (spec.members[c]) := List.getElem?_eq_getElem hcSpec
      have hgetMem : spec.members.getD c default = spec.members[c] := by
        rw [List.getD_eq_getElem?_getD, hmemGet]; rfl
      have hjMem : j < (spec.members[c]).ctors.length := by rwa [← hgetMem]
      have hctorGet : (spec.members[c]).ctors[j]? = some ((spec.members[c]).ctors[j]) :=
        List.getElem?_eq_getElem hjMem
      obtain ⟨_, hnfLen, hresLen, _, _, _, _, _, hnfBel, hresBel, _, _, _, _, _, _, _⟩ :=
        C.ctor_data c hcSpec _ hmemGet j hjMem _ hctorGet ψ
      have hIdsLenC : ((IdssMem B ψ).getD c []).length = (spec.members[c]).nIdx := by
        rw [IdssMem_getD B hcSpec ψ]
        obtain ⟨mem', hmem', _, _, _, hlenM, _⟩ := B.mem_reads c hcSpec ψ
        obtain rfl := Option.some.inj (hmemGet.symm.trans hmem')
        simp [IdsMem, hlenM]
      have hSFBel : FieldsBelow (spec.nP + 2)
          (stepFields (stepSubst (uJoint spec ψ) spec.members.length (usOf spec ψ) (IdssMem B ψ)) 0
            (C.fields c j ψ)) := by
        have h1 := stepFields_fieldsBelow hτBel 0 (C.fields c j ψ) (by simpa using hnfBel)
        simpa using h1
      refine FieldsBelow_append_idxEq hSFBel fun eq heq => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp heq
      have hlLt : l < (C.resIdx c j ψ).length := by have := List.mem_range.mp hl; omega
      have hResMem : (C.resIdx c j ψ).getD l default ∈ C.resIdx c j ψ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlLt]; exact List.getElem_mem hlLt
      have hLenSF : (stepFields (stepSubst (uJoint spec ψ) spec.members.length (usOf spec ψ) (IdssMem B ψ)) 0
          (C.fields c j ψ)).length = (C.fields c j ψ).length := stepFields_length _ 0 _
      rw [hLenSF]
      refine ⟨?_, ?_⟩
      · have hrb := hresBel _ hResMem
        rw [← hnfLen, show spec.posCtx.hi + (C.fields c j ψ).length =
          (C.fields c j ψ).length + spec.posCtx.hi by omega] at hrb
        have h1 := bvarsBelow_substAV_of_below hτBel ((C.resIdx c j ψ).getD l default)
          (C.fields c j ψ).length hrb
        rwa [show (C.fields c j ψ).length + (spec.nP + 2) = spec.nP + 2 + (C.fields c j ψ).length by omega] at h1
      · exact projAV_below (show (C.fields c j ψ).length < spec.nP + 2 + (C.fields c j ψ).length by omega)
  have _ := h.k_pos
  unfold stepBody
  refine ⟨?_, show 0 < spec.nP + 2 by omega⟩
  have hd := depCaseAV_below (uI := uJoint spec ψ) (w := B.wSort ψ) (K := spec.nP + 1) (d := 1)
    (k := .fst (.bvar 0)) hTsBel hFsBel (show 0 < spec.nP + 1 + 1 by omega)
  rwa [show spec.nP + 1 + 1 = spec.nP + 2 by omega] at hd

private theorem blockLfpDatum_mkZero {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁) :
    let D := blockLfpDatum B C
    ∀ ψ : LevelParam → Nat, D.w ψ = 0 → ∀ c j fs, D.inj ψ c j fs = pt := fun ψ hw _ _ _ => by
  dsimp only [blockLfpDatum] at hw ⊢; rw [hw, injW_zero]

private theorem blockLfpDatum_mkInj {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁) :
    let D := blockLfpDatum B C
    ∀ ψ : LevelParam → Nat, D.w ψ ≠ 0 → ∀ c, c < D.N → ∀ j fs j' fs',
      j < D.nctors c → j' < D.nctors c →
      fs.length = (D.fields ψ c j).length → fs'.length = (D.fields ψ c j').length →
      D.inj ψ c j fs = D.inj ψ c j' fs' → j = j' ∧ fs = fs' := by
  intro D ψ hw c _ j fs j' fs' _ _ hlen1 hlen2 heq
  dsimp only [D, blockLfpDatum] at hw heq
  rw [injW_pos hw, injW_pos hw] at heq
  simp only [hw, ↓reduceIte] at heq
  obtain ⟨rfl, hmt⟩ := inj_inj heq
  have hlenEq : (fs ++ [pt]).length = (fs' ++ [pt]).length := by
    simp [hlen1, hlen2]
  have hcat := mkTower_inj hlenEq hmt
  exact ⟨rfl, List.append_inj_left hcat (by omega)⟩

private theorem blockLfpDatum_injNePt {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁) :
    let D := blockLfpDatum B C
    ∀ ψ : LevelParam → Nat, D.w ψ ≠ 0 → (D.params ψ).length ≠ 0 →
      ∀ c j fs, D.inj ψ c j fs ≠ pt := fun ψ hw _ _ j fs => by
  dsimp only [blockLfpDatum] at hw ⊢
  rw [injW_pos hw]
  unfold inj spair
  exact (pt_ne_kpair (vnat j) _).symm

private theorem blockLfpDatum_resIdxFit {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁) :
    LfpResIdxFit (blockLfpDatum B C) := by
  intro ψ ρp hρp c hc j hj fs hspF
  let D := blockLfpDatum B C
  have hcSpec : c < spec.members.length := hc
  obtain ⟨_, hIdEq⟩ := extractCompIdxsOk u h B u₁ hac₁ ψ ρp hρp
  have hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) (D.carrier ψ ρp) := lfpTuple_mem _ _ _ _
  have hFrameEq : D.frame ψ ρp (D.carrier ψ ρp) =
      consList ((List.range spec.members.length).map fun m =>
        holeFam ρp (IdsMem B m ψ) fun vs =>
          SetTheory.app (D.carrier ψ ρp m) (tupW (uComp spec m ψ) vs)) ρp := by
    unfold LfpDatum.frame LfpDatum.holeVal
    dsimp only [D, blockLfpDatum]
    congr 1; apply List.map_congr_left
    intro m hm; have hmLt := List.mem_range.mp hm
    rw [IdssMem_getD B hmLt ψ, usOf_getD spec hmLt ψ]
  have hSatX : Sat V (Δh B ψ) (D.frame ψ ρp (D.carrier ψ ρp)) := by
    rw [hFrameEq]
    refine sat_Δh_of_inTupleSpace h B hρp (fun m hm => ?_) hIdEq
    have := hX m hm
    simpa only [LfpDatum.idx, D, blockLfpDatum, usOf_getD spec hm ψ, IdssMem_getD B hm ψ] using this
  have hmemGet : spec.members[c]? = some (spec.members[c]) := List.getElem?_eq_getElem hcSpec
  have hgetMem : spec.members.getD c default = spec.members[c] := by
    rw [List.getD_eq_getElem?_getD, hmemGet]; rfl
  have hjMem : j < (spec.members[c]).ctors.length := by simpa only [D, blockLfpDatum, hgetMem] using hj
  have hctorGet : (spec.members[c]).ctors[j]? = some ((spec.members[c]).ctors[j]) :=
    List.getElem?_eq_getElem hjMem
  obtain ⟨_, hnfLen, _, _, _, _, _, _, _, _, hResFit, _, _, _, _, _, _⟩ :=
    C.ctor_data c hcSpec _ hmemGet j hjMem _ hctorGet ψ
  have hSatFs : Sat V ((C.fields c j ψ).reverse ++ Δh B ψ) (consList fs (D.frame ψ ρp (D.carrier ψ ρp))) :=
    sat_consList_of_spineFit hSatX hspF
  have hSpSyn := (hResFit _ hSatFs).2
  have hsh : shiftE ((spec.members[c]).ctors[j].nF + spec.members.length) 0
      (consList fs (D.frame ψ ρp (D.carrier ψ ρp))) = ρp := by
    have hfsLen : fs.length = (spec.members[c]).ctors[j].nF := hspF.length_eq.trans hnfLen
    unfold LfpDatum.frame
    rw [← consList_append]
    have hlenAll : ((List.range D.k).map (D.holeVal ψ ρp (D.carrier ψ ρp)) ++ fs).length =
        (spec.members[c]).ctors[j].nF + spec.members.length := by
      simp [D, blockLfpDatum, hfsLen]; omega
    rw [← hlenAll]
    exact shiftE_consList _ ρp
  rw [hsh] at hSpSyn
  dsimp only [blockLfpDatum]
  rw [IdssMem_getD B hcSpec ψ]
  exact (hIdEq c hcSpec).1 _ |>.mpr hSpSyn

private theorem blockLfpDatum_pars {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (_u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle _u spec w)
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (C : CtorBundle B u₁) :
    let D := blockLfpDatum B C
    (∀ mm, mm < D.k → ∀ ψ, (D.pars mm ψ).length = (D.params ψ).length) ∧
    (∀ mm, mm < D.k → ∀ ψ ρ, Sat V (D.params ψ).reverse ρ → Sat V (D.pars mm ψ).reverse ρ) ∧
    (∀ mm, mm < D.k → ∀ ψ ρ, Sat V (D.pars mm ψ).reverse ρ → Sat V (D.params ψ).reverse ρ) := by
  intro D
  refine ⟨fun mm hmm ψ => ?_, fun mm hmm ψ ρ hsat => ?_, fun mm hmm ψ ρ hsat => ?_⟩
  · obtain ⟨_, _, _, _, _, hlen0, _⟩ := B.syn_reads 0 h.k_pos ψ
    obtain ⟨_, _, _, _, _, hlenM, _⟩ := B.mem_reads mm hmm ψ
    simp [D, blockLfpDatum, ParsMem, Params, hlen0, hlenM]
  · exact (B.mem_params_agree mm hmm ψ ρ).mpr ((B.params_agree mm hmm ψ ρ).mp hsat)
  · exact (B.params_agree mm hmm ψ ρ).mpr ((B.mem_params_agree mm hmm ψ ρ).mp hsat)

end JointOperatorAndLfpDatum

/-! ## Section 5: Real Stage 1 (`u₁Real`) and constructor reading bridge -/

section RealStage1AndCtorBridge

variable {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}

omit [SetTheory V] in
private theorem frameIdx_consList_eq :
    ∀ {n : Nat} {as : List V} (ρ : Nat → V), as.length = n →
      Semantics.frameIdx n (consList as ρ) = as := by
  intro n as ρ hlen
  apply List.ext_getElem
  · simp [Semantics.frameIdx, hlen]
  · intro l h1 h2
    have hl : l < n := by simpa [Semantics.frameIdx] using h1
    simp only [Semantics.frameIdx, List.getElem_map, List.getElem_range]
    rw [consList_apply_lt as ρ (n - 1 - l) (by omega), hlen,
      show n - 1 - (n - 1 - l) = l by omega, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem spineFit_of_sat_imp {P₁ P₂ : List AnnotTerm} {ρ : Nat → V} {as : List V}
    (hlen : P₁.length = P₂.length)
    (himp : ∀ σ : Nat → V, Sat V P₁.reverse σ → Sat V P₂.reverse σ)
    (hsp : SpineFit ρ P₁ as) : SpineFit ρ P₂ as := by
  have hsat1 : Sat V P₁.reverse (consList as ρ) := by
    simpa using sat_consList_of_spineFit (Sat_nil V ρ) hsp
  have hsat2 : Sat V P₂.reverse (consList as ρ) := himp _ hsat1
  have hfit := spineFit_frameIdx_of_sat hsat2
  have hasLen : as.length = P₂.length := hsp.length_eq.trans hlen
  rw [← hasLen, shiftE_consList, frameIdx_consList_eq ρ rfl] at hfit
  exact hfit

private theorem uniformFormerBodyAV_below {uI w m K : Nat} {us : List Nat}
    {Idss : List (List AnnotTerm)} {stepBody : AnnotTerm}
    (hIds : ∀ c, c < Idss.length → FieldsBelow K (Idss.getD c []))
    (hm : m < Idss.length)
    (hstep : Term.bvarsBelow (K + 2) stepBody.erase) :
    Term.bvarsBelow (K + (Idss.getD m []).length)
      (uniformFormerBodyAV uI w us Idss stepBody m).erase := by
  let Ids := Idss.getD m []
  have hJIdx : Term.bvarsBelow K (jointIdxAV uI us Idss).erase := jointIdxAV_below hIds
  have hLfp : Term.bvarsBelow K (uniformJointLfpAV uI w us Idss stepBody).erase := by
    unfold uniformJointLfpAV AnnotTerm.mkAppN uniformJointFunAV uniformJointFamTyAV
    refine ⟨⟨trivial, hJIdx⟩, ⟨hJIdx, trivial⟩, ?_, hstep⟩
    rw [AnnotTerm.erase_liftN]
    exact VExprAux.bvarsBelow_liftN 1 _ K 0 hJIdx
  unfold uniformFormerBodyAV
  refine ⟨?_, ?_⟩
  · rw [AnnotTerm.erase_liftN]
    exact VExprAux.bvarsBelow_liftN Ids.length _ K 0 hLfp
  · exact jointInjAV_below hIds (numeralAV_below m (K + Ids.length))
      (mkTowerGo_below (w := us.getD m 0) (hIds m hm))

/-- Member `m`'s real Stage-1 former leaf: constant-bit λ-tower over `B.abMem m ψ'`
with `uniformFormerBodyAV` evaluating to the joint least pre-fixed tuple `D.carrier`. -/
private noncomputable def realFormerLeaf {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (m : Nat) (ψ : LevelParam → Nat) : AnnotTerm :=
  let ψ' := restrictLP spec.lps ψ
  mkLamsC (B.wSort ψ' + 1) (B.abMem m ψ')
    (uniformFormerBodyAV (uJoint spec ψ') (B.wSort ψ') (usOf spec ψ') (IdssMem B ψ')
      (stepBody B C ψ') m)

private theorem realFormerLeaf_params {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (B : FormerBundle u spec w) (C : CtorBundle B u₁)
    (m : Nat) {ψ₁ ψ₂ : LevelParam → Nat} (hψ : ∀ p ∈ spec.lps, ψ₁ p = ψ₂ p) :
    realFormerLeaf B C m ψ₁ = realFormerLeaf B C m ψ₂ := by
  unfold realFormerLeaf
  rw [restrictLP_eq hψ]

private theorem bvarsBelow_realFormerLeaf {env env₂ : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (C : CtorBundle B u₁) {m : Nat} (hm : m < spec.members.length)
    (ψ : LevelParam → Nat) :
    Term.bvarsBelow 0 (realFormerLeaf B C m ψ).erase := by
  let ψ' := restrictLP spec.lps ψ
  have hIdssLen : (IdssMem B ψ').length = spec.members.length := IdssMem_length B ψ'
  have hIdsBel : ∀ c, c < (IdssMem B ψ').length → FieldsBelow spec.nP ((IdssMem B ψ').getD c []) := by
    intro c hc
    have hcSpec : c < spec.members.length := by omega
    rw [IdssMem_getD B hcSpec ψ']
    obtain ⟨_, _, _, _, _, hlenM, _, _, hdomsM, _, _⟩ := B.mem_reads c hcSpec ψ'
    have hsplit : B.abMem c ψ' = (B.abMem c ψ').take spec.nP ++ (B.abMem c ψ').drop spec.nP :=
      (List.take_append_drop _ _).symm
    have htakeLen : ((B.abMem c ψ').take spec.nP).length = spec.nP := by simp [hlenM]
    have hdropDoms : DomsBelow spec.nP ((B.abMem c ψ').drop spec.nP) := by
      have aux : ∀ {xs ys : List (Nat × Nat × AnnotTerm)} {k : Nat},
          DomsBelow k (xs ++ ys) → DomsBelow (k + xs.length) ys := by
        intro xs
        induction xs with
        | nil => intro _ _ hd; simpa using hd
        | cons _ xs ih =>
          intro ys k hd
          simpa [show k + (xs.length + 1) = k + 1 + xs.length by omega] using ih hd.2
      have h1 := aux (hsplit ▸ hdomsM)
      simpa [htakeLen] using h1
    have toFB : ∀ {ds : List (Nat × Nat × AnnotTerm)} {k : Nat},
        DomsBelow k ds → FieldsBelow k (ds.map (·.2.2)) := by
      intro ds
      induction ds with
      | nil => intro _ _; trivial
      | cons _ ds ih => intro k hd; exact ⟨hd.1, ih hd.2⟩
    exact toFB hdropDoms
  obtain ⟨mem, _, _, _, _, hlenM, _, _, hdomsM, _, _⟩ := B.mem_reads m hm ψ'
  have hIdsLenM : ((IdssMem B ψ').getD m []).length = mem.nIdx := by
    rw [IdssMem_getD B hm ψ']
    simp [IdsMem, hlenM]
  unfold realFormerLeaf
  refine mkLamsC_below hdomsM ?_
  rw [Nat.zero_add, hlenM, ← hIdsLenM]
  exact uniformFormerBodyAV_below hIdsBel (by omega) (bvarsBelow_stepBody h B C ψ')

private theorem blockLfpDatum_carrier_eq {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁)
    {ψ : LevelParam → Nat} {ρp : Nat → V} (hρp : Sat V (Params B ψ).reverse ρp)
    {c : Nat} (hc : c < spec.members.length) :
    let D := blockLfpDatum B C
    D.Φ ψ ρp (D.carrier ψ ρp) c = D.carrier ψ ρp c := by
  intro D
  have hmaps := blockLfpDatum_maps u h B u₁ hac₁ C ψ ρp hρp
  obtain ⟨A, hAsmall, hFit⟩ := blockLfpDatum_fitAcc u h B u₁ hac₁ C ψ ρp hρp
  have hAcc : AccW (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp) :=
    ⟨A, hAsmall, hFit.accTuple (blockLfpDatum_fibre u h B u₁ hac₁ C ψ ρp hρp)⟩
  exact lfpTuple_eq (hAcc.closed hmaps) hAcc.mono hmaps hc

private theorem blockLfpDatum_carrier_case {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁)
    {ψ : LevelParam → Nat} {ρp : Nat → V} (hρp : Sat V (Params B ψ).reverse ρp)
    {c : Nat} (hc : c < spec.members.length) {t x : V}
    (ht : t ∈ˢ (blockLfpDatum B C).idx ψ ρp c)
    (hx : x ∈ˢ SetTheory.app ((blockLfpDatum B C).carrier ψ ρp c) t) :
    ∃ j fs, (blockLfpDatum B C).HFits ψ ρp ((blockLfpDatum B C).carrier ψ ρp) t c j fs ∧
      x = (blockLfpDatum B C).inj ψ c j fs := by
  rw [← blockLfpDatum_carrier_eq u h B u₁ hac₁ C hρp hc] at hx
  exact (blockLfpDatum_fibre u h B u₁ hac₁ C ψ ρp hρp _ (lfpTuple_mem _ _ _ _) c hc t ht x).mp hx

private theorem spineFit_split {ρ : Nat → V} :
    ∀ {Fs₁ Fs₂ : List AnnotTerm} {as bs : List V},
      as.length = Fs₁.length → SpineFit ρ (Fs₁ ++ Fs₂) (as ++ bs) →
      SpineFit ρ Fs₁ as ∧ SpineFit (consList as ρ) Fs₂ bs
  | [], _, [], _, _, h => ⟨trivial, h⟩
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | _ :: Fs₁, Fs₂, a :: as, bs, hlen, ⟨ha, hsp⟩ => by
    have ⟨h1, h2⟩ := spineFit_split (Fs₁ := Fs₁) (Fs₂ := Fs₂) (as := as) (bs := bs) (by simpa using hlen) hsp
    exact ⟨⟨ha, h1⟩, by simpa [consList] using h2⟩

private theorem realFormerLeaf_facts {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁) {m : Nat} (hm : m < spec.members.length)
    (ψ : LevelParam → Nat) :
    let D := blockLfpDatum B C
    (∀ ρ : Nat → V, WellDenotedV V ρ (realFormerLeaf B C m ψ)) ∧
    (∀ ρ : Nat → V, interp V ρ (realFormerLeaf B C m ψ) ∈ˢ interp V ρ (B.taMem m ψ)) ∧
    (∀ (ρ : Nat → V) (as is : List V),
      SpineFit ρ (D.params ψ) as → SpineFit (consList as ρ) (D.ids m ψ) is →
      (as ++ is).foldl SetTheory.app (interp V ρ (realFormerLeaf B C m ψ)) =
        SetTheory.app (D.carrier ψ (consList as ρ) m) (tupW (D.u m ψ) is)) := by
  intro D
  obtain ⟨hwEq, hpEq, hparsEq, hidsEq, huEq, husEq, huJEq, hIdssEq, _, _, hstepEq⟩ :=
    blockLfpDatum_restrict B C ψ
  have hleafEq : realFormerLeaf B C m ψ =
      mkLamsC (B.wSort ψ + 1) (B.abMem m ψ)
        (uniformFormerBodyAV (uJoint spec ψ) (B.wSort ψ) (usOf spec ψ) (IdssMem B ψ)
          (stepBody B C ψ) m) := by
    dsimp only [realFormerLeaf]
    have hwS : B.wSort (restrictLP spec.lps ψ) = B.wSort ψ := hwEq
    rw [hwS, B.abMem_restrict, husEq, huJEq, hIdssEq, hstepEq]
  obtain ⟨mem, _, _, hwdM, hEqM, hlenM, hbitsM, hwdPiM, _, _, _⟩ := B.mem_reads m hm ψ
  have hPars := blockLfpDatum_pars u h B C
  have hIdssLen : (IdssMem B ψ).length = spec.members.length := IdssMem_length B ψ
  have hbodyAt : ∀ (ρ : Nat → V) (vs : List V), SpineFit ρ ((B.abMem m ψ).map (·.2.2)) vs →
      let as := vs.take spec.nP
      let is := vs.drop spec.nP
      let ρp := consList as ρ
      interp V (consList vs ρ)
          (uniformFormerBodyAV (uJoint spec ψ) (B.wSort ψ) (usOf spec ψ) (IdssMem B ψ)
            (stepBody B C ψ) m) =
        SetTheory.app (D.carrier ψ ρp m) (tupW (D.u m ψ) is) ∧
      interp V (consList vs ρ)
          (uniformFormerBodyAV (uJoint spec ψ) (B.wSort ψ) (usOf spec ψ) (IdssMem B ψ)
            (stepBody B C ψ) m) ∈ˢ (univ (B.wSort ψ) : V) ∧
      WellDenotedV V (consList vs ρ)
          (uniformFormerBodyAV (uJoint spec ψ) (B.wSort ψ) (usOf spec ψ) (IdssMem B ψ)
            (stepBody B C ψ) m) := by
    intro ρ vs hsp
    have hsplitDs : (B.abMem m ψ).map (·.2.2) = D.pars m ψ ++ D.ids m ψ := by
      dsimp only [D, blockLfpDatum]
      rw [IdssMem_getD B hm ψ]
      unfold ParsMem IdsMem
      rw [← List.map_append, List.take_append_drop]
    have hlenVs : vs.length = spec.nP + mem.nIdx := by
      simpa [hlenM] using hsp.length_eq
    have hlenPars : (D.pars m ψ).length = spec.nP := by
      dsimp only [D, blockLfpDatum]; unfold ParsMem; simp [hlenM]
    have htakeLen : (vs.take spec.nP).length = (D.pars m ψ).length := by simp [hlenVs, hlenPars]
    have hspSplit : SpineFit ρ (D.pars m ψ ++ D.ids m ψ) (vs.take spec.nP ++ vs.drop spec.nP) := by
      rw [← hsplitDs, List.take_append_drop]; exact hsp
    have hspA : SpineFit ρ (D.pars m ψ) (vs.take spec.nP) :=
      (spineFit_split htakeLen hspSplit).1
    have hspI : SpineFit (consList (vs.take spec.nP) ρ) (D.ids m ψ) (vs.drop spec.nP) :=
      (spineFit_split htakeLen hspSplit).2
    have hsatPars : Sat V (D.pars m ψ).reverse (consList (vs.take spec.nP) ρ) := by
      simpa using sat_consList_of_spineFit (Sat_nil V ρ) hspA
    have hρp : Sat V (Params B ψ).reverse (consList (vs.take spec.nP) ρ) :=
      hPars.2.2 m hm ψ _ hsatPars
    obtain ⟨hCI, _⟩ := extractCompIdxsOk u h B u₁ hac₁ ψ _ hρp
    obtain ⟨hJStep, hmatch⟩ := blockLfpDatum_jointStepOk_and_hmatch u h B u₁ hac₁ C ψ _ hρp
    have hΦext := blockLfpDatum_hΦext B C ψ (consList (vs.take spec.nP) ρ)
    have hres := uniformFormerBodyAV_eq_lfpTuple (V := V) (m := m) (Φ := D.Φ ψ (consList (vs.take spec.nP) ρ))
      hCI hJStep (by omega) hspI hmatch hΦext
    have hconsVs : consList vs ρ = consList (vs.drop spec.nP) (consList (vs.take spec.nP) ρ) := by
      rw [← consList_append, List.take_append_drop]
    rw [hconsVs]
    rw [hIdssLen] at hres
    exact hres
  have hwdMem : ∀ ρ : Nat → V, WellDenotedV V ρ (realFormerLeaf B C m ψ) ∧
      interp V ρ (realFormerLeaf B C m ψ) ∈ˢ interp V ρ (B.taMem m ψ) := by
    intro ρ
    rw [hleafEq]
    have hok := underTowerOk_of_mkPisAV_wd (V := V) (m := B.wSort ψ + 1)
      (hwdPiM ρ).1 (fun vs hsp => ⟨(hbodyAt ρ vs hsp).2.2.1, (hbodyAt ρ vs hsp).2.1,
        fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩)
    have hval := underTowerValid_of_mkPisAV_wd (V := V)
      (hwdPiM ρ).2 (fun vs hsp => (hbodyAt ρ vs hsp).2.2.2)
    have hz : ∀ d ∈ B.abMem m ψ, (B.wSort ψ + 1 = 0 ↔ d.2.1 = 0) := fun d hd =>
      ⟨fun h0 => absurd h0 (Nat.succ_ne_zero _), fun h0 => absurd h0 (hbitsM d hd)⟩
    refine ⟨⟨mkLamsC_wellDenoted hz hok, mkLamsC_validV hval⟩, ?_⟩
    rw [hEqM ρ]
    exact mkLamsC_mem hz hok
  refine ⟨fun ρ => (hwdMem ρ).1, fun ρ => (hwdMem ρ).2, fun ρ as is hspP hspI => ?_⟩
  have hspPars : SpineFit ρ (D.pars m ψ) as :=
    spineFit_of_sat_imp (hPars.1 m hm ψ).symm (hPars.2.1 m hm ψ) hspP
  have hsplitDs : (B.abMem m ψ).map (·.2.2) = D.pars m ψ ++ D.ids m ψ := by
    dsimp only [D, blockLfpDatum]
    rw [IdssMem_getD B hm ψ]
    unfold ParsMem IdsMem
    rw [← List.map_append, List.take_append_drop]
  have hspAll : SpineFit ρ ((B.abMem m ψ).map (·.2.2)) (as ++ is) := by
    rw [hsplitDs]; exact hspPars.append hspI
  have hspLams : SpineFit ρ (((B.abMem m ψ).map fun d => (B.wSort ψ + 1, d.2.2)).map (·.2)) (as ++ is) := by
    simpa [List.map_map, Function.comp_def] using hspAll
  rw [hleafEq, mkLamsC,
    mkLamsAV_fold (fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact Nat.succ_ne_zero _) hspLams]
  have hlenAs : as.length = spec.nP := by
    have h1 := hspPars.length_eq
    dsimp only [D, blockLfpDatum] at h1
    unfold ParsMem at h1
    simpa [hlenM] using h1
  have htake : (as ++ is).take spec.nP = as := by rw [← hlenAs, List.take_left]
  have hdrop : (as ++ is).drop spec.nP = is := by rw [← hlenAs, List.drop_left]
  have h0 := (hbodyAt ρ (as ++ is) hspAll).1
  rwa [htake, hdrop] at h0

/-- Real Stage 1: folds all block members using `realFormerLeaf` (`uniformFormerBodyAV`),
discharging `unitlike` via `blockLfpDatum_carrier_case` and `eta` by vacuity. -/
private theorem buildRealStage1 {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁Dummy : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hacDummy : u₁Dummy.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁Dummy) :
    ∃ u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse,
      u₁.mp.base2.acval =
        acvalWithList u.mp.base2.acval
          (spec.members.map fun mem => (mem.cv.name, realFormerLeaf B C (memberIdx spec mem))) ∧
      ModelExt u.mp u₁.mp ∧
      u₁.lfpBlocks = u.lfpBlocks := by
  let inBlock : Key md → Prop := fun k => k ∈ spec.memberNames
  let leaves : UniformMemberSpec md → (LevelParam → Nat) → AnnotTerm :=
    fun mem => realFormerLeaf B C (memberIdx spec mem)
  have hndMem : (spec.members.map fun mem => mem.cv.name).Nodup := members_names_nodup h.names_nodup
  have hmemInfo : ∀ mem ∈ spec.members,
      ∃ i, i < spec.members.length ∧ spec.members[i]? = some mem ∧ memberIdx spec mem = i := by
    intro mem hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨i, hi, List.getElem?_eq_getElem hi, memberIdx_eq hndMem (List.getElem?_eq_getElem hi)⟩
  have hfreshM : ∀ mem ∈ spec.members, env.find? mem.cv.name = none := fun mem hmem =>
    h.names_fresh (UniformBlockSpec.memberInfo mem) (memberInfo_mem_blockInfos hmem)
  have hnresM : ∀ mem ∈ spec.members, Ix.Kernel.reservedBasisNames.contains mem.cv.name = false :=
    fun mem hmem =>
      h.names_notReserved (UniformBlockSpec.memberInfo mem) (memberInfo_mem_blockInfos hmem)
  have hwfM : ∀ mem ∈ spec.members,
      mem.cv.type.hasFvar = false ∧
      mem.cv.type.allLevelParamsDefined mem.cv.levelParams = true ∧
      mem.cv.type.constsResolve env = true ∧
      mem.cv.type.looseBVarsBounded 0 = true ∧
      Ix.Kernel.IndCapsWF (.indInfo mem.cv mem.caps) := by
    intro mem hmem
    obtain ⟨i, hi, hget, _⟩ := hmemInfo mem hmem
    obtain ⟨mem', _, _, _, _, _, hget', _, _, hrun, _⟩ := h.formers_ok i hi
    obtain rfl := Option.some.inj (hget.symm.trans hget')
    obtain ⟨_, _, _, _, hlb, hfv, hann, hlpsDef, hres, _, _⟩ := hrun
    obtain ⟨hfv', hlb'⟩ := (judgeFrames_rulesJ env).annot_syntax hann hfv hlb
    exact ⟨hfv', hlpsDef, hres, hlb', h.members_capsWF mem hmem⟩
  have hleafM : ∀ mem ∈ spec.members,
      (∀ ψ, Term.Closed (leaves mem ψ).erase) ∧
      (∀ ψ₁ ψ₂, (∀ p ∈ mem.cv.levelParams, ψ₁ p = ψ₂ p) → leaves mem ψ₁ = leaves mem ψ₂) ∧
      (∀ ψ ρ, WellDenotedV V ρ (leaves mem ψ)) := by
    intro mem hmem
    obtain ⟨i, hi, _, hidx⟩ := hmemInfo mem hmem
    have hlps : mem.cv.levelParams = spec.lps := h.member_lps mem hmem
    refine ⟨fun ψ => by simp only [leaves, hidx]; exact bvarsBelow_realFormerLeaf h B C hi ψ,
      fun ψ₁ ψ₂ hψ => by
        simp only [leaves, hidx]
        exact realFormerLeaf_params B C i (hlps ▸ hψ),
      fun ψ ρ => by
        simp only [leaves, hidx]
        exact (realFormerLeaf_facts u h B u₁Dummy hacDummy C hi ψ).1 ρ⟩
  obtain ⟨u₁, hac₁, hext₁, hlfp₁⟩ := foldUniformFormersEx u inBlock spec.members leaves
    (fun mem hmem => List.mem_map_of_mem hmem)
    hfreshM hndMem hnresM
    (fun T' cvT' caps' hf _ hres heta => hE T' cvT' caps' hf heta hres)
    hwfM hleafM
    (fun pre mem suf hsplit => by
      have hpreSub : ∀ m ∈ pre, m ∈ spec.members := fun m hm => by rw [hsplit]; simp [hm]
      have hmemIn : mem ∈ spec.members := by rw [hsplit]; simp
      obtain ⟨i, hi, hget, hidx⟩ := hmemInfo mem hmemIn
      have hconsNd : (((pre ++ [mem]).map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
        have hsub : List.Sublist ((pre ++ [mem]).map (·.cv.name)) (spec.members.map (·.cv.name)) := by
          rw [hsplit, show pre ++ mem :: suf = (pre ++ [mem]) ++ suf by simp]
          exact List.Sublist.map _ (List.sublist_append_left _ _)
        simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem.sublist hsub
      have hconsFr : ∀ c ∈ (pre ++ [mem]).map UniformBlockSpec.memberInfo, env.find? c.name = none := by
        intro c hc
        obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hm' with h1 | h1
        · exact hfreshM m' (hpreSub m' h1)
        · rw [List.mem_singleton] at h1
          exact h1 ▸ hfreshM mem hmemIn
      have hstepMono : ∀ (φ' : LevelParam → Nat) (d : Nat) (e : Expr md) (ea : AnnotTerm),
          ConstsBound env e → denoteMeta u.mp.base2.acval env φ' d e = some ea →
          denoteMeta
            (acvalWith (acvalWithList u.mp.base2.acval (pre.map fun x => (x.cv.name, leaves x)))
              mem.cv.name (leaves mem))
            ⟨.indInfo mem.cv mem.caps :: (consInfos env (pre.map UniformBlockSpec.memberInfo)).consts⟩
            φ' d e = some ea := by
        intro φ' d e ea hcb hden
        have hstep1 := denoteMeta_consInfos_mono
          (pre.map UniformBlockSpec.memberInfo)
          (pre.map fun x => (x.cv.name, leaves x))
          (by simp [List.map_map, Function.comp_def, memberInfo_name])
          (fun c hc => hconsFr c (by simp only [List.map_append]; exact List.mem_append_left _ hc))
          (by
            have hsub : List.Sublist (pre.map (·.cv.name)) (spec.members.map (·.cv.name)) := by
              rw [hsplit, List.map_append]; exact List.sublist_append_left _ _
            simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem.sublist hsub)
          (fun c hc tbl heq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact nomatch heq)
          φ' d hcb hden
        have hfrPre : (consInfos env (pre.map UniformBlockSpec.memberInfo)).find? mem.cv.name = none := by
          refine consInfos_find?_fresh env _ _ (hfreshM mem hmemIn) fun c hc heq => ?_
          obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hc
          have hmemPre : mem.cv.name ∈ pre.map (·.cv.name) := by
            rw [← heq]; exact List.mem_map_of_mem hm'
          rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hndMem
          exact hndMem.2.2 mem.cv.name hmemPre mem.cv.name (.head _) rfl
        have hcbPre : ConstsBound (consInfos env (pre.map UniformBlockSpec.memberInfo)) e :=
          constsBound_mono (fun n hn => by
            cases hfind : env.find? n with
            | none => rw [hfind] at hn; simp at hn
            | some ci =>
              have hne : ∀ c ∈ pre.map UniformBlockSpec.memberInfo, c.name ≠ n := fun c hc heq => by
                have hfrC := hconsFr c (by simp only [List.map_append]; exact List.mem_append_left _ hc)
                rw [heq, hfind] at hfrC; exact nomatch hfrC
              rw [consInfos_find?_not_mem hne, hfind]; rfl) hcb
        exact denoteMeta_cons_mono (c₀ := .indInfo mem.cv mem.caps) hfrPre
          (ConsCrossAt.ofNtc fun _ h => nomatch h) φ' d hcbPre hstep1
      refine ⟨fun ψ => ?_, fun m₂ hm₂ T cvT caps hin hf _ => ?_⟩
      · obtain ⟨mem', hget', hdenM, hwdM, _, _, _, _, _, _, _⟩ := B.mem_reads i hi ψ
        obtain rfl := Option.some.inj (hget.symm.trans hget')
        have hcbM : ConstsBound env mem.cv.type := constsBound_of_constsResolve _ (hwfM mem hmemIn).2.2.1
        refine ⟨B.taMem i ψ, hstepMono ψ 0 mem.cv.type (B.taMem i ψ) hcbM hdenM, hwdM, fun ρ => ?_⟩
        simp only [leaves, hidx]
        exact (realFormerLeaf_facts u h B u₁Dummy hacDummy C hi ψ).2.1 ρ
      · have hTfresh : env.find? T = none := by
          obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hin
          exact hfreshM m' hm'
        have hpreInfoNd : ((pre.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
          have hsub : List.Sublist (pre.map (·.cv.name)) (spec.members.map (·.cv.name)) := by
            rw [hsplit, List.map_append]; exact List.sublist_append_left _ _
          simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem.sublist hsub
        have hfPreOrMem : ∃ m' ∈ pre ++ [mem], m'.cv.name = T ∧ m'.cv = cvT ∧ m'.caps = caps := by
          rw [Ix.Kernel.Env.find?_cons] at hf
          split at hf
          · next heq =>
            injection hf with hci
            injection hci with hcv hc
            exact ⟨mem, by simp, heq, hcv, hc⟩
          · rw [consInfos_eq_append] at hf
            have hmemT : ∃ c ∈ (pre.map UniformBlockSpec.memberInfo).reverse, c.name = T :=
              Classical.byContradiction fun hnot => by
                have hne : ∀ c ∈ (pre.map UniformBlockSpec.memberInfo).reverse, c.name ≠ T :=
                  fun c hc heq => hnot ⟨c, hc, heq⟩
                rw [EnvExt.find?_append_of_fresh hne] at hf
                rw [hTfresh] at hf; exact nomatch hf
            obtain ⟨c, hcRev, hcName⟩ := hmemT
            obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hcRev)
            have hfM' := consInfos_find?_mem env (pre.map UniformBlockSpec.memberInfo) hpreInfoNd
              (UniformBlockSpec.memberInfo m') (List.mem_map_of_mem hm')
            rw [consInfos_eq_append] at hfM'
            change (⟨(pre.map UniformBlockSpec.memberInfo).reverse ++ env.consts⟩ : Env md).find? m'.cv.name = _ at hfM'
            change m'.cv.name = T at hcName
            rw [hcName, hf] at hfM'
            injection hfM' with hci
            injection hci with hcv hc
            exact ⟨m', List.mem_append_left _ hm', hcName, hcv.symm, hc.symm⟩
        obtain ⟨m', hm'In, rfl, rfl, rfl⟩ := hfPreOrMem
        have hm'Spec : m' ∈ spec.members := by
          rcases List.mem_append.mp hm'In with hm'Pre | hm'Mem
          · exact hpreSub m' hm'Pre
          · simp only [List.mem_singleton] at hm'Mem; subst hm'Mem; exact hmemIn
        obtain ⟨idx', hidx'Lt, hidx'Get, hidx'Eq⟩ := hmemInfo m' hm'Spec
        obtain ⟨_, _, _, hunitCaps, hetaCaps⟩ := h.members_caps_ok m' hm'Spec
        constructor
        · -- `eta`: vacuous in Stage 1 because no block constructor is installed yet
          intro heta hfam
          exfalso
          obtain ⟨_, _, _, c0, hctorsEq, hetaCtor, _, _⟩ := hetaCaps heta
          obtain ⟨C', hC', _, ⟨cvC', hfC'⟩, _⟩ := hfam
          obtain rfl : C' = c0.cv.name := Option.some.inj (hC'.symm.trans hetaCtor)
          have hc0Flat : (idx', 0, c0) ∈ spec.flatCtors :=
            mem_flatCtors_iff.mpr ⟨m', hidx'Get, by simp [hctorsEq]⟩
          have hc0Fresh : env.find? c0.cv.name = none :=
            h.names_fresh _ (ctorInfo_mem_blockInfos hc0Flat)
          have hneAll : ∀ m'' ∈ pre ++ [mem], m''.cv.name ≠ c0.cv.name := fun m'' hm'' => by
            have hm''Spec : m'' ∈ spec.members := by
              rcases List.mem_append.mp hm'' with h1 | h1
              · exact hpreSub m'' h1
              · simp only [List.mem_singleton] at h1; subst h1; exact hmemIn
            exact formers_ctors_disjoint h.names_nodup hm''Spec hc0Flat
          have hnone : (⟨.indInfo mem.cv mem.caps ::
              (consInfos env (pre.map UniformBlockSpec.memberInfo)).consts⟩ : Env md).find?
              c0.cv.name = none := by
            rw [Ix.Kernel.Env.find?_cons]
            split
            · next heq => exact absurd heq (hneAll mem (by simp))
            · exact consInfos_find?_fresh env _ _ hc0Fresh fun c hc heq => by
                obtain ⟨m'', hm'', rfl⟩ := List.mem_map.mp hc
                exact hneAll m'' (List.mem_append_left _ hm'') heq
          rw [hnone] at hfC'; exact nomatch hfC'
        · -- `unitlike`: 0-index member with 0 ctors or 1 nullary ctor
          intro hunit φ' us _
          obtain ⟨hnIdx0, hunitP, hctorsCase⟩ := hunitCaps hunit
          let ψ' := Level.substFn φ' m'.cv.levelParams us
          have hm'Res : m'.cv.type.constsResolve env = true := (hwfM m' hm'Spec).2.2.1
          obtain ⟨mem0, hget0, hden0, hwd0, hEq0, hlen0, hbits0, _, _, _, _⟩ :=
            B.mem_reads idx' hidx'Lt ψ'
          obtain rfl := Option.some.inj (hidx'Get.symm.trans hget0)
          have hdenInst : denoteMeta u.mp.base2.acval env φ' 0
              (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) = some (B.taMem idx' ψ') := by
            rw [denoteMeta_instLevels (acvalParamsAt_of_core u.mp.base2) φ' 0 m'.cv.type]
            exact hden0
          have hcbInst : ConstsBound env (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) :=
            constsBound_of_constsResolve _ (by rw [Ix.Kernel.Expr.constsResolve_instantiateLevelParams]; exact hm'Res)
          refine ⟨B.taMem idx' ψ', by rw [hm₂]; exact hstepMono φ' 0 _ _ hcbInst hdenInst, hwd0,
            fun ρ ts rest x y htsLen hfit hmx hmy => ?_⟩
          have hacVal : m₂.acval m'.cv.name = realFormerLeaf B C idx' := by
            rw [hm₂]
            have h1 : acvalWith (acvalWithList u.mp.base2.acval
                (pre.map fun x => (x.cv.name, leaves x))) mem.cv.name (leaves mem) =
              acvalWithList u.mp.base2.acval
                ((pre ++ [mem]).map fun x => (x.cv.name, leaves x)) := by
              have go : ∀ (xs : List (UniformMemberSpec md))
                  (base : Key md → (LevelParam → Nat) → AnnotTerm),
                  acvalWith (acvalWithList base (xs.map fun x => (x.cv.name, leaves x)))
                    mem.cv.name (leaves mem) =
                  acvalWithList base ((xs ++ [mem]).map fun x => (x.cv.name, leaves x)) := by
                intro xs
                induction xs with
                | nil => intro base; rfl
                | cons a xs ih =>
                  intro base
                  simp only [List.cons_append, List.map_cons, acvalWithList_cons]
                  exact ih _
              exact go pre u.mp.base2.acval
            rw [h1]
            have hndPM : ((pre ++ [mem]).map (·.cv.name)).Nodup := by
              simpa [List.map_map, Function.comp_def, memberInfo_name] using hconsNd
            have hlu := acvalWithList_lookup u.mp.base2.acval (·.cv.name) leaves (pre ++ [mem])
              hndPM m' hm'In
            simpa [leaves, hidx'Eq] using hlu
          have hspMem : SpineFit ρ ((B.abMem idx' ψ').map (·.2.2)) ts :=
            spineFit_of_teleFit_eq_mkPisAV_sort (by rw [htsLen, hunitP, hlen0, hnIdx0, Nat.add_zero])
              hbits0 (hEq0 ρ) hfit
          have hidsNil : (blockLfpDatum B C).ids idx' ψ' = [] := by
            dsimp only [blockLfpDatum]
            rw [IdssMem_getD B hidx'Lt ψ']
            unfold IdsMem
            rw [List.drop_eq_nil_of_le (by omega)]; rfl
          have hparsEq : ((B.abMem idx' ψ').map (·.2.2)) = (blockLfpDatum B C).pars idx' ψ' := by
            dsimp only [blockLfpDatum]; unfold ParsMem
            rw [List.take_of_length_le (by omega)]
          have hPars := blockLfpDatum_pars u h B C
          have hspP : SpineFit ρ (blockLfpDatum B C |>.params ψ') ts :=
            spineFit_of_sat_imp (hPars.1 idx' hidx'Lt ψ') (hPars.2.2 idx' hidx'Lt ψ') (hparsEq ▸ hspMem)
          have hρp : Sat V (Params B ψ').reverse (consList ts ρ) := by
            simpa [blockLfpDatum] using sat_consList_of_spineFit (Sat_nil V ρ) hspP
          have hfold := (realFormerLeaf_facts u h B u₁Dummy hacDummy C hidx'Lt ψ').2.2
            ρ ts [] hspP (by rw [hidsNil]; trivial)
          simp only [List.append_nil] at hfold
          have htup : tupW ((blockLfpDatum B C).u idx' ψ') ([] : List V) = pt := by
            unfold tupW; split <;> rfl
          rw [htup] at hfold
          rw [hacVal, hfold] at hmx hmy
          have hptMem : (pt : V) ∈ˢ (blockLfpDatum B C).idx ψ' (consList ts ρ) idx' := by
            unfold LfpDatum.idx idxSet; rw [hidsNil]; exact pt_mem_unitSet
          obtain ⟨jx, fsx, hfx, rfl⟩ :=
            blockLfpDatum_carrier_case u h B u₁Dummy hacDummy C hρp hidx'Lt hptMem hmx
          obtain ⟨jy, fsy, hfy, rfl⟩ :=
            blockLfpDatum_carrier_case u h B u₁Dummy hacDummy C hρp hidx'Lt hptMem hmy
          have hgetM : spec.members.getD idx' default = m' := by
            rw [List.getD_eq_getElem?_getD, hidx'Get]; rfl
          rcases hctorsCase with hnil | ⟨c0, hsingle, hnF0⟩
          · have hlt := hfx.1; dsimp only [blockLfpDatum] at hlt; rw [hgetM, hnil] at hlt
            exact absurd hlt (Nat.not_lt_zero _)
          · have hjx0 : jx = 0 := by
              have hlt := hfx.1; dsimp only [blockLfpDatum] at hlt; rw [hgetM, hsingle] at hlt
              simp only [List.length_singleton] at hlt; omega
            have hjy0 : jy = 0 := by
              have hlt := hfy.1; dsimp only [blockLfpDatum] at hlt; rw [hgetM, hsingle] at hlt
              simp only [List.length_singleton] at hlt; omega
            subst hjx0; subst hjy0
            have hctor0 : m'.ctors[0]? = some c0 := by rw [hsingle]; rfl
            obtain ⟨_, hnfLen, _⟩ := C.ctor_data idx' hidx'Lt m' hidx'Get 0 (by rw [hsingle]; exact Nat.zero_lt_one) c0 hctor0 ψ'
            have hnilx : fsx = [] := List.eq_nil_of_length_eq_zero (by
              have := hfx.2.1.length_eq; dsimp only [blockLfpDatum] at this; omega)
            have hnily : fsy = [] := List.eq_nil_of_length_eq_zero (by
              have := hfy.2.1.length_eq; dsimp only [blockLfpDatum] at this; omega)
            rw [hnilx, hnily])
  have hexEq : (spec.members.map fun mem => mem.cv.name).reverse ++ [] = spec.memberNames.reverse := by
    simp [UniformBlockSpec.memberNames]
  exact ⟨EnvModelUEx.mk u₁.mp u₁.lfpBlocks u₁.lfp_ok
      (Eq.mp (congrArg (LfpCoverEx (envAfterFormers spec env) u₁.lfpBlocks) hexEq) u₁.lfpCover),
    hac₁, hext₁, hlfp₁⟩

/-! ### `uReplaceApps` bridge and constructor reading bundle at `u₁Real` -/

private theorem lfpReads_at_stage1 {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    {u₁D : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (C : CtorBundle B u₁D)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, realFormerLeaf B C (memberIdx spec mem)))) :
    LfpReads u₁.mp.base2.acval (envAfterFormers spec env) (blockLfpDatum B C) := by
  have hndMem : (spec.members.map (·.cv.name)).Nodup := members_names_nodup h.names_nodup
  have hndInfos : ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem
  have hmono : ∀ (φ' : LevelParam → Nat) (d : Nat) (e : Expr md) (ea : AnnotTerm),
      ConstsBound env e → denoteMeta u.mp.base2.acval env φ' d e = some ea →
      denoteMeta u₁.mp.base2.acval (envAfterFormers spec env) φ' d e = some ea := by
    intro φ' d e ea hcb hden
    rw [hac₁]
    exact denoteMeta_consInfos_mono
      (spec.members.map UniformBlockSpec.memberInfo)
      (spec.members.map fun mem => (mem.cv.name, realFormerLeaf B C (memberIdx spec mem)))
      (by simp [List.map_map, Function.comp_def, memberInfo_name])
      (fun c hc => by
        obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hc
        exact h.names_fresh _ (memberInfo_mem_blockInfos hmem))
      hndInfos
      (fun c hc tbl hh => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact nomatch hh)
      φ' d hcb hden
  intro mm hmm
  have hmmSpec : mm < spec.members.length := hmm
  have hgetM : spec.members[mm]? = some (spec.members[mm]) := List.getElem?_eq_getElem hmmSpec
  have hmemName : (blockLfpDatum B C).member mm = (spec.members[mm]).cv.name := by
    unfold LfpDatum.member
    dsimp only [blockLfpDatum]
    simp [UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, hgetM]
  have hfM : (envAfterFormers spec env).find? ((blockLfpDatum B C).member mm) =
      some (.indInfo (spec.members[mm]).cv (spec.members[mm]).caps) := by
    rw [hmemName]
    exact consInfos_find?_mem env (spec.members.map UniformBlockSpec.memberInfo) hndInfos
      (UniformBlockSpec.memberInfo (spec.members[mm]))
      (List.mem_map_of_mem (List.getElem_mem hmmSpec))
  have hresM : (spec.members[mm]).cv.type.constsResolve env = true := by
    obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok mm hmmSpec
    obtain rfl := Option.some.inj (hgetM.symm.trans hget0)
    exact hrun0.2.2.2.2.2.2.2.2.1
  refine ⟨(spec.members[mm]).cv, (spec.members[mm]).caps, hfM, fun ψ => ?_⟩
  obtain ⟨mem', hget', hdenM, _, hEqM, _, hbitsM, _, _, hstripM, _⟩ := B.mem_reads mm hmmSpec ψ
  obtain rfl := Option.some.inj (hgetM.symm.trans hget')
  refine ⟨B.taMem mm ψ, B.abMem mm ψ,
    hmono ψ 0 (spec.members[mm]).cv.type (B.taMem mm ψ) (constsBound_of_constsResolve _ hresM) hdenM,
    hEqM, ?_, hbitsM, hstripM⟩
  dsimp only [blockLfpDatum]
  rw [IdssMem_getD B hmmSpec ψ]
  unfold ParsMem IdsMem
  rw [← List.map_append, List.take_append_drop]

private theorem foldl_app_member_eq_holeVal_go_real {w : Nat} :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {ρ : Nat → V} {f : V} {g : List V → V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      f ∈ˢ interp V ρ (mkPisAV ab (.sort w)) →
      (∀ is : List V, SpineFit ρ (ab.map (·.2.2)) is →
        is.foldl SetTheory.app f = g is ∧ g is ∈ˢ (univ w : V)) →
      f = holeFam ρ (ab.map (·.2.2)) g
  | [], ρ, f, g, _, _, hfg => (hfg [] trivial).1
  | (u, v, A) :: rest, ρ, f, g, hpos, hf, hfg => by
    have hv : v ≠ 0 := hpos (u, v, A) (.head _)
    have hfPi : f ∈ˢ piSet (interp V ρ A) (fun a => interp V (cons a ρ) (mkPisAV rest (.sort w))) := by
      simpa only [mkPisAV, interp_pi, piR, hv, ↓reduceIte] using hf
    have hholePi : holeFam ρ (A :: rest.map (·.2.2)) g ∈ˢ
        piSet (interp V ρ A) (fun a => interp V (cons a ρ) (mkPisAV rest (.sort w))) := by
      unfold holeFam
      rw [← piR_pos (v := 1) (by decide)]
      refine lamR_mem fun x hx => ?_
      have hax : SetTheory.app f x ∈ˢ interp V (cons x ρ) (mkPisAV rest (.sort w)) :=
        app_mem_of_mem_piSet hfPi hx
      have heq := foldl_app_member_eq_holeVal_go_real (fun d hd => hpos d (.tail _ hd)) hax fun is hsp => by
        have h := hfg (x :: is) ⟨hx, hsp⟩
        simpa only [List.foldl_cons] using h
      rwa [← heq]
    refine eq_of_mem_piSet_app_eq hfPi hholePi fun x hx => ?_
    have hax : SetTheory.app f x ∈ˢ interp V (cons x ρ) (mkPisAV rest (.sort w)) :=
      app_mem_of_mem_piSet hfPi hx
    have hholeApp : SetTheory.app (holeFam ρ (A :: rest.map (·.2.2)) g) x =
        holeFam (cons x ρ) (rest.map (·.2.2)) (fun is => g (x :: is)) := by
      conv => lhs; unfold holeFam
      exact app_lamR_pos (v := 1) (by decide) hx
    show SetTheory.app f x = SetTheory.app (holeFam ρ (A :: rest.map (·.2.2)) g) x
    rw [hholeApp]
    exact foldl_app_member_eq_holeVal_go_real (fun d hd => hpos d (.tail _ hd)) hax fun is hsp => by
      have h := hfg (x :: is) ⟨hx, hsp⟩
      simpa only [List.foldl_cons] using h

private theorem foldl_app_member_eq_holeVal_real {env : Env md} {mp : EnvModelM V μ env}
    {D : LfpDatum V md}
    (hkN : D.k ≤ D.N)
    (hleaf : ∀ mm, mm < D.k → ∀ (ψ : LevelParam → Nat) (ρ : Nat → V) (as is : List V),
      SpineFit ρ (D.params ψ) as → SpineFit (consList as ρ) (D.ids mm ψ) is →
      (as ++ is).foldl SetTheory.app (interp V ρ (mp.base2.acval (D.member mm) ψ)) =
        SetTheory.app (D.carrier ψ (consList as ρ) mm) (tupW (D.u mm ψ) is))
    (hparsLen : ∀ mm, mm < D.k → ∀ ψ, (D.pars mm ψ).length = (D.params ψ).length)
    (hparsSat : ∀ mm, mm < D.k → ∀ ψ ρ, Sat V (D.params ψ).reverse ρ → Sat V (D.pars mm ψ).reverse ρ)
    (hR : LfpReads mp.base2.acval env D)
    {mm : Nat} (hmm : mm < D.k) {ψ : LevelParam → Nat} {ρ : Nat → V} {ps : List V}
    (hspP : SpineFit ρ (D.params ψ) ps) :
    ps.foldl SetTheory.app (interp V ρ (mp.base2.acval (D.member mm) ψ)) =
      D.holeVal ψ (consList ps ρ) (D.carrier ψ (consList ps ρ)) mm := by
  obtain ⟨cv, caps, hf, hRψ⟩ := hR mm hmm
  obtain ⟨ta, ab, hta, htaEq, habMap, habPos, _⟩ := hRψ ψ
  have hmem0 : interp V ρ (mp.base2.acval (D.member mm) ψ) ∈ˢ interp V ρ (mkPisAV ab (.sort (D.w ψ))) := by
    rw [← htaEq ρ]
    have hname : (ConstantInfo.indInfo cv caps).name = D.member mm :=
      Ix.Kernel.Semantics.Env.find?_name hf
    have hmemC := mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hf) ψ ta hta ρ
    rwa [hname] at hmemC
  have hlenP : ps.length = (D.pars mm ψ).length := by
    rw [hspP.length_eq, hparsLen mm hmm ψ]
  have hspPars : SpineFit ρ (D.pars mm ψ) ps :=
    spineFit_of_sat_imp (hparsLen mm hmm ψ).symm (hparsSat mm hmm ψ) hspP
  have htakeMap : (ab.take ps.length).map (·.2.2) = D.pars mm ψ := by
    have h := congrArg (List.take (D.pars mm ψ).length) habMap
    rw [← List.map_take, List.take_left, ← hlenP] at h
    exact h
  have hdropMap : (ab.drop ps.length).map (·.2.2) = D.ids mm ψ := by
    have h := congrArg (List.drop (D.pars mm ψ).length) habMap
    rw [← List.map_drop, List.drop_left, ← hlenP] at h
    exact h
  have hmemAfter : ps.foldl SetTheory.app (interp V ρ (mp.base2.acval (D.member mm) ψ)) ∈ˢ
      interp V (consList ps ρ) (mkPisAV (ab.drop ps.length) (.sort (D.w ψ))) := by
    have go : ∀ (ab1 ab2 : List (Nat × Nat × AnnotTerm)) (xs : List V) (σ : Nat → V) (f : V),
        xs.length = ab1.length →
        (∀ d ∈ ab1, d.2.1 ≠ 0) →
        f ∈ˢ interp V σ (mkPisAV (ab1 ++ ab2) (.sort (D.w ψ))) →
        SpineFit σ (ab1.map (·.2.2)) xs →
        xs.foldl SetTheory.app f ∈ˢ interp V (consList xs σ) (mkPisAV ab2 (.sort (D.w ψ))) := by
      intro ab1
      induction ab1 with
      | nil =>
        intro ab2 xs σ f hlen _ hf _
        cases xs with
        | nil => exact hf
        | cons _ _ => simp at hlen
      | cons d ab1 ih =>
        intro ab2 xs σ f hlen hpos hf hsp
        cases xs with
        | nil => simp at hlen
        | cons x xs =>
          have hv : d.2.1 ≠ 0 := hpos d (.head _)
          have hfPi : f ∈ˢ piSet (interp V σ d.2.2)
              (fun a => interp V (cons a σ) (mkPisAV (ab1 ++ ab2) (.sort (D.w ψ)))) := by
            simpa only [List.cons_append, mkPisAV, interp_pi, piR, hv, ↓reduceIte] using hf
          exact ih ab2 xs (cons x σ) (SetTheory.app f x) (by simpa using hlen)
            (fun d' hd' => hpos d' (.tail _ hd')) (app_mem_of_mem_piSet hfPi hsp.1) hsp.2
    have hsplit : ab = ab.take ps.length ++ ab.drop ps.length := (List.take_append_drop _ _).symm
    have hlen1 : ps.length = (ab.take ps.length).length := by
      have := congrArg List.length habMap
      simp only [List.length_map, List.length_append] at this
      rw [List.length_take]; omega
    rw [hsplit] at hmem0
    exact go (ab.take ps.length) (ab.drop ps.length) ps ρ _ hlen1
      (fun d hd => habPos d (List.mem_of_mem_take hd)) hmem0 (by rw [htakeMap]; exact hspPars)
  unfold LfpDatum.holeVal
  rw [← hdropMap]
  refine foldl_app_member_eq_holeVal_go_real (fun d hd => habPos d (List.mem_of_mem_drop hd))
    hmemAfter fun is hspI => ?_
  rw [hdropMap] at hspI
  have hl := hleaf mm hmm ψ ρ ps is hspP hspI
  rw [List.foldl_append] at hl
  have hmmN : mm < D.N := Nat.lt_of_lt_of_le hmm hkN
  have hmemCar := famSpace_app (lfpTuple_mem (D.w ψ) D.N (D.idx ψ (consList ps ρ)) (D.Φ ψ (consList ps ρ)) mm hmmN)
    (tupW_mem hspI)
  exact ⟨hl, hmemCar⟩

private theorem uPhApp?_renFV_real {nP k : Nat} :
    ∀ {n : Nat} {e : Expr md}, n ≤ nP →
      uPhApp? 0 (e.renFV (fun i => if i < nP then i else i + k)) n = uPhApp? 0 e n
  | 0, .const _ _, _ => rfl
  | 0, .bvar _, _ | 0, .fvar _ _, _ | 0, .sort _, _ | 0, .app _ _, _
  | 0, .lam _ _ _, _ | 0, .forallE _ _ _, _ | 0, .letE _ _ _ _, _
  | 0, .lit _, _ | 0, .proj _ _ _, _ => by simp [Expr.renFV, uPhApp?]
  | n + 1, .app f (.fvar j _), hn => by
    simp only [Expr.renFV, uPhApp?, Nat.zero_add]
    by_cases hlt : j < nP
    · simp only [hlt, ↓reduceIte]
      split
      · exact uPhApp?_renFV_real (by omega)
      · rfl
    · have hne1 : ¬ (j + k = n) := by omega
      have hne2 : ¬ (j = n) := by omega
      simp [hlt, hne1, hne2]
  | n + 1, .app _ (.bvar _), _ | n + 1, .app _ (.sort _), _ | n + 1, .app _ (.const _ _), _
  | n + 1, .app _ (.app _ _), _ | n + 1, .app _ (.lam _ _ _), _ | n + 1, .app _ (.forallE _ _ _), _
  | n + 1, .app _ (.letE _ _ _ _), _ | n + 1, .app _ (.lit _), _ | n + 1, .app _ (.proj _ _ _), _
  | n + 1, .bvar _, _ | n + 1, .fvar _ _, _ | n + 1, .sort _, _ | n + 1, .const _ _, _
  | n + 1, .lam _ _ _, _ | n + 1, .forallE _ _ _, _ | n + 1, .letE _ _ _ _, _
  | n + 1, .lit _, _ | n + 1, .proj _ _ _, _ => by simp [Expr.renFV, uPhApp?]

private theorem uPhApp?_instantiate1_ge_real {nP idx : Nat} (hge : nP ≤ idx) (ty : Expr md) :
    ∀ {n : Nat} (e : Expr md) (lvl : Nat), n ≤ nP →
      uPhApp? 0 (e.instantiate1 (.fvar idx ty) lvl) n = uPhApp? 0 e n
  | 0, .bvar j, lvl, _ => by
    unfold Expr.instantiate1; split
    · rfl
    · split <;> rfl
  | 0, .const _ _, _, _ | 0, .fvar _ _, _, _ | 0, .sort _, _, _ | 0, .app _ _, _, _
  | 0, .lam _ _ _, _, _ | 0, .forallE _ _ _, _, _ | 0, .letE _ _ _ _, _, _
  | 0, .lit _, _, _ | 0, .proj _ _ _, _, _ => by simp [Expr.instantiate1, uPhApp?]
  | n + 1, .app f a, lvl, hn => by
    cases a with
    | fvar j _ =>
      simp only [Expr.instantiate1, uPhApp?]
      split
      · exact uPhApp?_instantiate1_ge_real hge ty f lvl (by omega)
      · rfl
    | bvar j =>
      simp only [Expr.instantiate1]
      split
      · simp only [uPhApp?, Nat.zero_add]
        have hne : ¬ (idx = n) := by omega
        simp [hne]
      · split <;> rfl
    | _ => simp [Expr.instantiate1, uPhApp?]
  | n + 1, .bvar j, lvl, _ => by
    unfold Expr.instantiate1; split
    · rfl
    · split <;> rfl
  | n + 1, .fvar _ _, _, _ | n + 1, .sort _, _, _ | n + 1, .const _ _, _, _
  | n + 1, .lam _ _ _, _, _ | n + 1, .forallE _ _ _, _, _ | n + 1, .letE _ _ _ _, _, _
  | n + 1, .lit _, _, _ | n + 1, .proj _ _ _, _, _ => by simp [Expr.instantiate1, uPhApp?]

private theorem uReplaceApps_instantiate1_ge_real {f : Key md → List Level → Option (Expr md)}
    {nP idx : Nat} (hge : nP ≤ idx) (ty : Expr md)
    (hfClosed : ∀ c us r, f c us = some r → r.looseBVarsBounded 0 = true) :
    ∀ (e : Expr md) (lvl : Nat),
      uReplaceApps f 0 nP (e.instantiate1 (.fvar idx ty) lvl) =
      (uReplaceApps f 0 nP e).instantiate1 (.fvar idx ty) lvl
  | .bvar j, lvl => by
    simp only [uReplaceApps, Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .lit _, _ => rfl
  | .const c us, lvl => by
    simp only [Expr.instantiate1, uReplaceApps]
    cases hh : uAppHole? f 0 nP (.const c us) with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := hh
      exact (instantiate1_of_looseBVarsBounded r
        (Expr.looseBVarsBounded_mono (Nat.zero_le lvl) (hfClosed c' us' r hfr))).symm
  | .app a x, lvl => by
    have hhEq : uAppHole? f 0 nP ((Expr.app a x).instantiate1 (.fvar idx ty) lvl) =
        uAppHole? f 0 nP (.app a x) := by
      unfold uAppHole?
      rw [uPhApp?_instantiate1_ge_real hge ty (.app a x) lvl (Nat.le_refl _)]
    simp only [Expr.instantiate1, uReplaceApps]
    rw [show uAppHole? f 0 nP (.app (a.instantiate1 (.fvar idx ty) lvl) (x.instantiate1 (.fvar idx ty) lvl)) =
        uAppHole? f 0 nP (.app a x) from hhEq]
    cases hh : uAppHole? f 0 nP (.app a x) with
    | none =>
      simp only [Option.getD_none, Expr.instantiate1,
        uReplaceApps_instantiate1_ge_real hge ty hfClosed a lvl,
        uReplaceApps_instantiate1_ge_real hge ty hfClosed x lvl]
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := hh
      exact (instantiate1_of_looseBVarsBounded r
        (Expr.looseBVarsBounded_mono (Nat.zero_le lvl) (hfClosed c' us' r hfr))).symm
  | .lam t b _, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed t lvl,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed b (lvl + 1)]
  | .forallE t b _, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed t lvl,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed b (lvl + 1)]
  | .letE t v b _, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed t lvl,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed v lvl,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed b (lvl + 1)]
  | .proj _ _ e, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge_real hge ty hfClosed e lvl]

private theorem denoteMeta_uPhApp?_real {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} :
    ∀ {n d : Nat} {e : Expr md} {c : Key md} {us : List Level} {ea : AnnotTerm},
      uPhApp? 0 e n = some (c, us) →
      denoteMeta acval env ψ (n + d) e = some ea →
      ∃ ci, env.find? c = some ci ∧ us.length = ci.toConstantVal.levelParams.length ∧
        ea = AnnotTerm.mkAppN (acval c (Level.substFn ψ ci.toConstantVal.levelParams us))
          ((List.range n).map fun k => .bvar (n + d - 1 - k))
  | 0, d, .const c' us', c, us, ea, hp, hden => by
    simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [denoteMeta] at hden
    cases hf : env.find? c' with
    | none => simp [hf] at hden
    | some ci =>
      have hden' := hden
      simp only [hf] at hden'
      split at hden'
      · rename_i hlen
        obtain rfl := Option.some.inj hden'
        exact ⟨ci, rfl, hlen, rfl⟩
      · exact nomatch hden'
  | n + 1, d, .app f (.fvar j ty), c, us, ea, hp, hden => by
    simp only [uPhApp?] at hp
    split at hp
    · rename_i hj
      obtain ⟨fa, aa, hfa, haa, rfl⟩ := denoteMeta_app_inv hden
      rw [denoteMeta_fvar] at haa
      obtain rfl := Option.some.inj haa
      obtain ⟨ci, hf, hlen, rfl⟩ := denoteMeta_uPhApp?_real (d := d + 1) hp
        (by rwa [show n + (d + 1) = n + 1 + d by omega])
      refine ⟨ci, hf, hlen, ?_⟩
      rw [List.range_succ, List.map_append, List.map_singleton, AnnotTerm.mkAppN_append]
      simp only [AnnotTerm.mkAppN]
      have hargEq : n + 1 + d - 1 - j = n + 1 + d - 1 - n := by omega
      rw [hargEq]
      congr 1; congr 1
      refine List.map_congr_left fun k _ => ?_
      congr 1; omega
    · exact nomatch hp
  | 0, _, .bvar _, _, _, _, hp, _ | 0, _, .fvar _ _, _, _, _, hp, _ | 0, _, .sort _, _, _, _, hp, _
  | 0, _, .app _ _, _, _, _, hp, _ | 0, _, .lam _ _ _, _, _, _, hp, _
  | 0, _, .forallE _ _ _, _, _, _, hp, _ | 0, _, .letE _ _ _ _, _, _, _, hp, _
  | 0, _, .lit _, _, _, _, hp, _ | 0, _, .proj _ _ _, _, _, _, hp, _
  | _ + 1, _, .bvar _, _, _, _, hp, _ | _ + 1, _, .fvar _ _, _, _, _, hp, _
  | _ + 1, _, .sort _, _, _, _, hp, _ | _ + 1, _, .const _ _, _, _, _, hp, _
  | _ + 1, _, .lam _ _ _, _, _, _, hp, _ | _ + 1, _, .forallE _ _ _, _, _, _, hp, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, hp, _ | _ + 1, _, .lit _, _, _, _, hp, _
  | _ + 1, _, .proj _ _ _, _, _, _, hp, _
  | _ + 1, _, .app _ (.bvar _), _, _, _, hp, _ | _ + 1, _, .app _ (.sort _), _, _, _, hp, _
  | _ + 1, _, .app _ (.const _ _), _, _, _, hp, _ | _ + 1, _, .app _ (.app _ _), _, _, _, hp, _
  | _ + 1, _, .app _ (.lam _ _ _), _, _, _, hp, _ | _ + 1, _, .app _ (.forallE _ _ _), _, _, _, hp, _
  | _ + 1, _, .app _ (.letE _ _ _ _), _, _, _, hp, _ | _ + 1, _, .app _ (.lit _), _, _, _, hp, _
  | _ + 1, _, .app _ (.proj _ _ _), _, _, _, hp, _ => by simp [uPhApp?] at hp

private theorem denoteMeta_uReplaceApps_real_interp {env : Env md} {mp : EnvModelM V μ env}
    {D : LfpDatum V md} {lps : List LevelParam} {nP : Nat} {ψ : LevelParam → Nat}
    {ρ : Nat → V} {ps : List V}
    (hkN : D.k ≤ D.N)
    (hleaf : ∀ mm, mm < D.k → ∀ (ψ' : LevelParam → Nat) (ρ' : Nat → V) (as is : List V),
      SpineFit ρ' (D.params ψ') as → SpineFit (consList as ρ') (D.ids mm ψ') is →
      (as ++ is).foldl SetTheory.app (interp V ρ' (mp.base2.acval (D.member mm) ψ')) =
        SetTheory.app (D.carrier ψ' (consList as ρ') mm) (tupW (D.u mm ψ') is))
    (hparsLen : ∀ mm, mm < D.k → ∀ ψ', (D.pars mm ψ').length = (D.params ψ').length)
    (hparsSat : ∀ mm, mm < D.k → ∀ ψ' ρ', Sat V (D.params ψ').reverse ρ' → Sat V (D.pars mm ψ').reverse ρ')
    (hR : LfpReads mp.base2.acval env D)
    (hMemLps : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
      cv.levelParams = lps)
    (hDlen : D.names.length = D.k)
    (hspP : SpineFit ρ (D.params ψ) ps) (hlenP : ps.length = nP) :
    let m := mp.base2
    let ρp := consList ps ρ
    let sub := uNestCanonSub D.names (lps.map .param) nP
    let ren := fun i => if i < nP then i else i + D.k
    ∀ (e : Expr md) (d : Nat) (ea ea' : AnnotTerm) (vs : List V),
      vs.length = d →
      Expr.WScoped (nP + d) e →
      denoteMeta m.acval env ψ (nP + d) e = some ea →
      denoteMeta m.acval env ψ (nP + D.k + d) (uReplaceApps sub 0 nP (e.renFV ren)) = some ea' →
      interp V (consList vs ρp) ea = interp V (consList vs (D.frame ψ ρp (D.carrier ψ ρp))) ea' := by
  intro m ρp sub ren e
  have hClosed : ∀ c us r, sub c us = some r → r.looseBVarsBounded 0 = true := by
    intro c us r hr
    simp only [sub, uNestCanonSub] at hr
    split at hr
    · simp only [Option.map_eq_some_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr; rfl
    · exact nomatch hr
  have go : ∀ (sz : Nat) (e : Expr md), e.sizeB ≤ sz →
      ∀ (d : Nat) (ea ea' : AnnotTerm) (vs : List V),
        vs.length = d →
        Expr.WScoped (nP + d) e →
        denoteMeta m.acval env ψ (nP + d) e = some ea →
        denoteMeta m.acval env ψ (nP + D.k + d) (uReplaceApps sub 0 nP (e.renFV ren)) = some ea' →
        interp V (consList vs ρp) ea = interp V (consList vs (D.frame ψ ρp (D.carrier ψ ρp))) ea' := by
    intro sz
    induction sz with
    | zero =>
      intro e hsz
      have hpos : 0 < e.sizeB := by cases e <;> simp [Expr.sizeB]
      omega
    | succ sz ih =>
      intro e hsz d ea ea' vs hvs hws hden hden'
      cases e with
      | bvar _ => simp [denoteMeta] at hden
      | sort _ =>
        simp only [Expr.renFV, uReplaceApps, denoteMeta_sort, Option.some.injEq] at hden hden'
        subst hden; subst hden'; rfl
      | lit l =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        cases l with
        | natVal n =>
          have hden0 : denoteMeta m.acval env ψ 0 (.lit (.natVal n)) = some ea := by
            simpa [denoteMeta] using hden
          have heaEq : ea = ea' := by
            have h1 : denoteMeta m.acval env ψ (nP + d) (.lit (.natVal n)) =
                denoteMeta m.acval env ψ (nP + D.k + d) (.lit (.natVal n)) := by simp [denoteMeta]
            rw [h1, hden'] at hden; exact (Option.some.inj hden).symm
          subst heaEq
          exact interp_eq_of_closed
            (denote_closed m.cval_closed (e := .lit (.natVal n)) rfl rfl
              (denoteMeta_erase m.acval_erase 0 _ hden0)) _ _
        | strVal s =>
          have hden0 : denoteMeta m.acval env ψ 0 (.lit (.strVal s)) = some ea := by
            simpa [denoteMeta] using hden
          have heaEq : ea = ea' := by
            have h1 : denoteMeta m.acval env ψ (nP + d) (.lit (.strVal s)) =
                denoteMeta m.acval env ψ (nP + D.k + d) (.lit (.strVal s)) := by simp [denoteMeta]
            rw [h1, hden'] at hden; exact (Option.some.inj hden).symm
          subst heaEq
          exact interp_eq_of_closed
            (denote_closed m.cval_closed (e := .lit (.strVal s)) rfl rfl
              (denoteMeta_erase m.acval_erase 0 _ hden0)) _ _
      | fvar idx ty =>
        have hlt : idx < nP + d := (by simpa only [Expr.WScoped] using hws : idx < nP + d ∧ _).1
        simp only [Expr.renFV, uReplaceApps, denoteMeta_fvar, Option.some.injEq] at hden hden'
        subst hden; subst hden'
        simp only [interp_bvar, ren]
        by_cases hi : idx < nP
        · simp only [hi, ↓reduceIte]
          rw [consList_get_ge vs ρp (nP + d - 1 - idx) (by omega),
              consList_get_ge vs (D.frame ψ ρp (D.carrier ψ ρp)) (nP + D.k + d - 1 - idx) (by omega)]
          have h1 : nP + D.k + d - 1 - idx - vs.length = (nP + d - 1 - idx - vs.length) + D.k := by omega
          rw [h1]
          unfold LfpDatum.frame
          rw [consList_get_ge _ ρp _ (by simp only [List.length_map, List.length_range]; omega)]
          simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        · simp only [hi, ↓reduceIte]
          have hposEq : nP + D.k + d - 1 - (idx + D.k) = nP + d - 1 - idx := by omega
          rw [hposEq]
          exact consList_get_lt vs _ _ _ (by omega)
      | const c us =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        cases hh : uAppHole? sub 0 nP (.const c us) with
        | none =>
          rw [hh] at hden'
          simp only [Option.getD_none] at hden'
          have heaEq : ea = ea' := by
            have h1 : denoteMeta m.acval env ψ (nP + d) (.const c us) =
                denoteMeta m.acval env ψ (nP + D.k + d) (.const c us) := by simp [denoteMeta]
            rw [h1, hden'] at hden; exact (Option.some.inj hden).symm
          subst heaEq
          cases hf : env.find? c with
          | none => simp [denoteMeta, hf] at hden
          | some ci =>
            simp only [denoteMeta, hf] at hden
            split at hden
            · cases hden; exact interp_eq_of_closed (m.cval_closed c _) _ _
            · exact nomatch hden
        | some r =>
          rw [hh] at hden'
          simp only [Option.getD_some] at hden'
          simp only [uAppHole?, Option.bind_eq_some_iff] at hh
          obtain ⟨⟨c', us'⟩, hp, hsub⟩ := hh
          simp only [sub, uNestCanonSub] at hsub
          split at hsub
          · rename_i husEq
            simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨mm, hmmFind, rfl⟩ := hsub
            have hmmK : mm < D.k := by
              rw [← hDlen]; exact (List.findIdx?_eq_some_iff_getElem.mp hmmFind).1
            have hDmem : D.member mm = c' := by
              unfold LfpDatum.member
              have hget := List.findIdx?_eq_some_iff_getElem.mp hmmFind
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hget.1, Option.getD_some]
              exact beq_iff_eq.mp hget.2.1
            obtain ⟨ci, hf, _, rfl⟩ := denoteMeta_uPhApp?_real (d := d) hp hden
            have hnP0 : nP = 0 := by cases nP with | zero => rfl | succ _ => simp [uPhApp?] at hp
            subst hnP0
            have hpsNil : ps = [] := List.eq_nil_of_length_eq_zero hlenP
            subst hpsNil
            rw [denoteMeta_fvar] at hden'; obtain rfl := Option.some.inj hden'
            obtain ⟨cvM, capsM, hfM, _⟩ := hR mm hmmK
            rw [hDmem] at hfM; rw [hfM] at hf
            obtain rfl := Option.some.inj hf
            have hlpsEq := hMemLps mm hmmK cvM capsM (hDmem.symm ▸ hfM)
            have husEq' : us' = lps.map .param := beq_iff_eq.mp husEq
            have hacEq : m.acval c' (Level.substFn ψ cvM.levelParams us') = m.acval (D.member mm) ψ := by
              rw [hDmem]
              refine m.acval_params c' _ hfM _ _ fun p _ => ?_
              rw [husEq', hlpsEq]
              exact congrFun (Level.substFn_param_self ψ lps) p
            simp only [ConstantInfo.toConstantVal, List.range_zero, List.map_nil, AnnotTerm.mkAppN, hacEq, interp_bvar]
            rw [interp_eq_of_closed (m.cval_closed _ _) (consList vs ρp) ρ]
            rw [consList_get_ge vs (D.frame ψ ρp (D.carrier ψ ρp)) (0 + D.k + d - 1 - (0 + mm)) (by omega)]
            have hpos : 0 + D.k + d - 1 - (0 + mm) - vs.length = D.k - 1 - mm := by omega
            rw [hpos]
            unfold LfpDatum.frame
            rw [consList_range_map_get _ ρp D.k mm hmmK]
            simpa [List.foldl_nil, ρp] using
              foldl_app_member_eq_holeVal_real (mp := mp) hkN hleaf hparsLen hparsSat hR hmmK hspP
          · exact nomatch hsub
      | app a x =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        have hhEq : uAppHole? sub 0 nP (.app (a.renFV ren) (x.renFV ren)) =
            uAppHole? sub 0 nP (.app a x) := by
          unfold uAppHole?
          have hren := uPhApp?_renFV_real (nP := nP) (k := D.k) (e := .app a x) (Nat.le_refl nP)
          exact congrArg (Option.bind · fun p => sub p.1 p.2) hren
        rw [hhEq] at hden'
        cases hh : uAppHole? sub 0 nP (.app a x) with
        | none =>
          rw [hh] at hden'
          simp only [Option.getD_none] at hden'
          obtain ⟨aa, xa, ha, hx, rfl⟩ := denoteMeta_app_inv hden
          obtain ⟨aa', xa', ha', hx', rfl⟩ := denoteMeta_app_inv hden'
          have hws' : Expr.WScoped (nP + d) a ∧ Expr.WScoped (nP + d) x := by
            simpa only [Expr.WScoped] using hws
          simp only [Expr.sizeB] at hsz
          rw [interp_app, interp_app,
            ih a (by omega) d aa aa' vs hvs hws'.1 ha ha',
            ih x (by omega) d xa xa' vs hvs hws'.2 hx hx']
        | some r =>
          rw [hh] at hden'
          simp only [Option.getD_some] at hden'
          simp only [uAppHole?, Option.bind_eq_some_iff] at hh
          obtain ⟨⟨c', us'⟩, hp, hsub⟩ := hh
          simp only [sub, uNestCanonSub] at hsub
          split at hsub
          · rename_i husEq
            simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨mm, hmmFind, rfl⟩ := hsub
            have hmmK : mm < D.k := by
              rw [← hDlen]; exact (List.findIdx?_eq_some_iff_getElem.mp hmmFind).1
            have hDmem : D.member mm = c' := by
              unfold LfpDatum.member
              have hget := List.findIdx?_eq_some_iff_getElem.mp hmmFind
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hget.1, Option.getD_some]
              exact beq_iff_eq.mp hget.2.1
            obtain ⟨ci, hf, _, rfl⟩ := denoteMeta_uPhApp?_real (d := d) hp hden
            rw [denoteMeta_fvar] at hden'; obtain rfl := Option.some.inj hden'
            obtain ⟨cvM, capsM, hfM, _⟩ := hR mm hmmK
            rw [hDmem] at hfM; rw [hfM] at hf
            obtain rfl := Option.some.inj hf
            have hlpsEq := hMemLps mm hmmK cvM capsM (hDmem.symm ▸ hfM)
            have husEq' : us' = lps.map .param := beq_iff_eq.mp husEq
            have hacEq : m.acval c' (Level.substFn ψ cvM.levelParams us') = m.acval (D.member mm) ψ := by
              rw [hDmem]
              refine m.acval_params c' _ hfM _ _ fun p _ => ?_
              rw [husEq', hlpsEq]
              exact congrFun (Level.substFn_param_self ψ lps) p
            rw [ConstantInfo.toConstantVal, hacEq, interp_mkAppN_foldl,
              interp_eq_of_closed (m.cval_closed _ _) (consList vs ρp) ρ]
            have hargsMap : (((List.range nP).map fun k => AnnotTerm.bvar (nP + d - 1 - k)).map
                (interp V (consList vs ρp))) = ps := by
              apply List.ext_getElem
              · simp [hlenP]
              · intro k hk1 hk2
                simp only [List.getElem_map, List.getElem_range, interp_bvar]
                rw [consList_get_ge vs ρp (nP + d - 1 - k) (by omega)]
                have hpos : nP + d - 1 - k - vs.length = nP - 1 - k := by omega
                rw [hpos]
                have hrangePs : ps = (List.range nP).map fun j => ps.getD j pt := by
                  apply List.ext_getElem
                  · simp [hlenP]
                  · intro j hj1 _
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
                have hρpEq : ρp = consList ((List.range nP).map fun j => ps.getD j pt) ρ := by
                  show consList ps ρ = _; rw [← hrangePs]
                conv => lhs; rw [hρpEq]
                rw [consList_range_map_get _ ρ nP k (by simp at hk1; exact hk1)]
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
            rw [hargsMap, interp_bvar,
              consList_get_ge vs (D.frame ψ ρp (D.carrier ψ ρp)) (nP + D.k + d - 1 - (nP + mm)) (by omega)]
            have hpos : nP + D.k + d - 1 - (nP + mm) - vs.length = D.k - 1 - mm := by omega
            rw [hpos]
            unfold LfpDatum.frame
            rw [consList_range_map_get _ ρp D.k mm hmmK]
            exact foldl_app_member_eq_holeVal_real (mp := mp) hkN hleaf hparsLen hparsSat hR hmmK hspP
          · exact nomatch hsub
      | lam t b mb =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        obtain ⟨ta, ba, ht, hb, rfl⟩ := denoteMeta_lam_inv hden
        obtain ⟨ta', ba', ht', hb', rfl⟩ := denoteMeta_lam_inv hden'
        have hws' : Expr.WScoped (nP + d) t ∧ Expr.WScoped (nP + d) b := by
          simpa only [Expr.WScoped] using hws
        simp only [Expr.sizeB] at hsz
        have htEq := ih t (by omega) d ta ta' vs hvs hws'.1 ht ht'
        rw [interp_lam, interp_lam, htEq]
        refine lamR_congr fun v _ => ?_
        have hhb' : denoteMeta m.acval env ψ (nP + D.k + (d + 1))
            (uReplaceApps sub 0 nP ((b.instantiate1 (.fvar (nP + d) t)).renFV ren)) = some ba' := by
          rw [Expr.renFV_instantiate1]
          have hfvEq : (Expr.fvar (nP + d) t).renFV ren = .fvar (nP + D.k + d) (t.renFV ren) := by
            simp only [Expr.renFV, ren, show ¬ (nP + d < nP) by omega, ↓reduceIte]
            congr 1; omega
          rw [hfvEq, uReplaceApps_instantiate1_ge_real (by omega) _ hClosed,
            show nP + D.k + (d + 1) = nP + D.k + d + 1 by omega]
          rw [denoteMeta_eq_of_exprEqFvarTy (nP + D.k + d + 1)
            ((ExprEqFvarTy.refl _).instantiate1 (ExprEqFvarTy.fvar _ _ _) 0)]
          exact hb'
        have hcons : ∀ (σ : Nat → V), cons v (consList vs σ) = consList (vs ++ [v]) σ := by
          intro σ; rw [consList_append]; rfl
        rw [hcons, hcons]
        exact ih (b.instantiate1 (.fvar (nP + d) t)) (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar (nP + d) t) rfl]; omega)
          (d + 1) ba ba' (vs ++ [v]) (by simp [hvs])
          (by rw [show nP + (d + 1) = nP + d + 1 by omega]; exact hws'.1.instantiate1 0 hws'.2)
          (by rwa [show nP + (d + 1) = nP + d + 1 by omega]) hhb'
      | forallE t b mb =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        obtain ⟨ta, ba, ht, hb, rfl⟩ := denoteMeta_forallE_inv hden
        obtain ⟨ta', ba', ht', hb', rfl⟩ := denoteMeta_forallE_inv hden'
        have hws' : Expr.WScoped (nP + d) t ∧ Expr.WScoped (nP + d) b := by
          simpa only [Expr.WScoped] using hws
        simp only [Expr.sizeB] at hsz
        have htEq := ih t (by omega) d ta ta' vs hvs hws'.1 ht ht'
        rw [interp_pi, interp_pi, htEq]
        refine piR_congr fun v _ => ?_
        have hhb' : denoteMeta m.acval env ψ (nP + D.k + (d + 1))
            (uReplaceApps sub 0 nP ((b.instantiate1 (.fvar (nP + d) t)).renFV ren)) = some ba' := by
          rw [Expr.renFV_instantiate1]
          have hfvEq : (Expr.fvar (nP + d) t).renFV ren = .fvar (nP + D.k + d) (t.renFV ren) := by
            simp only [Expr.renFV, ren, show ¬ (nP + d < nP) by omega, ↓reduceIte]
            congr 1; omega
          rw [hfvEq, uReplaceApps_instantiate1_ge_real (by omega) _ hClosed,
            show nP + D.k + (d + 1) = nP + D.k + d + 1 by omega]
          rw [denoteMeta_eq_of_exprEqFvarTy (nP + D.k + d + 1)
            ((ExprEqFvarTy.refl _).instantiate1 (ExprEqFvarTy.fvar _ _ _) 0)]
          exact hb'
        have hcons : ∀ (σ : Nat → V), cons v (consList vs σ) = consList (vs ++ [v]) σ := by
          intro σ; rw [consList_append]; rfl
        rw [hcons, hcons]
        exact ih (b.instantiate1 (.fvar (nP + d) t)) (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar (nP + d) t) rfl]; omega)
          (d + 1) ba ba' (vs ++ [v]) (by simp [hvs])
          (by rw [show nP + (d + 1) = nP + d + 1 by omega]; exact hws'.1.instantiate1 0 hws'.2)
          (by rwa [show nP + (d + 1) = nP + d + 1 by omega]) hhb'
      | letE _ _ _ _ => simp [denoteMeta] at hden
      | proj sn j subE =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        obtain ⟨sa, hsa, hcaseA⟩ := denoteMeta_proj_inv hden
        obtain ⟨sb, hsb, hcaseB⟩ := denoteMeta_proj_inv hden'
        have hwsSub : Expr.WScoped (nP + d) subE := by simpa only [Expr.WScoped] using hws
        simp only [Expr.sizeB] at hsz
        have hsubEq := ih subE (by omega) d sa sb vs hvs hwsSub hsa hsb
        rcases hcaseA with ⟨entryA, hfpA, hprojA⟩ | ⟨hfpA, hprojA⟩
        · rcases hcaseB with ⟨entryB, hfpB, hprojB⟩ | ⟨hfpB, _⟩
          · rw [hfpA] at hfpB; cases hfpB
            simp only [projNodeAV?] at hprojA hprojB
            split at hprojA
            · rename_i hle
              simp only [hle, ↓reduceIte, Option.some.injEq] at hprojA hprojB
              rw [← hprojA, ← hprojB, projAV_interp, projAV_interp, hsubEq]
            · rename_i hgt
              simp only [hgt, ↓reduceIte] at hprojA hprojB
              split at hprojA
              · rename_i hsome
                simp only [hsome, ↓reduceIte, Option.some.injEq] at hprojA hprojB
                rw [← hprojA, ← hprojB, interp_chain, interp_chain, hsubEq]
                congr 1; funext n
                exact interp_eq_of_closed (m.cval_closed _ _) _ _
              · exact nomatch hprojA
          · rw [hfpA] at hfpB; exact nomatch hfpB
        · rcases hcaseB with ⟨_, hfpB, _⟩ | ⟨_, hprojB⟩
          · rw [hfpA] at hfpB; exact nomatch hfpB
          · rcases j with _ | _ | j
            · simp only [AnnotTerm.projPair?, Option.some.injEq] at hprojA hprojB
              rw [← hprojA, ← hprojB, interp_fst, interp_fst, hsubEq]
            · simp only [AnnotTerm.projPair?, Option.some.injEq] at hprojA hprojB
              rw [← hprojA, ← hprojB, interp_snd, interp_snd, hsubEq]
            · simp [AnnotTerm.projPair?] at hprojA
  exact go e.sizeB e (Nat.le_refl _)

private theorem denoteMeta_uInstPisWith_phs_real {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} :
    ∀ (k d : Nat) {e e0 : Expr md} {ds : List (Nat × Nat × AnnotTerm)} {bodyA : AnnotTerm},
      denoteMeta acval env ψ d e = some (mkPisAV ds bodyA) →
      k ≤ ds.length →
      uInstPisWith ((List.range k).map fun j => .fvar (d + j) (.sort .zero)) e = some e0 →
      denoteMeta acval env ψ (d + k) e0 = some (mkPisAV (ds.drop k) bodyA)
  | 0, d, _, _, _, _, hden, _, hinst => by
    simp only [List.range_zero, List.map_nil, uInstPisWith, Option.some.injEq] at hinst
    subst hinst; simpa using hden
  | k + 1, d, .forallE dom body mb, e0, ds, bodyA, hden, hle, hinst => by
    cases ds with
    | nil => simp at hle
    | cons d0 ds' =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hinst
      simp only [uInstPisWith, Function.comp_def, Nat.add_zero] at hinst
      obtain ⟨ta, ba, _, hb, hpi⟩ := denoteMeta_forallE_inv hden
      obtain ⟨_, _, _, hbaEq⟩ := AnnotTerm.pi.inj hpi
      have hb' : denoteMeta acval env ψ (d + 1) (body.instantiate1 (.fvar d (.sort .zero))) =
          some (mkPisAV ds' bodyA) := by
        rw [denoteMeta_eq_of_exprEqFvarTy (d + 1)
          ((ExprEqFvarTy.refl body).instantiate1 (ExprEqFvarTy.fvar _ _ _) 0), hb, hbaEq]
      have hmapEq : (List.range k).map (fun x => Expr.fvar (md := md) (d + x.succ) (.sort .zero)) =
          (List.range k).map (fun j => Expr.fvar (md := md) (d + 1 + j) (.sort .zero)) :=
        List.map_congr_left fun j _ => by congr 1; omega
      rw [hmapEq] at hinst
      have ih := denoteMeta_uInstPisWith_phs_real k (d + 1) hb' (by simpa using hle) hinst
      simpa only [show d + 1 + k = d + (k + 1) by omega, List.drop_succ_cons] using ih
  | _ + 1, _, .bvar _, _, _, _, _, _, hinst | _ + 1, _, .fvar _ _, _, _, _, _, _, hinst
  | _ + 1, _, .sort _, _, _, _, _, _, hinst | _ + 1, _, .const _ _, _, _, _, _, _, hinst
  | _ + 1, _, .app _ _, _, _, _, _, _, hinst | _ + 1, _, .lam _ _ _, _, _, _, _, _, hinst
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, hinst | _ + 1, _, .lit _, _, _, _, _, _, hinst
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, hinst => by
    rw [List.range_succ_eq_map, List.map_cons] at hinst
    cases hinst

private theorem renFV_eq_self_of_wscoped_real {nP : Nat} {ren : Nat → Nat}
    (hren : ∀ i, i < nP → ren i = i) :
    ∀ {e : Expr md}, Expr.WScoped nP e → e.renFV ren = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx ty, hws => by
    have h' : idx < nP ∧ Expr.WScoped idx ty := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, hren idx h'.1,
      renFV_eq_self_of_wscoped_real hren (h'.2.mono (Nat.le_of_lt h'.1))]
  | .app f a, hws => by
    have h' : Expr.WScoped nP f ∧ Expr.WScoped nP a := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped_real hren h'.1, renFV_eq_self_of_wscoped_real hren h'.2]
  | .lam t b _, hws => by
    have h' : Expr.WScoped nP t ∧ Expr.WScoped nP b := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped_real hren h'.1, renFV_eq_self_of_wscoped_real hren h'.2]
  | .forallE t b _, hws => by
    have h' : Expr.WScoped nP t ∧ Expr.WScoped nP b := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped_real hren h'.1, renFV_eq_self_of_wscoped_real hren h'.2]
  | .letE t v b _, hws => by
    have h' : Expr.WScoped nP t ∧ Expr.WScoped nP v ∧ Expr.WScoped nP b := by
      simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped_real hren h'.1,
      renFV_eq_self_of_wscoped_real hren h'.2.1, renFV_eq_self_of_wscoped_real hren h'.2.2]
  | .proj _ _ e, hws => by
    have h' : Expr.WScoped nP e := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped_real hren h']

private theorem uInstPisWith_wscoped_real {n : Nat} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, Expr.WScoped n a) → Expr.WScoped n e →
      uInstPisWith args e = some res → Expr.WScoped n res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE dom b _, _, ha, he, h => by
    have he' : Expr.WScoped n dom ∧ Expr.WScoped n b := by simpa only [Expr.WScoped] using he
    exact uInstPisWith_wscoped_real (fun x hx => ha x (.tail _ hx))
      ((ha a (.head _)).instantiate1_gen 0 he'.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

private theorem uInstPisWith_stripPis_real {args : List (Expr md)} {n : Nat} :
    ∀ {e res : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md},
      e.stripPis (args.length + n) = some (bs, body) →
      uInstPisWith args e = some res →
      ∃ bs' body', res.stripPis n = some (bs', body') := by
  induction args with
  | nil =>
    intro e res bs body hst hi
    cases hi; exact ⟨bs, body, by simpa using hst⟩
  | cons a as ih =>
    intro e res bs body hst hi
    cases e with
    | forallE t b m =>
      simp only [List.length_cons, Nat.succ_add, Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs0, body0⟩, hb, heq⟩ := hst
      cases heq
      have hbInst : ∃ bs1 body1, (b.instantiate1 a 0).stripPis (as.length + n) = some (bs1, body1) := by
        have go : ∀ (k : Nat) (e0 : Expr md) (lvl : Nat) (bs2 : List (Expr md × BinderMeta)) (bd2 : Expr md),
            e0.stripPis k = some (bs2, bd2) →
            ∃ bs3 bd3, (e0.instantiate1 a lvl).stripPis k = some (bs3, bd3) := by
          intro k
          induction k with
          | zero => intro e0 lvl _ _ _; exact ⟨[], e0.instantiate1 a lvl, rfl⟩
          | succ k ihk =>
            intro e0 lvl bs2 bd2 h2
            cases e0 with
            | forallE t0 b0 m0 =>
              simp only [Expr.stripPis, Option.map_eq_some_iff] at h2
              obtain ⟨⟨bs4, bd4⟩, hb4, _⟩ := h2
              obtain ⟨bs3, bd3, h3⟩ := ihk b0 (lvl + 1) bs4 bd4 hb4
              exact ⟨(t0.instantiate1 a lvl, m0) :: bs3, bd3, by simp [Expr.instantiate1, Expr.stripPis, h3]⟩
            | _ => simp [Expr.stripPis] at h2
        exact go (as.length + n) b 0 bs0 body0 hb
      obtain ⟨bs1, body1, hb1⟩ := hbInst
      exact ih hb1 hi
    | _ => simp [uInstPisWith] at hi

private theorem uReplaceApps_mkPisAV_fields_and_body_eq {env : Env md} {mp : EnvModelM V μ env}
    {D : LfpDatum V md} {lps : List LevelParam} {nP : Nat} {ψ : LevelParam → Nat}
    {ρ : Nat → V} {ps : List V}
    (hkN : D.k ≤ D.N)
    (hleaf : ∀ mm, mm < D.k → ∀ (ψ' : LevelParam → Nat) (ρ' : Nat → V) (as is : List V),
      SpineFit ρ' (D.params ψ') as → SpineFit (consList as ρ') (D.ids mm ψ') is →
      (as ++ is).foldl SetTheory.app (interp V ρ' (mp.base2.acval (D.member mm) ψ')) =
        SetTheory.app (D.carrier ψ' (consList as ρ') mm) (tupW (D.u mm ψ') is))
    (hparsLen : ∀ mm, mm < D.k → ∀ ψ', (D.pars mm ψ').length = (D.params ψ').length)
    (hparsSat : ∀ mm, mm < D.k → ∀ ψ' ρ', Sat V (D.params ψ').reverse ρ' → Sat V (D.pars mm ψ').reverse ρ')
    (hR : LfpReads mp.base2.acval env D)
    (hMemLps : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
      cv.levelParams = lps)
    (hDlen : D.names.length = D.k)
    (hspP : SpineFit ρ (D.params ψ) ps) (hlenP : ps.length = nP) :
    let m := mp.base2
    let ρp := consList ps ρ
    let sub := uNestCanonSub D.names (lps.map .param) nP
    let ren := fun i => if i < nP then i else i + D.k
    ∀ (n d : Nat) {e0 : Expr md} {bs : List (Expr md × BinderMeta)} {bodyE : Expr md}
      {ds' ab : List (Nat × Nat × AnnotTerm)} {body0 body1 : AnnotTerm},
      e0.stripPis n = some (bs, bodyE) →
      Expr.WScoped (nP + d) e0 →
      denoteMeta m.acval env ψ (nP + d) e0 = some (mkPisAV ds' body0) →
      denoteMeta m.acval env ψ (nP + D.k + d) (uReplaceApps sub 0 nP (e0.renFV ren)) =
        some (mkPisAV ab body1) →
      ds'.length = n → ab.length = n →
      (∀ (j : Nat), j < n → ∀ (vs : List V), vs.length = d + j →
        interp V (consList vs ρp) ((ds'.getD j default).2.2) =
        interp V (consList vs (D.frame ψ ρp (D.carrier ψ ρp))) ((ab.getD j default).2.2)) ∧
      (∀ (vs : List V), vs.length = d + n →
        interp V (consList vs ρp) body0 =
        interp V (consList vs (D.frame ψ ρp (D.carrier ψ ρp))) body1) := by
  intro m ρp sub ren n
  have hClosed : ∀ c us r, sub c us = some r → r.looseBVarsBounded 0 = true := by
    intro c us r hr
    simp only [sub, uNestCanonSub] at hr
    split at hr
    · simp only [Option.map_eq_some_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr; rfl
    · exact nomatch hr
  induction n with
  | zero =>
    intro d e0 _ _ ds' ab body0 body1 _ hws hden hden' hdsL habL
    obtain rfl := List.eq_nil_of_length_eq_zero hdsL
    obtain rfl := List.eq_nil_of_length_eq_zero habL
    refine ⟨(fun _ hj => nomatch hj), fun vs hvs => ?_⟩
    exact denoteMeta_uReplaceApps_real_interp (mp := mp) hkN hleaf hparsLen hparsSat hR hMemLps hDlen hspP hlenP
      e0 d body0 body1 vs (by omega) hws hden hden'
  | succ n ih =>
    intro d e0 bs bodyE ds' ab body0 body1 hst hws hden hden' hdsL habL
    cases e0 with
    | forallE dom b mb =>
      cases ds' with
      | nil => simp at hdsL
      | cons d0 ds1 =>
        cases ab with
        | nil => simp at habL
        | cons a0 ab1 =>
          simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
          obtain ⟨⟨bs0, body0'⟩, hstB, _⟩ := hst
          have hws' : Expr.WScoped (nP + d) dom ∧ Expr.WScoped (nP + d) b := by
            simpa only [Expr.WScoped] using hws
          obtain ⟨ta, ba, ht, hb, hpi⟩ := denoteMeta_forallE_inv hden
          obtain ⟨_, _, htaEq, hbaEq⟩ := AnnotTerm.pi.inj hpi
          simp only [Expr.renFV, uReplaceApps] at hden'
          obtain ⟨ta', ba', ht', hb', hpi'⟩ := denoteMeta_forallE_inv hden'
          obtain ⟨_, _, hta'Eq, hba'Eq⟩ := AnnotTerm.pi.inj hpi'
          have hstInst : ∃ bs1 bd1, (b.instantiate1 (.fvar (nP + d) dom) 0).stripPis n = some (bs1, bd1) := by
            have go : ∀ (k : Nat) (e1 : Expr md) (lvl : Nat) (bs2 : List (Expr md × BinderMeta)) (bd2 : Expr md),
                e1.stripPis k = some (bs2, bd2) →
                ∃ bs3 bd3, (e1.instantiate1 (.fvar (nP + d) dom) lvl).stripPis k = some (bs3, bd3) := by
              intro k
              induction k with
              | zero => intro e1 lvl _ _ _; exact ⟨[], e1.instantiate1 (.fvar (nP + d) dom) lvl, rfl⟩
              | succ k ihk =>
                intro e1 lvl bs2 bd2 h2
                cases e1 with
                | forallE t1 b1 m1 =>
                  simp only [Expr.stripPis, Option.map_eq_some_iff] at h2
                  obtain ⟨⟨bs4, bd4⟩, hb4, _⟩ := h2
                  obtain ⟨bs3, bd3, h3⟩ := ihk b1 (lvl + 1) bs4 bd4 hb4
                  exact ⟨(t1.instantiate1 (.fvar (nP + d) dom) lvl, m1) :: bs3, bd3,
                    by simp [Expr.instantiate1, Expr.stripPis, h3]⟩
                | _ => simp [Expr.stripPis] at h2
            exact go n b 0 bs0 body0' hstB
          obtain ⟨bs1, bd1, hst1⟩ := hstInst
          have hhb' : denoteMeta m.acval env ψ (nP + D.k + (d + 1))
              (uReplaceApps sub 0 nP ((b.instantiate1 (.fvar (nP + d) dom)).renFV ren)) =
              some (mkPisAV ab1 body1) := by
            rw [Expr.renFV_instantiate1]
            have hfvEq : (Expr.fvar (nP + d) dom).renFV ren = .fvar (nP + D.k + d) (dom.renFV ren) := by
              simp only [Expr.renFV, ren, show ¬ (nP + d < nP) by omega, ↓reduceIte]
              congr 1; omega
            rw [hfvEq, uReplaceApps_instantiate1_ge_real (by omega) _ hClosed,
              show nP + D.k + (d + 1) = nP + D.k + d + 1 by omega]
            rw [denoteMeta_eq_of_exprEqFvarTy (nP + D.k + d + 1)
              ((ExprEqFvarTy.refl _).instantiate1 (ExprEqFvarTy.fvar _ _ _) 0)]
            rw [hb', hba'Eq]
          have hih := ih (d + 1) hst1
            (by rw [show nP + (d + 1) = nP + d + 1 by omega]; exact hws'.1.instantiate1 0 hws'.2)
            (by rw [show nP + (d + 1) = nP + d + 1 by omega, hb, hbaEq])
            hhb' (by simpa using hdsL) (by simpa using habL)
          refine ⟨fun j hj vs hvs => ?_, fun vs hvs => hih.2 vs (by omega)⟩
          cases j with
          | zero =>
            simp only [List.getD_cons_zero]
            rw [htaEq, hta'Eq]
            exact denoteMeta_uReplaceApps_real_interp (mp := mp) hkN hleaf hparsLen hparsSat hR hMemLps hDlen hspP hlenP
              dom d ta ta' vs (by omega) hws'.1 ht ht'
          | succ j =>
            simp only [List.getD_cons_succ]
            exact hih.1 j (by omega) vs (by omega)
    | _ => simp [Expr.stripPis] at hst

private theorem exprMemberFree_of_uNestOcc_false {names : List (Key md)} :
    ∀ (e : Expr md), uNestOcc names 0 0 e = false → exprMemberFree names e = true
  | .bvar _, _ | .sort _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .const n _, h => by
    simp only [uNestOcc] at h
    simp only [exprMemberFree, h]; rfl
  | .app f a, h => by
    simp only [uNestOcc, Bool.or_eq_false_iff] at h
    simp only [exprMemberFree, exprMemberFree_of_uNestOcc_false f h.1,
      exprMemberFree_of_uNestOcc_false a h.2]; rfl
  | .lam t b _, h | .forallE t b _, h => by
    simp only [uNestOcc, Bool.or_eq_false_iff] at h
    simp only [exprMemberFree, exprMemberFree_of_uNestOcc_false t h.1,
      exprMemberFree_of_uNestOcc_false b h.2]; rfl
  | .letE t v b _, h => by
    simp only [uNestOcc, Bool.or_eq_false_iff] at h
    simp only [exprMemberFree, exprMemberFree_of_uNestOcc_false t h.1.1,
      exprMemberFree_of_uNestOcc_false v h.1.2, exprMemberFree_of_uNestOcc_false b h.2]; rfl
  | .proj s _ e, h => by
    simp only [uNestOcc, Bool.or_eq_false_iff] at h
    simp only [exprMemberFree, h.1, exprMemberFree_of_uNestOcc_false e h.2]; rfl

private theorem spineFit_congr_eq :
    ∀ {Fs₁ Fs₂ : List AnnotTerm} {ρ₁ ρ₂ : Nat → V} {bs : List V},
      Fs₁.length = Fs₂.length →
      (∀ (i : Nat) (vs : List V), i < Fs₁.length → vs.length = i → SpineFit ρ₁ (Fs₁.take i) vs →
        interp V (consList vs ρ₁) (Fs₁.getD i default) = interp V (consList vs ρ₂) (Fs₂.getD i default)) →
      (SpineFit ρ₁ Fs₁ bs ↔ SpineFit ρ₂ Fs₂ bs)
  | [], [], _, _, [], _, _ => Iff.rfl
  | [], [], _, _, _ :: _, _, _ => Iff.rfl
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | F₁ :: Fs₁, F₂ :: Fs₂, ρ₁, ρ₂, [], _, _ => Iff.rfl
  | F₁ :: Fs₁, F₂ :: Fs₂, ρ₁, ρ₂, b :: bs, hlen, heq => by
    have h0 : interp V ρ₁ F₁ = interp V ρ₂ F₂ := by
      simpa [consList] using heq 0 [] (by simp) rfl trivial
    simp only [SpineFit, h0]
    by_cases hb : b ∈ˢ interp V ρ₂ F₂
    · refine ⟨fun h => ⟨hb, (spineFit_congr_eq (by simpa using hlen) (fun i vs hi hvs hsp => ?_)).mp h.2⟩,
        fun h => ⟨hb, (spineFit_congr_eq (by simpa using hlen) (fun i vs hi hvs hsp => ?_)).mpr h.2⟩⟩
      · have h1 := heq (i + 1) (b :: vs) (by simp; omega) (by simp [hvs]) ⟨by rwa [h0], hsp⟩
        simpa [consList] using h1
      · have h1 := heq (i + 1) (b :: vs) (by simp; omega) (by simp [hvs]) ⟨by rwa [h0], hsp⟩
        simpa [consList] using h1
    · exact ⟨fun h => absurd h.1 hb, fun h => absurd h.1 hb⟩

private theorem fieldsOkB_of_wd_and_eq {w : Nat} :
    ∀ {Fs₁ Fs₂ : List AnnotTerm} {ρ₁ ρ₂ : Nat → V},
      Fs₁.length = Fs₂.length →
      (∀ (i : Nat) (vs : List V), i < Fs₁.length → vs.length = i → SpineFit ρ₁ (Fs₁.take i) vs →
        WellDenotedV V (consList vs ρ₁) (Fs₁.getD i default) ∧
        interp V (consList vs ρ₁) (Fs₁.getD i default) = interp V (consList vs ρ₂) (Fs₂.getD i default)) →
      FieldsOkB w ρ₂ Fs₂ →
      FieldsOkB w ρ₁ Fs₁ ∧ FieldsValid ρ₁ Fs₁
  | [], [], _, _, _, _, _ => ⟨trivial, trivial⟩
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | F₁ :: Fs₁, F₂ :: Fs₂, ρ₁, ρ₂, hlen, hwdEq, hok₂ => by
    have h0 := hwdEq 0 [] (by simp) rfl trivial
    simp only [consList, List.getD_cons_zero] at h0
    have hrec : ∀ a, a ∈ˢ interp V ρ₁ F₁ → FieldsOkB w (cons a ρ₁) Fs₁ ∧ FieldsValid (cons a ρ₁) Fs₁ := by
      intro a ha
      refine fieldsOkB_of_wd_and_eq (by simpa using hlen) (fun i vs hi hvs hsp => ?_)
        (hok₂.2.2 a (h0.2 ▸ ha))
      have h1 := hwdEq (i + 1) (a :: vs) (by simp; omega) (by simp [hvs]) ⟨ha, hsp⟩
      simpa [consList] using h1
    exact ⟨⟨h0.1.1, fun hw => by rw [h0.2]; exact hok₂.2.1 hw, fun a ha => (hrec a ha).1⟩,
      ⟨h0.1.2, fun a ha => (hrec a ha).2⟩⟩

private theorem domsBelow_of_mkPisAV_closed :
    ∀ {ds : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm} {k : Nat},
      Term.bvarsBelow k (mkPisAV ds body).erase → DomsBelow k ds
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, domsBelow_of_mkPisAV_closed h.2⟩

private theorem wdV_of_mkPisAV_drop :
    ∀ {pds fds : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm} {ρ : Nat → V} {as : List V},
      WellDenotedV V ρ (mkPisAV (pds ++ fds) body) →
      SpineFit ρ (pds.map (·.2.2)) as →
      ∀ (i : Nat) (bs : List V), i < fds.length → bs.length = i →
        SpineFit (consList as ρ) ((fds.map (·.2.2)).take i) bs →
        WellDenotedV V (consList bs (consList as ρ)) ((fds.getD i default).2.2) := by
  intro pds
  induction pds with
  | nil =>
    intro fds body ρ as hwd hsp
    cases as with
    | cons _ _ => exact hsp.elim
    | nil =>
      simp only [consList]
      have go : ∀ (ds : List (Nat × Nat × AnnotTerm)) (σ : Nat → V),
          WellDenotedV V σ (mkPisAV ds body) →
          ∀ (i : Nat) (bs : List V), i < ds.length → bs.length = i →
            SpineFit σ ((ds.map (·.2.2)).take i) bs →
            WellDenotedV V (consList bs σ) ((ds.getD i default).2.2) := by
        intro ds
        induction ds with
        | nil => intro _ _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
        | cons d ds ih =>
          intro σ hwd' i bs hi hlen hsp'
          have hwd1 := hwd'.1; rw [mkPisAV, WellDenoted_pi] at hwd1
          have hwd2 := hwd'.2; rw [mkPisAV, AnnotValid_pi] at hwd2
          have hdWd : WellDenotedV V σ d.2.2 := ⟨hwd1.1, hwd2.1⟩
          cases i with
          | zero =>
            obtain rfl := List.eq_nil_of_length_eq_zero hlen
            simpa [consList] using hdWd
          | succ i =>
            cases bs with
            | nil => simp at hlen
            | cons b bs =>
              have hb : b ∈ˢ interp V σ d.2.2 := hsp'.1
              have htailWd : WellDenotedV V (cons b σ) (mkPisAV ds body) :=
                ⟨hwd1.2 b hb, hwd2.2.1 b hb⟩
              simpa [consList] using ih (cons b σ) htailWd i bs (by simpa using hi) (by simpa using hlen) hsp'.2
      exact go fds ρ hwd
  | cons d pds ih =>
    intro fds body ρ as hwd hsp
    cases as with
    | nil => exact hsp.elim
    | cons a as =>
      have hwd1 := hwd.1; rw [List.cons_append, mkPisAV, WellDenoted_pi] at hwd1
      have hwd2 := hwd.2; rw [List.cons_append, mkPisAV, AnnotValid_pi] at hwd2
      have htailWd : WellDenotedV V (cons a ρ) (mkPisAV (pds ++ fds) body) :=
        ⟨hwd1.2 a hsp.1, hwd2.2.1 a hsp.1⟩
      simpa [consList] using ih htailWd hsp.2

/-- Extracted per-constructor reading bundle at `u₁Real`, unifying constructor type reading,
bit-exactness (`vbC`), parameter/field/body bridges via `uReplaceApps`, and canonical crest reading. -/
private structure CtorReadReal {env : Env md} {u : EnvModelU V μ env} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md} (B : FormerBundle u spec w)
    {u₁D : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (C : CtorBundle B u₁D)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse) where
  dsC : Nat → Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)
  bodyC : Nat → Nat → (LevelParam → Nat) → AnnotTerm
  vbC : Nat → Nat → Level
  dsC_restrict : ∀ c j ψ, dsC c j (restrictLP spec.lps ψ) = dsC c j ψ
  bodyC_restrict : ∀ c j ψ, bodyC c j (restrictLP spec.lps ψ) = bodyC c j ψ
  ctor_real :
    let D := blockLfpDatum B C
    let env₁ := envAfterFormers spec env
    ∀ c, c < spec.members.length → ∀ mem, spec.members[c]? = some mem →
      ∀ j, j < mem.ctors.length → ∀ ct, mem.ctors[j]? = some ct →
        ∀ ψ : LevelParam → Nat,
          denoteMeta u₁.mp.base2.acval env₁ ψ 0 ct.cv.type =
            some (mkPisAV (dsC c j ψ) (bodyC c j ψ)) ∧
          (dsC c j ψ).length = spec.nP + ct.nF ∧
          (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV (dsC c j ψ) (bodyC c j ψ))) ∧
          DomsBelow 0 (dsC c j ψ) ∧
          (∀ d ∈ dsC c j ψ, (d.2.1 = 0 ↔ Level.eval (restrictLP spec.lps ψ) (vbC c j) = 0)) ∧
          (∀ ρ : Nat → V,
            Sat V (((dsC c j ψ).take spec.nP).map (·.2.2)).reverse ρ ↔
            Sat V (D.params ψ).reverse ρ) ∧
          (∀ (ρ : Nat → V) (as bs : List V),
            SpineFit ρ (D.params ψ) as →
            (SpineFit (consList as ρ) (((dsC c j ψ).drop spec.nP).map (·.2.2)) bs ↔
             SpineFit (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))) (D.fields ψ c j) bs)) ∧
          (∀ ρp : Nat → V, Sat V (D.params ψ).reverse ρp →
            FieldsOkB (D.w ψ) ρp (((dsC c j ψ).drop spec.nP).map (·.2.2)) ∧
            FieldsValid ρp (((dsC c j ψ).drop spec.nP).map (·.2.2))) ∧
          (∀ (ρ : Nat → V) (as bs : List V),
            SpineFit ρ (D.params ψ) as →
            SpineFit (consList as ρ) (((dsC c j ψ).drop spec.nP).map (·.2.2)) bs →
            ∃ t : V, t ∈ˢ D.idx ψ (consList as ρ) c ∧
              D.HFits ψ (consList as ρ) (D.carrier ψ (consList as ρ)) t c j bs ∧
              interp V (consList bs (consList as ρ)) (bodyC c j ψ) =
                sumSet (D.w ψ)
                  (sumFibre (D.w ψ) (cons t (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                    (rawChains B C ψ c)) ∧
              (D.w ψ ≠ 0 → Level.eval (restrictLP spec.lps ψ) (vbC c j) ≠ 0)) ∧
          (∀ canon, uNestCanonCrest spec.memberNames (spec.lps.map .param) spec.nP ct.cv.type = some canon →
            uNestOcc spec.memberNames 0 0 canon = false →
            denoteMeta u₁.mp.base2.acval env₁ ψ (spec.nP + D.k) canon =
              some (mkPisAV (C.abCur c j ψ)
                (AnnotTerm.mkAppN (.bvar (ct.nF + (D.k - 1 - c))) (D.resIdx ψ c j))))

private theorem extractCtorReadReal {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁D : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hacD : u₁D.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁D)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, realFormerLeaf B C (memberIdx spec mem)))) :
    Nonempty (CtorReadReal B C u₁) := by
  let D := blockLfpDatum B C
  let env₁ := envAfterFormers spec env
  have hndMem : (spec.members.map (·.cv.name)).Nodup := members_names_nodup h.names_nodup
  have hndInfos : ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem
  have hR₁ : LfpReads u₁.mp.base2.acval env₁ D := lfpReads_at_stage1 u h B C u₁ hac₁
  have hPars := blockLfpDatum_pars u h B C
  have hleaf₁ : ∀ mm, mm < D.k → ∀ (ψ' : LevelParam → Nat) (ρ' : Nat → V) (as is : List V),
      SpineFit ρ' (D.params ψ') as → SpineFit (consList as ρ') (D.ids mm ψ') is →
      (as ++ is).foldl SetTheory.app (interp V ρ' (u₁.mp.base2.acval (D.member mm) ψ')) =
        SetTheory.app (D.carrier ψ' (consList as ρ') mm) (tupW (D.u mm ψ') is) := by
    intro mm hmm ψ' ρ' as is hspP hspI
    have hmmSpec : mm < spec.members.length := hmm
    have hgetM : spec.members[mm]? = some (spec.members[mm]) := List.getElem?_eq_getElem hmmSpec
    have hmemEq : D.member mm = (spec.members[mm]).cv.name := by
      unfold LfpDatum.member; dsimp only [D, blockLfpDatum]
      simp [UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, hgetM]
    have hlu := acvalWithList_lookup u.mp.base2.acval (·.cv.name)
      (fun mem => realFormerLeaf B C (memberIdx spec mem)) spec.members hndMem
      (spec.members[mm]) (List.getElem_mem hmmSpec)
    rw [hac₁, hmemEq, hlu, memberIdx_eq hndMem hgetM]
    exact (realFormerLeaf_facts u h B u₁D hacD C hmmSpec ψ').2.2 ρ' as is hspP hspI
  have hMemLps : ∀ mm, mm < D.k → ∀ cv caps, env₁.find? (D.member mm) = some (.indInfo cv caps) →
      cv.levelParams = spec.lps := by
    intro mm hmm cv caps hf
    have hmmSpec : mm < spec.members.length := hmm
    have hgetM : spec.members[mm]? = some (spec.members[mm]) := List.getElem?_eq_getElem hmmSpec
    have hmemEq : D.member mm = (spec.members[mm]).cv.name := by
      unfold LfpDatum.member; dsimp only [D, blockLfpDatum]
      simp [UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, hgetM]
    have hf0 := consInfos_find?_mem env (spec.members.map UniformBlockSpec.memberInfo) hndInfos
      (UniformBlockSpec.memberInfo (spec.members[mm])) (List.mem_map_of_mem (List.getElem_mem hmmSpec))
    rw [hmemEq] at hf
    change env₁.find? (spec.members[mm]).cv.name = _ at hf0
    rw [hf0] at hf
    obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
    exact h.member_lps _ (List.getElem_mem hmmSpec)
  have hDlen : D.names.length = D.k := by simp [D, blockLfpDatum, UniformBlockSpec.memberNames]
  have hStrLit : Ix.Kernel.strLitSupported env₁ = true →
      Ix.Kernel.stringOfListName ∉ (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name ∧
      Ix.Kernel.listNilName ∉ (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name ∧
      Ix.Kernel.listConsName ∉ (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name ∧
      Ix.Kernel.charOfNatName ∉ (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name := by
    intro hs
    simpa [List.map_map, Function.comp_def, memberInfo_name, UniformBlockSpec.memberNames] using
      h.no_str_lit_members hs
  have hcongrDummyReal : ∀ (φ' : LevelParam → Nat) (d : Nat) (e : Expr md),
      uNestOcc spec.memberNames 0 0 e = false →
      denoteMeta u₁.mp.base2.acval env₁ φ' d e = denoteMeta u₁D.mp.base2.acval env₁ φ' d e := by
    intro φ' d e hocc
    have hocc' : uNestOcc ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name) 0 0 e = false := by
      simpa [List.map_map, Function.comp_def, memberInfo_name, UniformBlockSpec.memberNames] using hocc
    have hfrCs : ∀ ci ∈ spec.members.map UniformBlockSpec.memberInfo, env.find? ci.name = none := by
      intro ci hci
      obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hci
      exact h.names_fresh _ (memberInfo_mem_blockInfos hmem)
    have hnpCs : ∀ ci ∈ spec.members.map UniformBlockSpec.memberInfo, ∀ tbl, ci ≠ .projInfo tbl := by
      intro ci hci tbl heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci
      exact nomatch heq
    have hnresCs : ∀ ci ∈ spec.members.map UniformBlockSpec.memberInfo,
        Ix.Kernel.reservedBasisNames.contains ci.name = false := by
      intro ci hci
      obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hci
      exact h.names_notReserved _ (memberInfo_mem_blockInfos hmem)
    have hag : ∀ n, n ∉ (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name →
        u₁.mp.base2.acval n = u₁D.mp.base2.acval n := by
      intro n hn
      have hn' : n ∉ spec.members.map (·.cv.name) := by
        simpa [List.map_map, Function.comp_def, memberInfo_name] using hn
      rw [hac₁, hacD,
        acvalWithList_not_mem u.mp.base2.acval (·.cv.name) (fun mem => realFormerLeaf B C (memberIdx spec mem)) spec.members hn',
        acvalWithList_not_mem u.mp.base2.acval (·.cv.name) (fun mem => dummyFormerLeaf B (memberIdx spec mem)) spec.members hn']
    exact denoteMeta_acval_congr_consInfos (spec.members.map UniformBlockSpec.memberInfo)
      u.mp.base2.wf u.mp.base2.proj_ok hfrCs hndInfos hnpCs hnresCs hStrLit hag φ' d hocc'
  -- Step 1: Extract per-(c, j) witness `vbC` (level-assignment-independent) and per-ψ `(dsC, bodyC)`
  have hPerCJ : ∀ (c j : Nat),
      ∃ (vb : Level) (f : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm) × AnnotTerm),
        (∀ ψ, f (restrictLP spec.lps ψ) = f ψ) ∧
        (∀ (hc : c < spec.members.length) (mem : UniformMemberSpec md), spec.members[c]? = some mem →
          ∀ (hj : j < mem.ctors.length) (ct : UniformCtorSpec md), mem.ctors[j]? = some ct →
            ∀ ψ : LevelParam → Nat,
              let ds := (f ψ).1
              let body := (f ψ).2
              denoteMeta u₁.mp.base2.acval env₁ ψ 0 ct.cv.type = some (mkPisAV ds body) ∧
              ds.length = spec.nP + ct.nF ∧
              (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV ds body)) ∧
              DomsBelow 0 ds ∧
              (∀ d ∈ ds, (d.2.1 = 0 ↔ Level.eval (restrictLP spec.lps ψ) vb = 0)) ∧
              (∀ ρ : Nat → V,
                Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ ↔ Sat V (D.params ψ).reverse ρ) ∧
              (∀ (ρ : Nat → V) (as bs : List V),
                SpineFit ρ (D.params ψ) as →
                (SpineFit (consList as ρ) ((ds.drop spec.nP).map (·.2.2)) bs ↔
                 SpineFit (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))) (D.fields ψ c j) bs)) ∧
              (∀ ρp : Nat → V, Sat V (D.params ψ).reverse ρp →
                FieldsOkB (D.w ψ) ρp ((ds.drop spec.nP).map (·.2.2)) ∧
                FieldsValid ρp ((ds.drop spec.nP).map (·.2.2))) ∧
              (∀ (ρ : Nat → V) (as bs : List V),
                SpineFit ρ (D.params ψ) as →
                SpineFit (consList as ρ) ((ds.drop spec.nP).map (·.2.2)) bs →
                ∃ t : V, t ∈ˢ D.idx ψ (consList as ρ) c ∧
                  D.HFits ψ (consList as ρ) (D.carrier ψ (consList as ρ)) t c j bs ∧
                  interp V (consList bs (consList as ρ)) body =
                    sumSet (D.w ψ)
                      (sumFibre (D.w ψ) (cons t (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                        (rawChains B C ψ c)) ∧
                  (D.w ψ ≠ 0 → Level.eval (restrictLP spec.lps ψ) vb ≠ 0)) ∧
              (∀ canon, uNestCanonCrest spec.memberNames (spec.lps.map .param) spec.nP ct.cv.type = some canon →
                uNestOcc spec.memberNames 0 0 canon = false →
                denoteMeta u₁.mp.base2.acval env₁ ψ (spec.nP + D.k) canon =
                  some (mkPisAV (C.abCur c j ψ)
                    (AnnotTerm.mkAppN (.bvar (ct.nF + (D.k - 1 - c))) (D.resIdx ψ c j))))) := by
    intro c j
    by_cases hc : c < spec.members.length
    · obtain ⟨mem, synM, ss, hmem, hsynM, _, _, hctors⟩ := h.ctors_ok c hc
      by_cases hj : j < mem.ctors.length
      · obtain ⟨ct, sorts, cbs, cbody, cq, tq, xq, _, _, hct, _, hrunC, hstripC, _, hopP, hopTq,
          hsdomC, hopF, _, _, _, _, _, _, hcrest, ⟨canon0, hcanon0, hocc0⟩, _, _, _, _, _⟩ := hctors j hj
        obtain ⟨_, _, _, _, hlb0, hfv0, hannC, hlpsDefC, hresC, _, _, hinfC, hsortC⟩ := hrunC
        obtain ⟨hfvC, hlbC⟩ := (judgeFrames_rulesJ env₁).annot_syntax hannC hfv0 hlb0
        have hlpsC : ct.cv.levelParams = spec.lps :=
          h.ctor_lps (c, j, ct) (mem_flatCtors_iff.mpr ⟨mem, hmem, hct⟩)
        have hlpsDefS : ct.cv.type.allLevelParamsDefined spec.lps = true := by
          rw [← hlpsC]; exact hlpsDefC
        have hwsC : Expr.WScoped 0 ct.cv.type := Expr.WScoped.of_not_hasFvar hfvC
        have hLC : Expr.LeavesBounded ct.cv.type := Expr.LeavesBounded.of_not_hasFvar hfvC
        have hopAll : openPisAtFvars (spec.nP + ct.nF) ct.cv.type 0 = some (cq.1 ++ xq.1, xq.2) :=
          openPisAtFvars_add spec.nP hopP (by simpa only [Nat.zero_add] using hopF)
        obtain ⟨tbC, vbC, hinfB, hsortB, _, hbitsAll⟩ :=
          piBitsJ judgeInv_rulesJ (spec.nP + ct.nF) hopAll hinfC hsortC
        -- Per-ψ reading at `ψ` (then evaluated at `restrictLP spec.lps ψ`)
        have hJ₁ := judgeSound_rulesJ_of u₁.mp
        have hPerψ : ∀ ψ : LevelParam → Nat,
            ∃ ds body,
              denoteMeta u₁.mp.base2.acval env₁ ψ 0 ct.cv.type = some (mkPisAV ds body) ∧
              ds.length = spec.nP + ct.nF ∧
              (∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV ds body)) := by
          intro ψ
          obtain ⟨taC, htaC⟩ := hJ₁.accepted ψ hinfC hwsC hlbC hLC
          obtain ⟨_, _, hok0, _, _⟩ := inferRowJ hJ₁ hinfC hwsC hlbC hLC
            (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvC)) htaC
          have hwdC : ∀ ρ : Nat → V, WellDenotedV V ρ taC := fun ρ => hok0 ρ (Sat_nil V ρ)
          obtain ⟨ds, body, hstAV, _, hlenDs, _⟩ := denoteMeta_openPis (spec.nP + ct.nF) hopAll htaC
          obtain ⟨hmkEq, _⟩ := stripPisAV_eq_mkPis hstAV
          exact ⟨ds, body, hmkEq ▸ htaC, hlenDs, fun ρ => hmkEq ▸ hwdC ρ⟩
        let f : (LevelParam → Nat) → List (Nat × Nat × AnnotTerm) × AnnotTerm :=
          fun ψ =>
            let ψ' := restrictLP spec.lps ψ
            let hEx := hPerψ ψ'
            (Classical.choose hEx, Classical.choose (Classical.choose_spec hEx))
        refine ⟨vbC, f, fun ψ => by
          have hrid : restrictLP spec.lps (restrictLP spec.lps ψ) = restrictLP spec.lps ψ :=
            restrictLP_eq fun p hp => restrictLP_mem ψ hp
          dsimp only [f]
          simp only [hrid], fun hc' mem' hmem' hj' ct' hct' ψ => ?_⟩
        obtain rfl := Option.some.inj (hmem.symm.trans hmem')
        obtain rfl := Option.some.inj (hct.symm.trans hct')
        let ψ' := restrictLP spec.lps ψ
        have hspec := Classical.choose_spec (Classical.choose_spec (hPerψ ψ'))
        let ds := (f ψ).1
        let body := (f ψ).2
        have hdenR : denoteMeta u₁.mp.base2.acval env₁ ψ' 0 ct.cv.type = some (mkPisAV ds body) := hspec.1
        have hden : denoteMeta u₁.mp.base2.acval env₁ ψ 0 ct.cv.type = some (mkPisAV ds body) := by
          rw [← denoteMeta_restrictLP u₁.mp.base2 ψ 0 hlpsDefS]; exact hdenR
        have hlenDs : ds.length = spec.nP + ct.nF := hspec.2.1
        have hwdC : ∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV ds body) := hspec.2.2
        have hbelDs : DomsBelow 0 ds := by
          have hcl : Term.bvarsBelow 0 (mkPisAV ds body).erase :=
            denote_closed u₁.mp.base2.cval_closed hfvC hlbC
              (denoteMeta_erase u₁.mp.base2.acval_erase 0 _ hdenR)
          exact domsBelow_of_mkPisAV_closed hcl
        have hbits : ∀ d ∈ ds, (d.2.1 = 0 ↔ Level.eval ψ' vbC = 0) :=
          stripPisAV_bits (spec.nP + ct.nF) (hbitsAll ψ') hdenR
            (by rw [← hlenDs]; exact stripPisAV_mkPisAV ds body)
        -- Parameter agreement `ds.take spec.nP ↔ D.params ψ`
        have hParIff : ∀ ρ : Nat → V,
            Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ ↔ Sat V (D.params ψ).reverse ρ := by
          obtain ⟨memS, synM', hmemS, hsynM', hdenS, hlenS, _, hwdS, _, hfvS, hlbS, _, hresS⟩ :=
            B.syn_reads c hc ψ'
          obtain rfl := Option.some.inj (hmem.symm.trans hmemS)
          obtain rfl := Option.some.inj (hsynM.symm.trans hsynM')
          have hdenS₁ : denoteMeta u₁.mp.base2.acval env₁ ψ' 0 synM =
              some (mkPisAV (B.abSyn c ψ') (.sort (B.wSort ψ'))) := by
            rw [hac₁]
            exact denoteMeta_consInfos_mono
              (spec.members.map UniformBlockSpec.memberInfo)
              (spec.members.map fun m' => (m'.cv.name, realFormerLeaf B C (memberIdx spec m')))
              (by simp [List.map_map, Function.comp_def, memberInfo_name])
              (fun ci hci => by obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hci; exact h.names_fresh _ (memberInfo_mem_blockInfos hm'))
              hndInfos
              (fun ci hci tbl hh => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci; exact nomatch hh)
              ψ' 0 (constsBound_of_constsResolve _ hresS) hdenS
          have hIffSynM : ∀ ρ : Nat → V,
              Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ ↔
              Sat V (((B.abSyn c ψ').take spec.nP).map (·.2.2)).reverse ρ := by
            intro ρ
            exact (sat_params_iff_of_structDomsJ hJ₁ (ψ := ψ') hfvC hlbC hfvS hlbS hopP hopTq
              hsdomC hdenR hdenS₁ (by omega) (by omega) hwdC hwdS spec.nP (Nat.le_refl _)).1 ρ
          intro ρ
          have hParEq : D.params ψ = Params B ψ' := by
            dsimp only [D, blockLfpDatum]; unfold Params; rw [B.abSyn_restrict]
          rw [hParEq]
          exact (hIffSynM ρ).trans (B.params_agree c hc ψ' ρ).symm
        -- Canonical crest reading at `u₁` (via `denoteMeta_acval_congr_consInfos` + `h.no_str_lit_members`)
        have hCanonRead : ∀ canon,
            uNestCanonCrest spec.memberNames (spec.lps.map .param) spec.nP ct.cv.type = some canon →
            uNestOcc spec.memberNames 0 0 canon = false →
            denoteMeta u₁.mp.base2.acval env₁ ψ (spec.nP + D.k) canon =
              some (mkPisAV (C.abCur c j ψ)
                (AnnotTerm.mkAppN (.bvar (ct.nF + (D.k - 1 - c))) (D.resIdx ψ c j))) := by
          intro canon hcan hocc
          have hcurDen := (C.ctor_data c hc mem hmem j hj ct hct ψ).2.2.2.1
          have hcanEqCur : ExprEqFvarTy canon ct.openedCur := by
            rw [uNestCrest, h.params_len, hcan, Option.map_some, Option.some.injEq] at hcrest
            rw [← hcrest]
            have hsame : ∀ i, i < spec.nP + spec.members.length →
                ∃ ty, uNestKeyMap w.params w.holes i = some (.fvar i ty) := by
              intro i hi
              unfold uNestKeyMap
              rw [h.params_len]
              by_cases hip : i < spec.nP
              · simp only [hip, ↓reduceIte]
                obtain ⟨_, syn0, _, hsyn0, _⟩ := B.syn_reads 0 h.k_pos ψ
                obtain ⟨_, hop0⟩ := h.params_open syn0 hsyn0
                simpa only [Nat.zero_add] using openPisAtFvars_fvar_idx hop0 i hip
              · simp only [hip, ↓reduceIte]
                obtain ⟨_, instM, _, _, hhole⟩ := h.holes_ok (i - spec.nP) (by omega)
                refine ⟨instM, ?_⟩
                simpa [show spec.nP + (i - spec.nP) = i by omega] using hhole
            have hwsCan : Expr.WScoped (spec.nP + spec.members.length) canon := by
              simp only [uNestCanonCrest, Option.map_eq_some_iff] at hcan
              obtain ⟨e0, he0, rfl⟩ := hcan
              have hws0 : Expr.WScoped spec.nP e0 :=
                uInstPisWith_wscoped_real (fun a ha => by
                  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
                  simp only [Expr.WScoped]
                  exact ⟨List.mem_range.mp hk, trivial⟩) (hwsC.mono (Nat.zero_le spec.nP)) he0
              have goW : ∀ (e : Expr md), Expr.WScoped (spec.nP + spec.members.length) e →
                  Expr.WScoped (spec.nP + spec.members.length)
                    (uReplaceApps (uNestCanonSub spec.memberNames (spec.lps.map .param) spec.nP) 0 spec.nP e) := by
                intro e
                induction e with
                | bvar _ | fvar _ _ | sort _ | lit _ => intro h1; exact h1
                | const n us =>
                  intro h1
                  simp only [uReplaceApps]
                  cases hh : uAppHole? (uNestCanonSub spec.memberNames (spec.lps.map .param) spec.nP) 0 spec.nP (.const n us) with
                  | none => exact h1
                  | some r =>
                    simp only [Option.getD_some]
                    simp only [uAppHole?, Option.bind_eq_some_iff] at hh
                    obtain ⟨⟨_, _⟩, _, hsub⟩ := hh
                    simp only [uNestCanonSub] at hsub
                    split at hsub
                    · simp only [Option.map_eq_some_iff] at hsub
                      obtain ⟨mm, hmm, rfl⟩ := hsub
                      have hmmLt := (List.findIdx?_eq_some_iff_getElem.mp hmm).1
                      simp only [UniformBlockSpec.memberNames, List.length_map] at hmmLt
                      simp only [Expr.WScoped]
                      exact ⟨by omega, trivial⟩
                    · exact nomatch hsub
                | app a x iha ihx =>
                  intro h1
                  simp only [uReplaceApps]
                  cases hh : uAppHole? (uNestCanonSub spec.memberNames (spec.lps.map .param) spec.nP) 0 spec.nP (.app a x) with
                  | none =>
                    simp only [Option.getD_none, Expr.WScoped] at h1 ⊢
                    exact ⟨iha h1.1, ihx h1.2⟩
                  | some r =>
                    simp only [Option.getD_some]
                    simp only [uAppHole?, Option.bind_eq_some_iff] at hh
                    obtain ⟨⟨_, _⟩, _, hsub⟩ := hh
                    simp only [uNestCanonSub] at hsub
                    split at hsub
                    · simp only [Option.map_eq_some_iff] at hsub
                      obtain ⟨mm, hmm, rfl⟩ := hsub
                      have hmmLt := (List.findIdx?_eq_some_iff_getElem.mp hmm).1
                      simp only [UniformBlockSpec.memberNames, List.length_map] at hmmLt
                      simp only [Expr.WScoped]
                      exact ⟨by omega, trivial⟩
                    · exact nomatch hsub
                | lam t b _ iht ihb =>
                  intro h1; simp only [uReplaceApps, Expr.WScoped] at h1 ⊢; exact ⟨iht h1.1, ihb h1.2⟩
                | forallE t b _ iht ihb =>
                  intro h1; simp only [uReplaceApps, Expr.WScoped] at h1 ⊢; exact ⟨iht h1.1, ihb h1.2⟩
                | letE t v b _ iht ihv ihb =>
                  intro h1; simp only [uReplaceApps, Expr.WScoped] at h1 ⊢; exact ⟨iht h1.1, ihv h1.2.1, ihb h1.2.2⟩
                | proj _ _ e ihe =>
                  intro h1; simp only [uReplaceApps, Expr.WScoped] at h1 ⊢; exact ihe h1
              exact goW e0 (hws0.mono (Nat.le_add_right _ _))
            exact (uReplaceFVars_exprEqFvarTy_of_sameIdx hsame
              (fun i ty hl => (Ix.Kernel.Expr.WScoped_leaves canon hwsCan (i, ty) hl).1)).symm
          have hlpsCan : canon.allLevelParamsDefined spec.lps = true := by
            have h1 : ∀ (args : List (Expr md)) (e r : Expr md),
                (∀ a ∈ args, ∃ idx ty, a = .fvar idx ty ∧ ty.allLevelParamsDefined spec.lps = true) →
                e.allLevelParamsDefined spec.lps = true →
                uInstPisWith args e = some r → r.allLevelParamsDefined spec.lps = true := by
              intro args
              induction args with
              | nil => intro _ _ _ he hi; cases hi; exact he
              | cons a as ih =>
                intro e r ha he hi
                cases e with
                | forallE dom b _ =>
                  obtain ⟨idx, ty, rfl, hty⟩ := ha a (.head _)
                  simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
                  exact ih _ _ (fun x hx => ha x (.tail _ hx))
                    (Expr.allLevelParamsDefined_instantiate1 hty 0 he.1.2) hi
                | _ => simp [uInstPisWith] at hi
            have h2 : ∀ (e : Expr md), e.allLevelParamsDefined spec.lps = true →
                (uReplaceApps (uNestCanonSub spec.memberNames (spec.lps.map .param) spec.nP) 0 spec.nP e).allLevelParamsDefined spec.lps = true := by
              intro e
              induction e with
              | bvar _ | fvar _ _ | sort _ | lit _ => intro he; exact he
              | const n us =>
                intro he
                simp only [uReplaceApps]
                cases hh : uAppHole? (uNestCanonSub spec.memberNames (spec.lps.map .param) spec.nP) 0 spec.nP (.const n us) with
                | none => exact he
                | some r =>
                  simp only [Option.getD_some]
                  simp only [uAppHole?, Option.bind_eq_some_iff] at hh
                  obtain ⟨⟨_, _⟩, _, hsub⟩ := hh
                  simp only [uNestCanonSub] at hsub
                  split at hsub
                  · simp only [Option.map_eq_some_iff] at hsub
                    obtain ⟨_, _, rfl⟩ := hsub; rfl
                  · exact nomatch hsub
              | app a x iha ihx =>
                intro he
                simp only [uReplaceApps]
                cases hh : uAppHole? (uNestCanonSub spec.memberNames (spec.lps.map .param) spec.nP) 0 spec.nP (.app a x) with
                | none =>
                  simp only [Option.getD_none, Expr.allLevelParamsDefined, Bool.and_eq_true] at he ⊢
                  exact ⟨iha he.1, ihx he.2⟩
                | some r =>
                  simp only [Option.getD_some]
                  simp only [uAppHole?, Option.bind_eq_some_iff] at hh
                  obtain ⟨⟨_, _⟩, _, hsub⟩ := hh
                  simp only [uNestCanonSub] at hsub
                  split at hsub
                  · simp only [Option.map_eq_some_iff] at hsub
                    obtain ⟨_, _, rfl⟩ := hsub; rfl
                  · exact nomatch hsub
              | lam t b _ iht ihb | forallE t b _ iht ihb =>
                intro he; simp only [uReplaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at he ⊢
                exact ⟨⟨iht he.1.1, ihb he.1.2⟩, he.2⟩
              | letE t v b _ iht ihv ihb =>
                intro he; simp only [uReplaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at he ⊢
                exact ⟨⟨iht he.1.1, ihv he.1.2⟩, ihb he.2⟩
              | proj _ _ e ihe => intro he; exact ihe he
            simp only [uNestCanonCrest, Option.map_eq_some_iff] at hcan
            obtain ⟨e0, he0, rfl⟩ := hcan
            exact h2 e0 (h1 _ _ _ (fun a ha => by
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact ⟨k, .sort .zero, rfl, rfl⟩) hlpsDefS he0)
          rw [← denoteMeta_restrictLP u₁.mp.base2 ψ (spec.nP + D.k) hlpsCan,
            hcongrDummyReal ψ' (spec.nP + D.k) canon hocc,
            denoteMeta_eq_of_exprEqFvarTy (spec.nP + D.k) hcanEqCur]
          have hhiEq : spec.posCtx.hi = spec.nP + D.k := by
            simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k,
              UniformBlockSpec.memberNames, UniformBlockSpec.memberNIdxs, D, blockLfpDatum]
          rw [← hhiEq]; exact hcurDen
        -- Apply `uReplaceApps_mkPisAV_fields_and_body_eq` using `canon0`
        have hFieldsAndBody : ∀ (ρ : Nat → V) (as : List V),
            SpineFit ρ (D.params ψ) as →
            (∀ (i : Nat) (vs : List V), i < ct.nF → vs.length = i →
              interp V (consList vs (consList as ρ)) (((ds.drop spec.nP).getD i default).2.2) =
              interp V (consList vs (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                (((C.abCur c j ψ).getD i default).2.2)) ∧
            (∀ (vs : List V), vs.length = ct.nF →
              interp V (consList vs (consList as ρ)) body =
              interp V (consList vs (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                (AnnotTerm.mkAppN (.bvar (ct.nF + (D.k - 1 - c))) (D.resIdx ψ c j))) := by
          intro ρ as hspP
          have hlenAs : as.length = spec.nP := by
            have h1 := hspP.length_eq
            obtain ⟨_, _, _, _, _, hlen0, _⟩ := B.syn_reads 0 h.k_pos ψ
            simpa [D, blockLfpDatum, Params, hlen0] using h1
          simp only [uNestCanonCrest, Option.map_eq_some_iff] at hcanon0
          obtain ⟨e0, he0, rfl⟩ := hcanon0
          have hdenE0 : denoteMeta u₁.mp.base2.acval env₁ ψ spec.nP e0 =
              some (mkPisAV (ds.drop spec.nP) body) := by
            have h1 := denoteMeta_uInstPisWith_phs_real spec.nP 0 hden (by omega)
              (by simpa [uNestPhs] using he0)
            simpa using h1
          have hwsE0 : Expr.WScoped spec.nP e0 :=
            uInstPisWith_wscoped_real (fun a ha => by
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
              simp only [Expr.WScoped]
              exact ⟨List.mem_range.mp hk, trivial⟩) (hwsC.mono (Nat.zero_le spec.nP)) he0
          have hrenE0 : e0.renFV (fun i => if i < spec.nP then i else i + D.k) = e0 :=
            renFV_eq_self_of_wscoped_real (fun i hi => by simp [hi]) hwsE0
          have hstripE0 : ∃ bs' bd', e0.stripPis ct.nF = some (bs', bd') := by
            have hlenPhs : (uNestPhs (md := md) spec.nP).length = spec.nP := by simp [uNestPhs]
            exact uInstPisWith_stripPis_real (by rwa [hlenPhs]) he0
          obtain ⟨bs', bd', hstE0⟩ := hstripE0
          have hdenCan := hCanonRead _ (by simp [uNestCanonCrest, he0]) hocc0
          have habLen : (C.abCur c j ψ).length = ct.nF := (C.ctor_data c hc mem hmem j hj ct hct ψ).1
          have hres := uReplaceApps_mkPisAV_fields_and_body_eq (mp := u₁.mp) (D := D)
            (lps := spec.lps) (nP := spec.nP) (ψ := ψ) (ρ := ρ) (ps := as)
            (Nat.le_refl _) hleaf₁ hPars.1 hPars.2.1 hR₁ hMemLps hDlen hspP hlenAs
            ct.nF 0 hstE0 (by simpa using hwsE0) (by simpa using hdenE0)
            (by rw [Nat.add_zero, hrenE0]; exact hdenCan) (by simp [hlenDs]) habLen
          exact ⟨fun i vs hi hvs => hres.1 i hi vs (by omega), fun vs hvs => hres.2 vs (by omega)⟩
        have hFrameSat : ∀ (ρp : Nat → V), Sat V (D.params ψ).reverse ρp →
            Sat V (Δh B ψ) (D.frame ψ ρp (D.carrier ψ ρp)) := by
          intro ρp hρp
          obtain ⟨_, hIdEq⟩ := extractCompIdxsOk u h B u₁D hacD ψ ρp hρp
          have hX := lfpTuple_mem (D.w ψ) D.N (D.idx ψ ρp) (D.Φ ψ ρp)
          have hFr : D.frame ψ ρp (D.carrier ψ ρp) =
              consList ((List.range spec.members.length).map fun m =>
                holeFam ρp (IdsMem B m ψ) fun vs =>
                  SetTheory.app (D.carrier ψ ρp m) (tupW (uComp spec m ψ) vs)) ρp := by
            unfold LfpDatum.frame LfpDatum.holeVal
            dsimp only [D, blockLfpDatum]
            congr 1; apply List.map_congr_left
            intro m hm; have hmLt := List.mem_range.mp hm
            rw [IdssMem_getD B hmLt ψ, usOf_getD spec hmLt ψ]
          rw [hFr]
          refine sat_Δh_of_inTupleSpace h B hρp (fun m hm => ?_) hIdEq
          have hXm := hX m hm
          dsimp only [LfpDatum.idx, D, blockLfpDatum] at hXm
          rwa [usOf_getD spec hm ψ, IdssMem_getD B hm ψ] at hXm
        have hFieldsEq : ∀ (ρ : Nat → V) (as : List V),
            SpineFit ρ (D.params ψ) as →
            ∀ (i : Nat) (vs : List V), i < ct.nF → vs.length = i →
              SpineFit (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).take i) vs →
              interp V (consList vs (consList as ρ)) (((ds.drop spec.nP).map (·.2.2)).getD i default) =
              interp V (consList vs (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                ((D.fields ψ c j).getD i default) := by
          intro ρ as hspP
          have hρp : Sat V (D.params ψ).reverse (consList as ρ) := by
            simpa using sat_consList_of_spineFit (Sat_nil V ρ) hspP
          have hSatΔ := hFrameSat _ hρp
          have hFeqOn := (C.ctor_data c hc mem hmem j hj ct hct ψ).2.2.2.2.2.1
          have habLen : (C.abCur c j ψ).length = ct.nF := (C.ctor_data c hc mem hmem j hj ct hct ψ).1
          have hnfLen : (C.fields c j ψ).length = ct.nF := (C.ctor_data c hc mem hmem j hj ct hct ψ).2.1
          have hstep1 := (hFieldsAndBody ρ as hspP).1
          have go : ∀ (k : Nat), k ≤ ct.nF →
              (∀ (vs : List V), SpineFit (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).take k) vs →
                SpineFit (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ)))
                  (((C.abCur c j ψ).map (·.2.2)).take k) vs) ∧
              (∀ (i : Nat) (vs : List V), i < k → vs.length = i →
                SpineFit (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).take i) vs →
                interp V (consList vs (consList as ρ)) (((ds.drop spec.nP).map (·.2.2)).getD i default) =
                interp V (consList vs (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                  ((D.fields ψ c j).getD i default)) := by
            intro k
            induction k with
            | zero =>
              intro _
              exact ⟨fun vs hsp => by cases vs with | nil => trivial | cons _ _ => exact hsp.elim,
                fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
            | succ k ih =>
              intro hk
              obtain ⟨hihSp, hihEq⟩ := ih (by omega)
              have hkEq : ∀ (vs : List V), vs.length = k →
                  SpineFit (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).take k) vs →
                  interp V (consList vs (consList as ρ)) (((ds.drop spec.nP).map (·.2.2)).getD k default) =
                  interp V (consList vs (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                    ((D.fields ψ c j).getD k default) := by
                intro vs hvs hspK
                have hspCur := hihSp vs hspK
                have h1 := hstep1 k vs (by omega) hvs
                have hgetD1 : ((ds.drop spec.nP).map (·.2.2)).getD k default = ((ds.drop spec.nP).getD k default).2.2 := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop,
                    List.getElem?_eq_getElem (by omega : spec.nP + k < ds.length)]
                have hgetD2 : ((C.abCur c j ψ).map (·.2.2)).getD k default = ((C.abCur c j ψ).getD k default).2.2 := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem (by omega : k < (C.abCur c j ψ).length)]
                have hfeqK := FieldsEqOn.getD_eq hFeqOn hSatΔ k vs (by simp [habLen]; omega) hspCur
                rw [hgetD1, h1, ← hgetD2]
                exact hfeqK
              refine ⟨fun vs hsp => ?_, fun i vs hi hvs hspI => ?_⟩
              · refine (spineFit_congr_eq (by simp [hlenDs, habLen]) fun i us hi hus hspU => ?_).mp hsp
                have hiLt : i < k + 1 := by simp [hlenDs] at hi; omega
                have htake1 : (((ds.drop spec.nP).map (·.2.2)).take (k + 1)).getD i default =
                    ((ds.drop spec.nP).getD i default).2.2 := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiLt, List.getElem?_map,
                    List.getElem?_drop, List.getElem?_eq_getElem (by omega : spec.nP + i < ds.length)]
                have htake2 : (((C.abCur c j ψ).map (·.2.2)).take (k + 1)).getD i default =
                    ((C.abCur c j ψ).getD i default).2.2 := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiLt, List.getElem?_map,
                    List.getElem?_eq_getElem (by omega : i < (C.abCur c j ψ).length)]
                rw [htake1, htake2]
                exact hstep1 i us (by omega) hus
              · by_cases hik : i < k
                · exact hihEq i vs hik hvs hspI
                · obtain rfl : i = k := by omega
                  exact hkEq vs hvs hspI
          exact (go ct.nF (Nat.le_refl _)).2
        have hSpIff : ∀ (ρ : Nat → V) (as bs : List V),
            SpineFit ρ (D.params ψ) as →
            (SpineFit (consList as ρ) ((ds.drop spec.nP).map (·.2.2)) bs ↔
             SpineFit (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))) (D.fields ψ c j) bs) := by
          intro ρ as bs hspP
          have hnfLen : (C.fields c j ψ).length = ct.nF := (C.ctor_data c hc mem hmem j hj ct hct ψ).2.1
          exact spineFit_congr_eq (by simp [D, blockLfpDatum, hlenDs, hnfLen])
            (fun i vs hi hvs hspI => hFieldsEq ρ as hspP i vs (by simp [hlenDs] at hi; omega) hvs hspI)
        have hFdsOk : ∀ ρp : Nat → V, Sat V (D.params ψ).reverse ρp →
            FieldsOkB (D.w ψ) ρp ((ds.drop spec.nP).map (·.2.2)) ∧
            FieldsValid ρp ((ds.drop spec.nP).map (·.2.2)) := by
          intro ρp hρp
          have hspP := spineFit_frameIdx_of_sat hρp
          have hcons : consList (Semantics.frameIdx (D.params ψ).length ρp) (shiftE (D.params ψ).length 0 ρp) = ρp :=
            consList_frameIdx _ _
          have hnfLen : (C.fields c j ψ).length = ct.nF := (C.ctor_data c hc mem hmem j hj ct hct ψ).2.1
          have hraw := (rawChain_ok_and_stepChain_eq u h B u₁D hacD C hρp).1
            (D.carrier ψ ρp) (lfpTuple_mem _ _ _ _) c hc j (by
              have hgetM : spec.members.getD c default = mem := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
              dsimp only [D, blockLfpDatum]; rw [hgetM]; exact hj)
          have hspPds : SpineFit (shiftE (D.params ψ).length 0 ρp) ((ds.take spec.nP).map (·.2.2))
              (Semantics.frameIdx (D.params ψ).length ρp) := by
            refine spineFit_of_sat_imp ?_ (fun σ hσ => (hParIff σ).mpr hσ) hspP
            obtain ⟨_, _, _, _, _, hlen0, _⟩ := B.syn_reads 0 h.k_pos ψ
            simp [D, blockLfpDatum, Params, hlen0, hlenDs]
          refine fieldsOkB_of_wd_and_eq (by simp [blockLfpDatum, hlenDs, hnfLen]) (fun i vs hi hvs hspI => ?_) hraw.1
          have hiLt : i < ct.nF := by simp [hlenDs] at hi; omega
          have hgetM : ((ds.drop spec.nP).map (·.2.2)).getD i default = ((ds.drop spec.nP).getD i default).2.2 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop,
              List.getElem?_eq_getElem (by omega : spec.nP + i < ds.length)]
          have hwdI : WellDenotedV V (consList vs ρp) (((ds.drop spec.nP).map (·.2.2)).getD i default) := by
            rw [hgetM, ← hcons]
            exact wdV_of_mkPisAV_drop (pds := ds.take spec.nP) (fds := ds.drop spec.nP)
              (by rw [List.take_append_drop]; exact hwdC _) hspPds i vs
              (by simp [hlenDs]; omega) hvs (by rw [hcons]; exact hspI)
          have heqI := hFieldsEq (shiftE (D.params ψ).length 0 ρp) (Semantics.frameIdx (D.params ψ).length ρp)
            hspP i vs hiLt hvs (by rw [hcons]; exact hspI)
          rw [hcons] at heqI
          exact ⟨hwdI, heqI⟩
        have hBodyAt : ∀ (ρ : Nat → V) (as bs : List V),
            SpineFit ρ (D.params ψ) as →
            SpineFit (consList as ρ) ((ds.drop spec.nP).map (·.2.2)) bs →
            ∃ t : V, t ∈ˢ D.idx ψ (consList as ρ) c ∧
              D.HFits ψ (consList as ρ) (D.carrier ψ (consList as ρ)) t c j bs ∧
              interp V (consList bs (consList as ρ)) body =
                sumSet (D.w ψ)
                  (sumFibre (D.w ψ) (cons t (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
                    (rawChains B C ψ c)) ∧
              (D.w ψ ≠ 0 → Level.eval ψ' vbC ≠ 0) := by
          intro ρ as bs hspP hspF
          let ρp := consList as ρ
          have hρp : Sat V (D.params ψ).reverse ρp := by
            simpa using sat_consList_of_spineFit (Sat_nil V ρ) hspP
          have hspD : SpineFit (D.frame ψ ρp (D.carrier ψ ρp)) (D.fields ψ c j) bs :=
            (hSpIff ρ as bs hspP).mp hspF
          have hgetM : spec.members.getD c default = mem := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
          have hjD : j < D.nctors c := by dsimp only [D, blockLfpDatum]; rw [hgetM]; exact hj
          have hresFit := blockLfpDatum_resIdxFit u h B u₁D hacD C ψ ρp hρp c hc j hjD bs hspD
          let resVals := (D.resIdx ψ c j).map (interp V (consList bs (D.frame ψ ρp (D.carrier ψ ρp))))
          let t : V := tupW (D.u c ψ) resVals
          have htMem : t ∈ˢ D.idx ψ ρp c := tupW_mem hresFit
          have huPos : D.u c ψ ≠ 0 := by
            dsimp only [D, blockLfpDatum]; rw [usOf_getD spec hc ψ]; exact uComp_pos spec c ψ
          have hresLen : (D.resIdx ψ c j).length = (D.ids c ψ).length := by
            have := hresFit.length_eq; simpa [resVals] using this
          have hHFits : D.HFits ψ ρp (D.carrier ψ ρp) t c j bs := by
            refine ⟨hjD, hspD, fun l hl => ?_⟩
            have hlRes : l < (D.resIdx ψ c j).length := by omega
            refine ⟨(D.resIdx ψ c j)[l], List.getElem?_eq_getElem hlRes, ?_⟩
            show interp V (consList bs (D.frame ψ ρp (D.carrier ψ ρp))) (D.resIdx ψ c j)[l] =
              projS l (tupW (D.u c ψ) resVals)
            rw [tupW_pos huPos, projS_mkTower l resVals (by simp [resVals]; omega)]
            simp [resVals]
          have hbsLen : bs.length = ct.nF := by simpa [hlenDs] using hspF.length_eq
          have hbodyEq1 : interp V (consList bs ρp) body =
              interp V (consList bs (D.frame ψ ρp (D.carrier ψ ρp)))
                (AnnotTerm.mkAppN (.bvar (ct.nF + (D.k - 1 - c))) (D.resIdx ψ c j)) :=
            (hFieldsAndBody ρ as hspP).2 bs hbsLen
          have hbodyEq2 : interp V (consList bs (D.frame ψ ρp (D.carrier ψ ρp)))
              (AnnotTerm.mkAppN (.bvar (ct.nF + (D.k - 1 - c))) (D.resIdx ψ c j)) =
              SetTheory.app (D.carrier ψ ρp c) t := by
            rw [interp_mkAppN_foldl, interp_bvar,
              consList_get_ge bs (D.frame ψ ρp (D.carrier ψ ρp)) (ct.nF + (D.k - 1 - c)) (by omega)]
            have hpos : ct.nF + (D.k - 1 - c) - bs.length = D.k - 1 - c := by omega
            rw [hpos]
            unfold LfpDatum.frame
            rw [consList_range_map_get _ ρp D.k c hc]
            exact LfpDatum.holeVal_app hresFit
          have hbodyEq : interp V (consList bs ρp) body =
              sumSet (D.w ψ) (sumFibre (D.w ψ) (cons t (D.frame ψ ρp (D.carrier ψ ρp))) (rawChains B C ψ c)) := by
            rw [hbodyEq1, hbodyEq2, ← blockLfpDatum_carrier_eq u h B u₁D hacD C hρp hc]
            exact app_lamR_pos (Nat.succ_ne_zero (B.wSort ψ)) htMem
          have hvbNe : D.w ψ ≠ 0 → Level.eval ψ' vbC ≠ 0 := by
            intro hwNe hv0
            have hO := opened_of_peel hopAll hfvC hlbC hdenR hlenDs hwdC
            have hspPds : SpineFit ρ ((ds.take spec.nP).map (·.2.2)) as := by
              refine spineFit_of_sat_imp ?_ (fun σ hσ => (hParIff σ).mpr hσ) hspP
              obtain ⟨_, _, _, _, _, hlen0, _⟩ := B.syn_reads 0 h.k_pos ψ
              simp [D, blockLfpDatum, Params, hlen0, hlenDs]
            have hSatAll : Sat V (ds.map (·.2.2)).reverse (consList bs ρp) := by
              have hspAll : SpineFit ρ (ds.map (·.2.2)) (as ++ bs) := by
                have hsp' := hspPds.append hspF
                rwa [← List.map_append, List.take_append_drop] at hsp'
              have h1 := sat_consList_of_spineFit (Sat_nil V ρ) hspAll
              simpa [consList_append, ρp] using h1
            have hMemU := (sortRowJ (sortClaim_rulesJ_of u₁.mp ψ')
              (by rwa [Nat.zero_add] at hinfB) (by rwa [Nat.zero_add] at hsortB)
              hO.bodyScoped.1 hO.bodyScoped.2.1 hO.bodyScoped.2.2.1
              (by simpa using hO.ctx (Nat.le_refl _) hO.bodyScoped.1 hO.bodyScoped.2.2.2)
              hO.body (consList bs ρp) hSatAll).2
            rw [hv0, univ_zero] at hMemU
            have hinjMem : D.inj ψ c j bs ∈ˢ interp V (consList bs ρp) body := by
              rw [hbodyEq1, hbodyEq2, ← blockLfpDatum_carrier_eq u h B u₁D hacD C hρp hc]
              exact (blockLfpDatum_fibre u h B u₁D hacD C ψ ρp hρp _ (lfpTuple_mem _ _ _ _) c hc t htMem _).mpr
                ⟨j, bs, hHFits, rfl⟩
            have hEqPt : D.inj ψ c j bs = pt :=
              mem_unitSet (mem_univZero.mp hMemU _ hinjMem)
            have hNePt : D.inj ψ c j bs ≠ pt := by
              dsimp only [D, blockLfpDatum] at hwNe ⊢
              rw [injW_pos hwNe]; unfold inj spair
              exact (pt_ne_kpair (vnat j) _).symm
            exact hNePt hEqPt
          exact ⟨t, htMem, hHFits, hbodyEq, hvbNe⟩
        exact ⟨hden, hlenDs, hwdC, hbelDs, hbits, hParIff, hSpIff, hFdsOk, hBodyAt, hCanonRead⟩
      · exact ⟨.zero, fun _ => ([], default), fun _ => rfl, fun _ _ hmem' hj' => by
          obtain rfl := Option.some.inj (hmem.symm.trans hmem'); exact absurd hj' hj⟩
    · exact ⟨.zero, fun _ => ([], default), fun _ => rfl, fun hc' => absurd hc' hc⟩
  refine ⟨{
    dsC := fun c j ψ => (Classical.choose (Classical.choose_spec (hPerCJ c j)) ψ).1
    bodyC := fun c j ψ => (Classical.choose (Classical.choose_spec (hPerCJ c j)) ψ).2
    vbC := fun c j => Classical.choose (hPerCJ c j)
    dsC_restrict := fun c j ψ => congrArg Prod.fst ((Classical.choose_spec (Classical.choose_spec (hPerCJ c j))).1 ψ)
    bodyC_restrict := fun c j ψ => congrArg Prod.snd ((Classical.choose_spec (Classical.choose_spec (hPerCJ c j))).1 ψ)
    ctor_real := fun c hc mem hmem j hj ct hct ψ =>
      (Classical.choose_spec (Classical.choose_spec (hPerCJ c j))).2 hc mem hmem hj ct hct ψ }⟩

end RealStage1AndCtorBridge

/-! ## Section 6: Real Stage 2 (`u₂Raw`), `LfpDatum` registration, and `stageUniformFormersCtors_checked` -/

section RealStage2AndRegistration

variable {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}

private theorem mkLamsC_zero_interp (ds : List (Nat × Nat × AnnotTerm)) (b : AnnotTerm) (ρ : Nat → V)
    (hb : ∀ σ, interp V σ b = pt) :
    interp V ρ (mkLamsC 0 ds b) = pt := by
  cases ds with
  | nil => exact hb ρ
  | cons d ds => exact mkLamsAV_zero_head d.2.2 _ b ρ

private theorem foldl_app_pt : ∀ (xs : List V), xs.foldl SetTheory.app (pt : V) = pt
  | [] => rfl
  | _ :: xs => by simp only [List.foldl_cons, app_pt]; exact foldl_app_pt xs

private theorem mkPreS_of_mkPisAV_wd {w j : Nat} {Fs : List AnnotTerm} {Fss : List (List AnnotTerm)}
    {bodyC : AnnotTerm} {fds : List (Nat × Nat × AnnotTerm)} :
    ∀ {pds : List (Nat × Nat × AnnotTerm)} {ρ : Nat → V},
      WellDenoted V ρ (mkPisAV (pds ++ fds) bodyC) →
      (∀ as : List V, SpineFit ρ (pds.map (·.2.2)) as →
        SumFieldsOkB w (consList as ρ) Fss ∧ Fss[j]? = some (Fs ++ [idxEqAV []]) ∧
        ∀ bs, SpineFit (consList as ρ) Fs bs →
          ∃ f : Nat → V, interp V (consList bs (consList as ρ)) bodyC = sumSet w f ∧
            (if w = 0 then (pt : V) else mkTower (bs ++ [pt])) ∈ˢ f j) →
      MkPreS w j ρ Fs Fss bodyC pds
  | [], ρ, _, hbase => by simpa [MkPreS, consList] using hbase [] trivial
  | _ :: _, ρ, hwd, hbase => by
    rw [List.cons_append, mkPisAV, WellDenoted_pi] at hwd
    refine ⟨hwd.1, fun a ha => mkPreS_of_mkPisAV_wd (hwd.2 a ha) fun as hsp => ?_⟩
    have h1 := hbase (a :: as) ⟨ha, hsp⟩
    simpa [consList] using h1

private theorem domsBelow_drop_fields {ds : List (Nat × Nat × AnnotTerm)} {n k : Nat}
    (hd : DomsBelow k ds) (hle : n ≤ ds.length) :
    FieldsBelow (k + n) ((ds.drop n).map (·.2.2)) := by
  have aux : ∀ {xs ys : List (Nat × Nat × AnnotTerm)} {m : Nat},
      DomsBelow m (xs ++ ys) → DomsBelow (m + xs.length) ys := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simpa using h
    | cons _ xs ih =>
      intro ys m h
      simpa [show m + (xs.length + 1) = m + 1 + xs.length by omega] using ih h.2
  have toFB : ∀ {xs : List (Nat × Nat × AnnotTerm)} {m : Nat},
      DomsBelow m xs → FieldsBelow m (xs.map (·.2.2)) := by
    intro xs
    induction xs with
    | nil => intro _ _; trivial
    | cons _ xs ih => intro m h; exact ⟨h.1, ih h.2⟩
  have hsplit : ds = ds.take n ++ ds.drop n := (List.take_append_drop n ds).symm
  have htakeLen : (ds.take n).length = n := List.length_take_of_le hle
  have h1 := aux (hsplit ▸ hd)
  rw [htakeLen] at h1
  exact toFB h1

/-- Constructor `(c, j)`'s real Stage-2 leaf: uses `sumMkAV` when both `D.w ψ ≠ 0` and
`vbC ≠ 0`, and `mkLamsC _ ds .prf` in the Prop / empty-domain cases. -/
private noncomputable def realCtorLeaf {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {B : FormerBundle u spec w}
    {u₁D : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    {C : CtorBundle B u₁D}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (R : CtorReadReal B C u₁) (c j : Nat) (ψ : LevelParam → Nat) : AnnotTerm :=
  let ψ' := restrictLP spec.lps ψ
  let wC := B.wSort ψ'
  let vC := Level.eval ψ' (R.vbC c j)
  let ds := R.dsC c j ψ'
  let Fs := (ds.drop spec.nP).map (·.2.2)
  if wC = 0 then
    mkLamsC vC ds .prf
  else if vC = 0 then
    mkLamsC 0 ds .prf
  else
    sumMkAV wC j ds Fs (List.replicate (j + 1) (Fs ++ [idxEqAV []]))

private theorem realCtorLeaf_params {env : Env md} {u : EnvModelU V μ env}
    {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    {B : FormerBundle u spec w}
    {u₁D : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    {C : CtorBundle B u₁D}
    {u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse}
    (R : CtorReadReal B C u₁) (c j : Nat) {ψ₁ ψ₂ : LevelParam → Nat}
    (hψ : ∀ p ∈ spec.lps, ψ₁ p = ψ₂ p) :
    realCtorLeaf R c j ψ₁ = realCtorLeaf R c j ψ₂ := by
  unfold realCtorLeaf
  rw [restrictLP_eq hψ]

private theorem realCtorLeaf_facts {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁D : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hacD : u₁D.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁D)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (R : CtorReadReal B C u₁)
    {c j : Nat} (hc : c < spec.members.length) {mem : UniformMemberSpec md}
    (hmem : spec.members[c]? = some mem) (hj : j < mem.ctors.length) {ct : UniformCtorSpec md}
    (hct : mem.ctors[j]? = some ct) (ψ : LevelParam → Nat) :
    let D := blockLfpDatum B C
    Term.Closed (realCtorLeaf R c j ψ).erase ∧
    (∀ ρ : Nat → V, WellDenotedV V ρ (realCtorLeaf R c j ψ)) ∧
    (∀ ρ : Nat → V,
      interp V ρ (realCtorLeaf R c j ψ) ∈ˢ interp V ρ (mkPisAV (R.dsC c j ψ) (R.bodyC c j ψ))) ∧
    (∀ (ρ : Nat → V) (as fs : List V) (t : V),
      SpineFit ρ (D.params ψ) as → t ∈ˢ D.idx ψ (consList as ρ) c →
      D.HFits ψ (consList as ρ) (D.carrier ψ (consList as ρ)) t c j fs →
      (as ++ fs).foldl SetTheory.app (interp V ρ (realCtorLeaf R c j ψ)) = D.inj ψ c j fs) := by
  intro D
  let ψ' := restrictLP spec.lps ψ
  have hwEq : B.wSort ψ' = D.w ψ := (blockLfpDatum_restrict B C ψ).1
  have hdsEq : R.dsC c j ψ' = R.dsC c j ψ := R.dsC_restrict c j ψ
  obtain ⟨_, hlenDs, hwdC, hbelDs, hbits, hParIff, hSpIff, hFdsOk, hBodyAt, _⟩ :=
    R.ctor_real c hc mem hmem j hj ct hct ψ
  let ds := R.dsC c j ψ
  let body := R.bodyC c j ψ
  let pds := ds.take spec.nP
  let fds := ds.drop spec.nP
  let Fs := fds.map (·.2.2)
  let Fss := List.replicate (j + 1) (Fs ++ [idxEqAV []])
  let vC := Level.eval ψ' (R.vbC c j)
  have hlenDs' : ds.length = spec.nP + ct.nF := hlenDs
  have hsplitDs : ds = pds ++ fds := (List.take_append_drop spec.nP ds).symm
  have hlenPds : pds.length = spec.nP := List.length_take_of_le (by omega)
  have hlenFds : fds.length = ct.nF := by simp [fds, hlenDs']
  have hlenPar : (D.params ψ).length = spec.nP := by
    obtain ⟨_, _, _, _, _, hlen0, _⟩ := B.syn_reads 0 h.k_pos ψ
    simp [D, blockLfpDatum, Params, hlen0]
  have hleafDef : realCtorLeaf R c j ψ =
      if D.w ψ = 0 then mkLamsC vC ds .prf
      else if vC = 0 then mkLamsC 0 ds .prf
      else sumMkAV (D.w ψ) j ds Fs Fss := by
    dsimp only [realCtorLeaf]
    rw [hwEq, hdsEq]
  have hParSpIff : ∀ (ρ : Nat → V) (as : List V),
      SpineFit ρ (pds.map (·.2.2)) as ↔ SpineFit ρ (D.params ψ) as := fun ρ as =>
    ⟨spineFit_of_sat_imp (by simp [hlenPds, hlenPar]) (fun σ hσ => (hParIff σ).mp hσ),
     spineFit_of_sat_imp (by simp [hlenPds, hlenPar]) (fun σ hσ => (hParIff σ).mpr hσ)⟩
  by_cases hw0 : D.w ψ = 0
  · rw [hleafDef]; simp only [hw0, ↓reduceIte]
    have hz : ∀ d ∈ ds, (vC = 0 ↔ d.2.1 = 0) := fun d hd => (hbits d hd).symm
    have hok : ∀ ρ : Nat → V, UnderTowerOk vC ρ .prf body ds := fun ρ =>
      underTowerOk_of_mkPisAV_wd (m := vC) (hwdC ρ).1 fun vs hsp => by
        have hlenVs : vs.length = spec.nP + ct.nF := by simpa [hlenDs'] using hsp.length_eq
        have htakeLen : (vs.take spec.nP).length = (pds.map (·.2.2)).length := by simp [hlenVs, hlenPds]
        have hspSplit : SpineFit ρ (pds.map (·.2.2) ++ Fs) (vs.take spec.nP ++ vs.drop spec.nP) := by
          rw [← List.map_append, ← hsplitDs, List.take_append_drop]; exact hsp
        have hspA : SpineFit ρ (D.params ψ) (vs.take spec.nP) :=
          (hParSpIff ρ _).mp (spineFit_split htakeLen hspSplit).1
        have hspB : SpineFit (consList (vs.take spec.nP) ρ) Fs (vs.drop spec.nP) :=
          (spineFit_split htakeLen hspSplit).2
        obtain ⟨t, htMem, hHF, hbodyEq, _⟩ := hBodyAt ρ (vs.take spec.nP) (vs.drop spec.nP) hspA hspB
        have hconsVs : consList vs ρ = consList (vs.drop spec.nP) (consList (vs.take spec.nP) ρ) := by
          rw [← consList_append, List.take_append_drop]
        rw [hconsVs, hbodyEq, hw0]
        refine ⟨trivial, ?_, fun _ => sumSet_zero_mem_univZero _⟩
        have hρp : Sat V (D.params ψ).reverse (consList (vs.take spec.nP) ρ) := by
          simpa using sat_consList_of_spineFit (Sat_nil V ρ) hspA
        have hmemPhi := (blockLfpDatum_fibre u h B u₁D hacD C ψ _ hρp _ (lfpTuple_mem _ _ _ _) c hc t htMem _).mpr
          ⟨j, vs.drop spec.nP, hHF, rfl⟩
        have hApp : SetTheory.app (D.Φ ψ (consList (vs.take spec.nP) ρ) (D.carrier ψ (consList (vs.take spec.nP) ρ)) c) t =
            sumSet 0 (sumFibre 0 (cons t (D.frame ψ (consList (vs.take spec.nP) ρ) (D.carrier ψ (consList (vs.take spec.nP) ρ)))) (rawChains B C ψ c)) := by
          have hwB : B.wSort ψ = 0 := hw0
          dsimp only [D, blockLfpDatum] at htMem ⊢
          rw [hwB]
          exact app_lamR_pos (v := 0 + 1) (Nat.succ_ne_zero 0) htMem
        change D.inj ψ c j (vs.drop spec.nP) ∈ˢ
          SetTheory.app (D.Φ ψ (consList (vs.take spec.nP) ρ) (D.carrier ψ (consList (vs.take spec.nP) ρ)) c) t at hmemPhi
        rw [hApp] at hmemPhi
        have hinj0 : D.inj ψ c j (vs.drop spec.nP) = pt := blockLfpDatum_mkZero B C ψ hw0 c j _
        rwa [hinj0] at hmemPhi
    have hval : ∀ ρ : Nat → V, UnderTowerValid ρ .prf ds := fun ρ =>
      underTowerValid_of_mkPisAV_wd (hwdC ρ).2 (fun _ _ => trivial)
    refine ⟨mkLamsC_below hbelDs trivial,
      fun ρ => ⟨mkLamsC_wellDenoted hz (hok ρ), mkLamsC_validV (hval ρ)⟩,
      fun ρ => mkLamsC_mem hz (hok ρ), fun ρ as fs _ hspP _ hHF => ?_⟩
    rw [blockLfpDatum_mkZero B C ψ hw0 c j fs]
    by_cases hv0 : vC = 0
    · rw [hv0, mkLamsC_zero_interp ds .prf ρ (fun _ => rfl), foldl_app_pt]
    · have hspA : SpineFit ρ (pds.map (·.2.2)) as := (hParSpIff ρ as).mpr hspP
      have hspB : SpineFit (consList as ρ) Fs fs := (hSpIff ρ as fs hspP).mpr hHF.2.1
      have hspAll : SpineFit ρ ((ds.map fun d => (vC, d.2.2)).map (·.2)) (as ++ fs) := by
        have h1 : (ds.map fun d => (vC, d.2.2)).map (·.2) = pds.map (·.2.2) ++ Fs := by
          rw [List.map_map, Function.comp_def, hsplitDs, List.map_append]
        rw [h1]; exact hspA.append hspB
      rw [mkLamsC, mkLamsAV_fold (fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hv0) hspAll]
      rfl
  · by_cases hv0 : vC = 0
    · rw [hleafDef]; simp only [hw0, hv0, ↓reduceIte]
      have hz : ∀ d ∈ ds, (0 = 0 ↔ d.2.1 = 0) := fun d hd =>
        ⟨fun _ => (hbits d hd).mpr hv0, fun _ => rfl⟩
      have hnoFit : ∀ (ρ : Nat → V) (vs : List V), SpineFit ρ (ds.map (·.2.2)) vs → False := by
        intro ρ vs hsp
        have hlenVs : vs.length = spec.nP + ct.nF := by simpa [hlenDs'] using hsp.length_eq
        have htakeLen : (vs.take spec.nP).length = (pds.map (·.2.2)).length := by simp [hlenVs, hlenPds]
        have hspSplit : SpineFit ρ (pds.map (·.2.2) ++ Fs) (vs.take spec.nP ++ vs.drop spec.nP) := by
          rw [← List.map_append, ← hsplitDs, List.take_append_drop]; exact hsp
        have hspA : SpineFit ρ (D.params ψ) (vs.take spec.nP) :=
          (hParSpIff ρ _).mp (spineFit_split htakeLen hspSplit).1
        have hspB : SpineFit (consList (vs.take spec.nP) ρ) Fs (vs.drop spec.nP) :=
          (spineFit_split htakeLen hspSplit).2
        obtain ⟨_, _, _, _, hne⟩ := hBodyAt ρ (vs.take spec.nP) (vs.drop spec.nP) hspA hspB
        exact hne hw0 hv0
      have hok : ∀ ρ : Nat → V, UnderTowerOk 0 ρ .prf body ds := fun ρ =>
        underTowerOk_of_mkPisAV_wd (m := 0) (hwdC ρ).1 (fun vs hsp => False.elim (hnoFit ρ vs hsp))
      have hval : ∀ ρ : Nat → V, UnderTowerValid ρ .prf ds := fun ρ =>
        underTowerValid_of_mkPisAV_wd (hwdC ρ).2 (fun _ _ => trivial)
      refine ⟨mkLamsC_below hbelDs trivial,
        fun ρ => ⟨mkLamsC_wellDenoted hz (hok ρ), mkLamsC_validV (hval ρ)⟩,
        fun ρ => mkLamsC_mem hz (hok ρ), fun ρ as fs _ hspP _ hHF => ?_⟩
      exfalso
      have hspA : SpineFit ρ (pds.map (·.2.2)) as := (hParSpIff ρ as).mpr hspP
      have hspB : SpineFit (consList as ρ) Fs fs := (hSpIff ρ as fs hspP).mpr hHF.2.1
      have hspAll : SpineFit ρ (ds.map (·.2.2)) (as ++ fs) := by
        rw [hsplitDs, List.map_append]; exact hspA.append hspB
      exact hnoFit ρ (as ++ fs) hspAll
    · rw [hleafDef]; simp only [hw0, hv0, ↓reduceIte]
      have hz : ∀ d ∈ pds ++ fds, (D.w ψ = 0 ↔ d.2.1 = 0) := fun d hd => by
        rw [← hsplitDs] at hd
        exact ⟨fun h0 => absurd h0 hw0, fun h0 => absurd ((hbits d hd).mp h0) hv0⟩
      have hFsBel : FieldsBelow (0 + spec.nP) Fs := domsBelow_drop_fields hbelDs (by omega)
      have hFssBel : ∀ Fs' ∈ Fss, FieldsBelow (0 + spec.nP) Fs' := by
        intro Fs' hFs'
        obtain rfl := List.eq_of_mem_replicate hFs'
        exact FieldsBelow_append_idxEq hFsBel (fun _ h0 => nomatch h0)
      have hClosed : Term.Closed (sumMkAV (D.w ψ) j ds Fs Fss).erase :=
        sumMkAV_below hbelDs hFsBel hFssBel (by simp [Fs, hlenFds, hlenDs'])
      have hFssGet : Fss[j]? = some (Fs ++ [idxEqAV []]) := by
        simp [Fss]
      have hPre : ∀ ρ : Nat → V, MkPreS (D.w ψ) j ρ Fs Fss body pds := fun ρ =>
        mkPreS_of_mkPisAV_wd (by rw [← hsplitDs]; exact (hwdC ρ).1) fun as hspA => by
          have hspP : SpineFit ρ (D.params ψ) as := (hParSpIff ρ as).mp hspA
          have hρp : Sat V (D.params ψ).reverse (consList as ρ) := by
            simpa using sat_consList_of_spineFit (Sat_nil V ρ) hspP
          have hOkF := (hFdsOk _ hρp).1
          refine ⟨fun Fs' hFs' => by
              obtain rfl := List.eq_of_mem_replicate hFs'
              exact FieldsOkB_append_idxEq hOkF (fun _ _ _ h0 => nomatch h0),
            hFssGet, fun bs hspB => ?_⟩
          obtain ⟨t, htMem, hHF, hbodyEq, _⟩ := hBodyAt ρ as bs hspP hspB
          refine ⟨sumFibre (D.w ψ) (cons t (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
              (rawChains B C ψ c), hbodyEq, ?_⟩
          have hgetM : spec.members.getD c default = mem := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
          have hgetRC : (rawChains B C ψ c)[j]? = some (rawChain B C ψ c j) := by
            unfold rawChains
            rw [List.getElem?_map, List.getElem?_range (by rw [hgetM]; exact hj)]; rfl
          rw [sumFibre_of_getElem? hgetRC]
          have hsh0 : shiftE 1 0 (cons t (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ)))) =
              D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ)) := by
            rw [show (1 : Nat) = 0 + 1 from rfl, shiftE_succ_cons, shiftE_zero_zero]
          have hspL : SpineFit (cons t (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ))))
              (liftFields 1 0 (C.fields c j ψ)) bs :=
            (spineFit_liftFields 1).mpr (by rw [hsh0]; exact hHF.2.1)
          have hEqA : EqAll (consList bs (cons t (D.frame ψ (consList as ρ) (D.carrier ψ (consList as ρ)))))
              (rawEqs ((IdssMem B ψ).getD c []).length (C.fields c j ψ).length (C.resIdx c j ψ)) := by
            intro eq heq
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp heq
            have hlLt : l < (D.ids c ψ).length := List.mem_range.mp hl
            obtain ⟨e, heGet, heEq⟩ := hHF.2.2 l hlLt
            have hgetE : (C.resIdx c j ψ).getD l default = e := by
              rw [List.getD_eq_getElem?_getD]; exact congrArg (Option.getD · default) heGet
            have hbsLen : bs.length = (C.fields c j ψ).length := hHF.2.1.length_eq
            dsimp only
            rw [hgetE, interp_liftN, ← hbsLen, shiftE_one_consList_cons, projAV_interp, interp_bvar,
              show bs.length = 0 + bs.length by omega, consList_apply_add]
            exact heEq
          exact restricted_member_intro hspL hEqA
      have hVal : ∀ ρ : Nat → V, UnderTowerValid ρ
          (sumInjAtAV (D.w ψ) Fss Fs.length (numeralAV j) (mkTowerGoU (D.w ψ) Fs (idxEqAV []))) (pds ++ fds) :=
        fun ρ => underTowerValid_of_mkPisAV_wd (by rw [← hsplitDs]; exact (hwdC ρ).2) fun vs hsp => by
          have hlenVs : vs.length = spec.nP + ct.nF := by simpa [← hsplitDs, hlenDs'] using hsp.length_eq
          have htakeLen : (vs.take spec.nP).length = (pds.map (·.2.2)).length := by simp [hlenVs, hlenPds]
          have hspSplit : SpineFit ρ (pds.map (·.2.2) ++ Fs) (vs.take spec.nP ++ vs.drop spec.nP) := by
            rw [← List.map_append, List.take_append_drop spec.nP vs]; exact hsp
          have hspA : SpineFit ρ (D.params ψ) (vs.take spec.nP) :=
            (hParSpIff ρ _).mp (spineFit_split htakeLen hspSplit).1
          have hspB : SpineFit (consList (vs.take spec.nP) ρ) Fs (vs.drop spec.nP) :=
            (spineFit_split htakeLen hspSplit).2
          have hρp : Sat V (D.params ψ).reverse (consList (vs.take spec.nP) ρ) := by
            simpa using sat_consList_of_spineFit (Sat_nil V ρ) hspA
          have hValF := (hFdsOk _ hρp).2
          have hconsVs : consList vs ρ = consList (vs.drop spec.nP) (consList (vs.take spec.nP) ρ) := by
            rw [← consList_append, List.take_append_drop]
          rw [hconsVs]
          refine sumInj_validV_at_fields (w := D.w ψ) (j := j) (fun Fs' hFs' => ?_) hValF hspB
          obtain rfl := List.eq_of_mem_replicate hFs'
          exact FieldsValid_append_one hValF (fun _ _ => idxEqAV_nil_validV _)
      refine ⟨hClosed,
        fun ρ => by
          have h1 := sumMkAV_wellDenotedV (V := V) hz (hPre ρ) (hVal ρ)
          rwa [← hsplitDs] at h1,
        fun ρ => by
          have h1 := sumMkAV_mem (V := V) hz (hPre ρ)
          rwa [← hsplitDs] at h1,
        fun ρ as fs _ hspP _ hHF => ?_⟩
      have hspA : SpineFit ρ (pds.map (·.2.2)) as := (hParSpIff ρ as).mpr hspP
      have hspB : SpineFit (consList as ρ) Fs fs := (hSpIff ρ as fs hspP).mpr hHF.2.1
      have hρp : Sat V (D.params ψ).reverse (consList as ρ) := by
        simpa using sat_consList_of_spineFit (Sat_nil V ρ) hspP
      have hOkF := (hFdsOk _ hρp).1
      have hfold := sumMkAV_fold (V := V) hw0 hspA hspB
        (fun Fs' hFs' => by
          obtain rfl := List.eq_of_mem_replicate hFs'
          exact FieldsOkB_append_idxEq hOkF (fun _ _ _ h0 => nomatch h0)) hFssGet
      rw [← hsplitDs] at hfold
      rw [hfold]
      dsimp only [D, blockLfpDatum] at hw0 ⊢
      rw [injW_pos hw0]
      simp only [hw0, ↓reduceIte]

/-- Real Stage 2: folds all block constructors using `realCtorLeaf` from `envAfterFormers` to
`envAfterCtors`, discharging `unitlike` and `eta` (`c0.nF > 0` vacuous, `c0.nF = 0` direct). -/
private theorem buildRealStage2 {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (B : FormerBundle u spec w)
    (u₁D : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hacD : u₁D.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, dummyFormerLeaf B (memberIdx spec mem))))
    (C : CtorBundle B u₁D)
    (u₁ : EnvModelUEx V μ (envAfterFormers spec env) spec.memberNames.reverse)
    (hac₁ : u₁.mp.base2.acval =
      acvalWithList u.mp.base2.acval
        (spec.members.map fun mem => (mem.cv.name, realFormerLeaf B C (memberIdx spec mem))))
    (R : CtorReadReal B C u₁) :
    ∃ u₂ : EnvModelUEx V μ (envAfterCtors spec env) spec.memberNames.reverse,
      u₂.mp.base2.acval =
        acvalWithList u₁.mp.base2.acval
          (spec.flatCtors.map fun e => (e.2.2.cv.name, realCtorLeaf R e.1 e.2.1)) ∧
      ModelExt u₁.mp u₂.mp ∧
      u₂.lfpBlocks = u₁.lfpBlocks := by
  let env₁ := envAfterFormers spec env
  let inBlock : Key md → Prop := fun k => k ∈ spec.memberNames
  let leaves : Nat × Nat × UniformCtorSpec md → (LevelParam → Nat) → AnnotTerm :=
    fun e => realCtorLeaf R e.1 e.2.1
  have hndMem : (spec.members.map (·.cv.name)).Nodup := members_names_nodup h.names_nodup
  have hndMemInfos : ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem
  have hndCtors : (spec.flatCtors.map fun e => e.2.2.cv.name).Nodup :=
    flatCtors_names_nodup h.names_nodup
  have hfreshC : ∀ e ∈ spec.flatCtors, env₁.find? e.2.2.cv.name = none := fun e he => by
    have hfr0 : env.find? e.2.2.cv.name = none := h.names_fresh _ (ctorInfo_mem_blockInfos he)
    exact consInfos_find?_fresh env _ _ hfr0 fun ci hci heq => by
      obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hci
      exact formers_ctors_disjoint h.names_nodup hmem he heq
  have hnresC : ∀ e ∈ spec.flatCtors, Ix.Kernel.reservedBasisNames.contains e.2.2.cv.name = false :=
    fun e he => h.names_notReserved _ (ctorInfo_mem_blockInfos he)
  have hctorUnpack : ∀ e ∈ spec.flatCtors,
      ∃ (hc : e.1 < spec.members.length) (mem : UniformMemberSpec md),
        spec.members[e.1]? = some mem ∧
        ∃ (hj : e.2.1 < mem.ctors.length), mem.ctors[e.2.1]? = some e.2.2 := by
    intro ⟨c, j, ct⟩ he
    obtain ⟨mem, hmem, hct⟩ := mem_flatCtors_iff.mp he
    exact ⟨(List.getElem?_eq_some_iff.mp hmem).1, mem, hmem,
      (List.getElem?_eq_some_iff.mp hct).1, hct⟩
  have hheadC : ∀ e ∈ spec.flatCtors, ∀ T : Key md, T ∉ spec.memberNames.reverse →
      uCtorEntry T (UniformBlockSpec.ctorInfo spec.nP e.2.2) = none := by
    intro e he T hT
    obtain ⟨hc, mem, hmem, hj, hct⟩ := hctorUnpack e he
    obtain ⟨mem', _, _, hmem', _, _, _, hctors⟩ := h.ctors_ok e.1 hc
    obtain rfl := Option.some.inj (hmem.symm.trans hmem')
    obtain ⟨ct', _, cbs, cbody, _, _, _, _, _, hct', _, _, hstrip, hresid, _⟩ := hctors e.2.1 hj
    obtain rfl := Option.some.inj (hct.symm.trans hct')
    simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hresid
    cases hcu : uCtorEntry T (UniformBlockSpec.ctorInfo spec.nP e.2.2) with
    | none => rfl
    | some _ =>
      have heq := uCtorEntry_head rfl hstrip hresid.1.1 (by dsimp only [UniformBlockSpec.ctorInfo] at hcu; rw [hcu]; rfl)
      subst heq
      exact absurd (List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_of_getElem? hmem))) hT
  have hother₁ : ∀ (T' : Key md) (cvT' : ConstantVal md) (caps' : IndCaps md),
      env₁.find? T' = some (.indInfo cvT' caps') → ¬ inBlock T' →
      Ix.Kernel.reservedBasisNames.contains T' = false → caps'.eta = true →
      ∃ C' cvC', caps'.etaCtor = some C' ∧
        env₁.find? C' = some (.ctorInfo cvC' caps'.etaParams caps'.etaFields) := by
    intro T' cvT' caps' hf hnb hres heta
    have hneM : ∀ c ∈ spec.members.map UniformBlockSpec.memberInfo, c.name ≠ T' := fun c hc heq => by
      obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hc
      exact hnb (heq ▸ List.mem_map_of_mem hmem)
    dsimp only [env₁, envAfterFormers] at hf ⊢
    rw [consInfos_find?_not_mem hneM] at hf
    obtain ⟨C', cvC', hC', hfC'⟩ := hE T' cvT' caps' hf heta hres
    have hneC : ∀ c ∈ spec.members.map UniformBlockSpec.memberInfo, c.name ≠ C' := fun c hc heq => by
      obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hc
      have hfr := h.names_fresh _ (memberInfo_mem_blockInfos hmem)
      rw [heq, hfC'] at hfr; exact nomatch hfr
    exact ⟨C', cvC', hC', by rw [consInfos_find?_not_mem hneC]; exact hfC'⟩
  have hwfC : ∀ e ∈ spec.flatCtors,
      e.2.2.cv.type.hasFvar = false ∧
      e.2.2.cv.type.allLevelParamsDefined e.2.2.cv.levelParams = true ∧
      e.2.2.cv.type.constsResolve env₁ = true ∧
      e.2.2.cv.type.looseBVarsBounded 0 = true := by
    intro e he
    obtain ⟨hc, mem, hmem, hj, hct⟩ := hctorUnpack e he
    obtain ⟨mem', _, _, hmem', _, _, _, hctors⟩ := h.ctors_ok e.1 hc
    obtain rfl := Option.some.inj (hmem.symm.trans hmem')
    obtain ⟨ct', _, _, _, _, _, _, _, _, hct', _, hrun, _⟩ := hctors e.2.1 hj
    obtain rfl := Option.some.inj (hct.symm.trans hct')
    obtain ⟨_, _, _, _, hlb0, hfv0, hann, hlpsDef, hres, _⟩ := hrun
    obtain ⟨hfv', hlb'⟩ := (judgeFrames_rulesJ env₁).annot_syntax hann hfv0 hlb0
    exact ⟨hfv', hlpsDef, hres, hlb'⟩
  have hleafC : ∀ e ∈ spec.flatCtors,
      (∀ ψ, Term.Closed (leaves e ψ).erase) ∧
      (∀ ψ₁ ψ₂, (∀ p ∈ e.2.2.cv.levelParams, ψ₁ p = ψ₂ p) → leaves e ψ₁ = leaves e ψ₂) ∧
      (∀ ψ ρ, WellDenotedV V ρ (leaves e ψ)) := by
    intro e he
    obtain ⟨hc, mem, hmem, hj, hct⟩ := hctorUnpack e he
    have hlps := h.ctor_lps e he
    refine ⟨fun ψ => (realCtorLeaf_facts u h B u₁D hacD C u₁ R hc hmem hj hct ψ).1,
      fun ψ₁ ψ₂ hψ => realCtorLeaf_params R e.1 e.2.1 (hlps ▸ hψ),
      fun ψ ρ => (realCtorLeaf_facts u h B u₁D hacD C u₁ R hc hmem hj hct ψ).2.1 ρ⟩
  refine foldUniformCtorsEx u₁ inBlock spec.flatCtors spec.nP leaves
    hfreshC hndCtors hnresC hheadC hother₁ hwfC hleafC ?_
  intro pre e suf hsplit
  have hpreSub : ∀ x ∈ pre, x ∈ spec.flatCtors := fun x hx => by rw [hsplit]; simp [hx]
  have heIn : e ∈ spec.flatCtors := by rw [hsplit]; simp
  obtain ⟨hcE, memE, hmemE, hjE, hctE⟩ := hctorUnpack e heIn
  have hpreNd : (pre.map fun x => x.2.2.cv.name).Nodup :=
    hndCtors.sublist (by rw [hsplit, List.map_append]; exact List.sublist_append_left _ _)
  have hpmNd : ((pre ++ [e]).map fun x => x.2.2.cv.name).Nodup :=
    hndCtors.sublist (by
      rw [hsplit, show pre ++ e :: suf = (pre ++ [e]) ++ suf by simp]
      exact List.Sublist.map _ (List.sublist_append_left _ _))
  have hctorName : ∀ x : Nat × Nat × UniformCtorSpec md,
      (UniformBlockSpec.ctorInfo spec.nP x.2.2).name = x.2.2.cv.name := fun _ => rfl
  have hstepMono : ∀ (φ' : LevelParam → Nat) (d : Nat) (ex : Expr md) (ea : AnnotTerm),
      ConstsBound env₁ ex → denoteMeta u₁.mp.base2.acval env₁ φ' d ex = some ea →
      denoteMeta
        (acvalWith (acvalWithList u₁.mp.base2.acval (pre.map fun x => (x.2.2.cv.name, leaves x)))
          e.2.2.cv.name (leaves e))
        ⟨.ctorInfo e.2.2.cv spec.nP e.2.2.nF ::
          (consInfos env₁ (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)).consts⟩
        φ' d ex = some ea := by
    intro φ' d ex ea hcb hden
    have hstep1 := denoteMeta_consInfos_mono
      (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)
      (pre.map fun x => (x.2.2.cv.name, leaves x))
      (by simp [List.map_map, Function.comp_def, hctorName])
      (fun ci hci => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hci; exact hfreshC x (hpreSub x hx))
      (by simpa [List.map_map, Function.comp_def, hctorName] using hpreNd)
      (fun ci hci tbl hh => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci; exact nomatch hh)
      φ' d hcb hden
    have hfrPre : (consInfos env₁ (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)).find?
        e.2.2.cv.name = none := by
      refine consInfos_find?_fresh env₁ _ _ (hfreshC e heIn) fun ci hci heq => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hci
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hndCtors
      exact hndCtors.2.2 x.2.2.cv.name (List.mem_map_of_mem hx) e.2.2.cv.name (.head _) heq
    have hcbPre : ConstsBound (consInfos env₁ (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)) ex :=
      constsBound_mono (fun n hn => by
        cases hf : env₁.find? n with
        | none => rw [hf] at hn; simp at hn
        | some ci =>
          have hne : ∀ c ∈ pre.map (fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2), c.name ≠ n :=
            fun c hc heq => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
              have hfx := hfreshC x (hpreSub x hx)
              have hxEq : x.2.2.cv.name = n := heq
              rw [hxEq, hf] at hfx; exact nomatch hfx
          rw [consInfos_find?_not_mem hne, hf]; rfl) hcb
    exact denoteMeta_cons_mono (c₀ := .ctorInfo e.2.2.cv spec.nP e.2.2.nF) hfrPre
      (ConsCrossAt.ofNtc fun _ hh => nomatch hh) φ' d hcbPre hstep1
  refine ⟨fun ψ => ?_, fun m₂ hm₂ T cvT caps hin hf _ => ?_⟩
  · obtain ⟨hdenE, _, hwdE, _⟩ := R.ctor_real e.1 hcE memE hmemE e.2.1 hjE e.2.2 hctE ψ
    have hcbE : ConstsBound env₁ e.2.2.cv.type := constsBound_of_constsResolve _ (hwfC e heIn).2.2.1
    refine ⟨mkPisAV (R.dsC e.1 e.2.1 ψ) (R.bodyC e.1 e.2.1 ψ),
      hstepMono ψ 0 e.2.2.cv.type _ hcbE hdenE, hwdE,
      (realCtorLeaf_facts u h B u₁D hacD C u₁ R hcE hmemE hjE hctE ψ).2.2.1⟩
  · -- `CapsLawsAt` at `T ∈ spec.memberNames`
    obtain ⟨m', hm'Spec, rfl⟩ := List.mem_map.mp hin
    obtain ⟨idx', hidx'Lt, hidx'Get⟩ := List.getElem_of_mem hm'Spec
    have hidx'Get' : spec.members[idx']? = some m' := by rw [List.getElem?_eq_getElem hidx'Lt, hidx'Get]
    have hnePre : ∀ c ∈ pre.map (fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2), c.name ≠ m'.cv.name :=
      fun c hc heq => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        exact formers_ctors_disjoint h.names_nodup hm'Spec (hpreSub x hx) heq.symm
    have hneE : e.2.2.cv.name ≠ m'.cv.name :=
      (formers_ctors_disjoint h.names_nodup hm'Spec heIn).symm
    have hfT1 : env₁.find? m'.cv.name = some (.indInfo m'.cv m'.caps) :=
      consInfos_find?_mem env (spec.members.map UniformBlockSpec.memberInfo) hndMemInfos
        (UniformBlockSpec.memberInfo m') (List.mem_map_of_mem hm'Spec)
    have hfT2 : (⟨.ctorInfo e.2.2.cv spec.nP e.2.2.nF ::
        (consInfos env₁ (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)).consts⟩ : Env md).find?
        m'.cv.name = some (.indInfo m'.cv m'.caps) := by
      rw [Ix.Kernel.Env.find?_cons]
      split
      · next heq => exact absurd heq hneE
      · rw [consInfos_find?_not_mem hnePre]; exact hfT1
    rw [hfT2] at hf
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
    obtain ⟨_, _, _, hunitCaps, hetaCaps⟩ := h.members_caps_ok m' hm'Spec
    have hmemberAc : m₂.acval m'.cv.name = realFormerLeaf B C idx' := by
      have hlu1 := acvalWithList_lookup u.mp.base2.acval (·.cv.name)
        (fun x => realFormerLeaf B C (memberIdx spec x)) spec.members hndMem m' hm'Spec
      rw [hm₂, acvalWith_ne hneE.symm,
        acvalWithList_not_mem u₁.mp.base2.acval (fun x => x.2.2.cv.name) leaves pre
          (fun hmem => by
            obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
            exact formers_ctors_disjoint h.names_nodup hm'Spec (hpreSub x hx) heq.symm),
        hac₁, hlu1, memberIdx_eq hndMem hidx'Get']
    have hmemRes0 : m'.cv.type.constsResolve env = true := by
      obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok idx' hidx'Lt
      obtain rfl := Option.some.inj (hidx'Get'.symm.trans hget0)
      exact hrun0.2.2.2.2.2.2.2.2.1
    have hmemTyDen : ∀ (φ' : LevelParam → Nat) (us : List Level),
        let ψ' := Level.substFn φ' m'.cv.levelParams us
        denoteMeta m₂.acval
          ⟨.ctorInfo e.2.2.cv spec.nP e.2.2.nF ::
            (consInfos env₁ (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)).consts⟩
          φ' 0 (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) = some (B.taMem idx' ψ') := by
      intro φ' us ψ'
      obtain ⟨mem0, hget0, hden0, _⟩ := B.mem_reads idx' hidx'Lt ψ'
      obtain rfl := Option.some.inj (hidx'Get'.symm.trans hget0)
      have hdenInst0 : denoteMeta u.mp.base2.acval env φ' 0
          (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) = some (B.taMem idx' ψ') := by
        rw [denoteMeta_instLevels (acvalParamsAt_of_core u.mp.base2) φ' 0 m'.cv.type]; exact hden0
      have hcb0 : ConstsBound env (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) :=
        constsBound_of_constsResolve _ (by rw [Ix.Kernel.Expr.constsResolve_instantiateLevelParams]; exact hmemRes0)
      have hden1 : denoteMeta u₁.mp.base2.acval env₁ φ' 0
          (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) = some (B.taMem idx' ψ') := by
        rw [hac₁]
        exact denoteMeta_consInfos_mono
          (spec.members.map UniformBlockSpec.memberInfo)
          (spec.members.map fun x => (x.cv.name, realFormerLeaf B C (memberIdx spec x)))
          (by simp [List.map_map, Function.comp_def, memberInfo_name])
          (fun ci hci => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hci; exact h.names_fresh _ (memberInfo_mem_blockInfos hx))
          hndMemInfos
          (fun ci hci tbl hh => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci; exact nomatch hh)
          φ' 0 hcb0 hdenInst0
      have hcb1 : ConstsBound env₁ (m'.cv.type.instantiateLevelParams m'.cv.levelParams us) :=
        constsBound_of_constsResolve _ (by
          rw [Ix.Kernel.Expr.constsResolve_instantiateLevelParams]
          exact Ix.Kernel.Expr.constsResolve_of_find (fun n hfn => by
            cases hf0 : env.find? n with
            | none => rw [hf0] at hfn; simp at hfn
            | some _ =>
              have hne : ∀ c ∈ spec.members.map UniformBlockSpec.memberInfo, c.name ≠ n := fun c hc heq => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
                have hfr := h.names_fresh _ (memberInfo_mem_blockInfos hx)
                rw [heq, hf0] at hfr; exact nomatch hfr
              dsimp only [env₁, envAfterFormers]
              rw [consInfos_find?_not_mem hne, hf0]; rfl) hmemRes0)
      rw [hm₂]
      exact hstepMono φ' 0 _ _ hcb1 hden1
    constructor
    · -- `eta`: vacuous when `c0.nF > 0` (no `.recInfo` at `projFnName m' 0`); direct when `c0.nF = 0`
      intro heta hfam φ' C' hC' us _
      obtain ⟨hnIdx0, _, hnoProj, c0, hsingle, hetaCtor, hetaP, hetaF⟩ := hetaCaps heta
      obtain rfl : C' = c0.cv.name := Option.some.inj (hC'.symm.trans hetaCtor)
      by_cases hnF0 : c0.nF = 0
      · let ψ' := Level.substFn φ' m'.cv.levelParams us
        obtain ⟨mem0, hget0, _, hwd0, hEq0, hlen0, hbits0, _⟩ := B.mem_reads idx' hidx'Lt ψ'
        obtain rfl := Option.some.inj (hidx'Get'.symm.trans hget0)
        refine ⟨B.taMem idx' ψ', hmemTyDen φ' us, hwd0, fun ρ ts rest x htsLen hfit hmx => ?_⟩
        -- Since `EtaFamilyStored` holds, `c0` is already in `pre ++ [e]`.
        have hc0Flat : (idx', 0, c0) ∈ spec.flatCtors :=
          mem_flatCtors_iff.mpr ⟨m', hidx'Get', by rw [hsingle]; rfl⟩
        have hc0InPM : (idx', 0, c0) ∈ pre ++ [e] := by
          have nodup_map_inj : ∀ {α β : Type _} {f : α → β} {xs : List α} {x y : α},
              (xs.map f).Nodup → x ∈ xs → y ∈ xs → f x = f y → x = y := by
            intro α β f xs
            induction xs with
            | nil => intro _ _ _ h; exact nomatch h
            | cons z zs ih =>
              intro x y hnd hx hy hfeq
              rw [List.map_cons, List.nodup_cons] at hnd
              rcases List.mem_cons.mp hx with rfl | hx' <;>
                rcases List.mem_cons.mp hy with rfl | hy'
              · rfl
              · exact absurd (hfeq ▸ List.mem_map_of_mem hy') hnd.1
              · exact absurd (hfeq.symm ▸ List.mem_map_of_mem hx') hnd.1
              · exact ih hnd.2 hx' hy' hfeq
          obtain ⟨C₀, hC₀, _, ⟨cvC', cnP', cnF', hfC'⟩, _⟩ := hfam
          obtain rfl : C₀ = c0.cv.name := Option.some.inj (hC₀.symm.trans hetaCtor)
          rw [Ix.Kernel.Env.find?_cons] at hfC'
          split at hfC'
          · next heq =>
            have heqEntry : e = (idx', 0, c0) :=
              nodup_map_inj hndCtors heIn hc0Flat heq
            rw [heqEntry]; simp
          · have hmemPre : ∃ x ∈ pre, x.2.2.cv.name = c0.cv.name :=
              Classical.byContradiction fun hnot => by
                have hne : ∀ c ∈ pre.map (fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2),
                    c.name ≠ c0.cv.name := fun c hc heq => by
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
                  exact hnot ⟨x, hx, heq⟩
                rw [consInfos_find?_not_mem hne, hfreshC _ hc0Flat] at hfC'
                exact nomatch hfC'
            obtain ⟨x, hxPre, hxName⟩ := hmemPre
            have heqEntry : x = (idx', 0, c0) :=
              nodup_map_inj hndCtors (hpreSub x hxPre) hc0Flat hxName
            rw [← heqEntry]; exact List.mem_append_left _ hxPre
        have hc0Ac : m₂.acval c0.cv.name = realCtorLeaf R idx' 0 := by
          rw [hm₂]
          have h1 : acvalWith (acvalWithList u₁.mp.base2.acval (pre.map fun x => (x.2.2.cv.name, leaves x)))
              e.2.2.cv.name (leaves e) =
            acvalWithList u₁.mp.base2.acval ((pre ++ [e]).map fun x => (x.2.2.cv.name, leaves x)) := by
            have go : ∀ (xs : List (Nat × Nat × UniformCtorSpec md))
                (base : Key md → (LevelParam → Nat) → AnnotTerm),
                acvalWith (acvalWithList base (xs.map fun x => (x.2.2.cv.name, leaves x)))
                  e.2.2.cv.name (leaves e) =
                acvalWithList base ((xs ++ [e]).map fun x => (x.2.2.cv.name, leaves x)) := by
              intro xs
              induction xs with
              | nil => intro _; rfl
              | cons a xs ih =>
                intro base
                simp only [List.cons_append, List.map_cons, acvalWithList_cons]
                exact ih _
            exact go pre u₁.mp.base2.acval
          rw [h1]
          exact acvalWithList_lookup u₁.mp.base2.acval (fun x => x.2.2.cv.name) leaves (pre ++ [e])
            hpmNd (idx', 0, c0) hc0InPM
        have hspMem : SpineFit ρ ((B.abMem idx' ψ').map (·.2.2)) ts :=
          spineFit_of_teleFit_eq_mkPisAV_sort (by rw [htsLen, hetaP, hlen0, hnIdx0, Nat.add_zero])
            hbits0 (hEq0 ρ) hfit
        have hidsNil : (blockLfpDatum B C).ids idx' ψ' = [] := by
          dsimp only [blockLfpDatum]; rw [IdssMem_getD B hidx'Lt ψ']; unfold IdsMem
          rw [List.drop_eq_nil_of_le (by omega)]; rfl
        have hparsEq : ((B.abMem idx' ψ').map (·.2.2)) = (blockLfpDatum B C).pars idx' ψ' := by
          dsimp only [blockLfpDatum]; unfold ParsMem; rw [List.take_of_length_le (by omega)]
        have hPars := blockLfpDatum_pars u h B C
        have hspP : SpineFit ρ ((blockLfpDatum B C).params ψ') ts :=
          spineFit_of_sat_imp (hPars.1 idx' hidx'Lt ψ') (hPars.2.2 idx' hidx'Lt ψ') (hparsEq ▸ hspMem)
        have hρp : Sat V (Params B ψ').reverse (consList ts ρ) := by
          simpa [blockLfpDatum] using sat_consList_of_spineFit (Sat_nil V ρ) hspP
        have hfold := (realFormerLeaf_facts u h B u₁D hacD C hidx'Lt ψ').2.2
          ρ ts [] hspP (by rw [hidsNil]; trivial)
        simp only [List.append_nil] at hfold
        have htup : tupW ((blockLfpDatum B C).u idx' ψ') ([] : List V) = pt := by
          unfold tupW; split <;> rfl
        rw [htup] at hfold
        rw [hmemberAc, hfold] at hmx
        have hptMem : (pt : V) ∈ˢ (blockLfpDatum B C).idx ψ' (consList ts ρ) idx' := by
          unfold LfpDatum.idx idxSet; rw [hidsNil]; exact pt_mem_unitSet
        obtain ⟨jx, fsx, hfx, rfl⟩ :=
          blockLfpDatum_carrier_case u h B u₁D hacD C hρp hidx'Lt hptMem hmx
        have hgetM : spec.members.getD idx' default = m' := by rw [List.getD_eq_getElem?_getD, hidx'Get']; rfl
        have hjx0 : jx = 0 := by
          have hlt := hfx.1; dsimp only [blockLfpDatum] at hlt; rw [hgetM, hsingle] at hlt
          simp only [List.length_singleton] at hlt; omega
        subst hjx0
        have hctor0 : m'.ctors[0]? = some c0 := by rw [hsingle]; rfl
        obtain ⟨_, hnfLen, _⟩ := C.ctor_data idx' hidx'Lt m' hidx'Get' 0 (by rw [hsingle]; exact Nat.zero_lt_one) c0 hctor0 ψ'
        have hnilx : fsx = [] := List.eq_nil_of_length_eq_zero (by
          have := hfx.2.1.length_eq; dsimp only [blockLfpDatum] at this; omega)
        subst hnilx
        have hcfold := (realCtorLeaf_facts u h B u₁D hacD C u₁ R hidx'Lt hidx'Get'
          (by rw [hsingle]; exact Nat.zero_lt_one) hctor0 ψ').2.2.2 ρ ts [] pt hspP hptMem hfx
        simp only [List.append_nil] at hcfold
        rw [hetaF, hnF0, etaFabArgsV, projSpines, List.range_zero, List.map_nil, List.append_nil,
          hc0Ac, hcfold]
      · exfalso
        obtain ⟨_, _, _, _, hfP⟩ := hfam
        obtain ⟨cvR, mIR, rPR, rulesR, hfR⟩ := hfP 0 (by omega)
        have hfr0 : env.find? (Ix.Kernel.projFnName m'.cv.name 0) = none := hnoProj 0 (by omega)
        rw [Ix.Kernel.Env.find?_cons] at hfR
        split at hfR
        · exact nomatch Option.some.inj hfR
        · have hnotRec : ∀ (env₀ : Env md) (cs : List (ConstantInfo md)),
              (∀ ci ∈ cs, ∀ cv mI rP rls, ci ≠ .recInfo cv mI rP rls) →
              (consInfos env₀ cs).find? (Ix.Kernel.projFnName m'.cv.name 0) =
                some (.recInfo cvR mIR rPR rulesR) →
              env₀.find? (Ix.Kernel.projFnName m'.cv.name 0) =
                some (.recInfo cvR mIR rPR rulesR) := by
            intro env₀ cs hnr hfind
            induction cs generalizing env₀ with
            | nil => exact hfind
            | cons c cs ih =>
              rw [consInfos_cons] at hfind
              have h1 := ih ⟨c :: env₀.consts⟩ (fun ci hci => hnr ci (.tail _ hci)) hfind
              rw [Ix.Kernel.Env.find?_cons] at h1
              split at h1
              · exact absurd (Option.some.inj h1) (hnr c (.head _) cvR mIR rPR rulesR)
              · exact h1
          have h1 := hnotRec env₁ (pre.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)
            (fun ci hci _ _ _ _ heq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci; exact nomatch heq) hfR
          have h2 := hnotRec env (spec.members.map UniformBlockSpec.memberInfo)
            (fun ci hci _ _ _ _ heq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci; exact nomatch heq) h1
          rw [hfr0] at h2; exact nomatch h2
    · -- `unitlike`: identical to Stage 1
      intro hunit φ' us _
      obtain ⟨hnIdx0, hunitP, hctorsCase⟩ := hunitCaps hunit
      let ψ' := Level.substFn φ' m'.cv.levelParams us
      obtain ⟨mem0, hget0, _, hwd0, hEq0, hlen0, hbits0, _⟩ := B.mem_reads idx' hidx'Lt ψ'
      obtain rfl := Option.some.inj (hidx'Get'.symm.trans hget0)
      refine ⟨B.taMem idx' ψ', hmemTyDen φ' us, hwd0, fun ρ ts rest x y htsLen hfit hmx hmy => ?_⟩
      have hspMem : SpineFit ρ ((B.abMem idx' ψ').map (·.2.2)) ts :=
        spineFit_of_teleFit_eq_mkPisAV_sort (by rw [htsLen, hunitP, hlen0, hnIdx0, Nat.add_zero])
          hbits0 (hEq0 ρ) hfit
      have hidsNil : (blockLfpDatum B C).ids idx' ψ' = [] := by
        dsimp only [blockLfpDatum]; rw [IdssMem_getD B hidx'Lt ψ']; unfold IdsMem
        rw [List.drop_eq_nil_of_le (by omega)]; rfl
      have hparsEq : ((B.abMem idx' ψ').map (·.2.2)) = (blockLfpDatum B C).pars idx' ψ' := by
        dsimp only [blockLfpDatum]; unfold ParsMem; rw [List.take_of_length_le (by omega)]
      have hPars := blockLfpDatum_pars u h B C
      have hspP : SpineFit ρ ((blockLfpDatum B C).params ψ') ts :=
        spineFit_of_sat_imp (hPars.1 idx' hidx'Lt ψ') (hPars.2.2 idx' hidx'Lt ψ') (hparsEq ▸ hspMem)
      have hρp : Sat V (Params B ψ').reverse (consList ts ρ) := by
        simpa [blockLfpDatum] using sat_consList_of_spineFit (Sat_nil V ρ) hspP
      have hfold := (realFormerLeaf_facts u h B u₁D hacD C hidx'Lt ψ').2.2
        ρ ts [] hspP (by rw [hidsNil]; trivial)
      simp only [List.append_nil] at hfold
      have htup : tupW ((blockLfpDatum B C).u idx' ψ') ([] : List V) = pt := by
        unfold tupW; split <;> rfl
      rw [htup] at hfold
      rw [hmemberAc, hfold] at hmx hmy
      have hptMem : (pt : V) ∈ˢ (blockLfpDatum B C).idx ψ' (consList ts ρ) idx' := by
        unfold LfpDatum.idx idxSet; rw [hidsNil]; exact pt_mem_unitSet
      obtain ⟨jx, fsx, hfx, rfl⟩ :=
        blockLfpDatum_carrier_case u h B u₁D hacD C hρp hidx'Lt hptMem hmx
      obtain ⟨jy, fsy, hfy, rfl⟩ :=
        blockLfpDatum_carrier_case u h B u₁D hacD C hρp hidx'Lt hptMem hmy
      have hgetM : spec.members.getD idx' default = m' := by rw [List.getD_eq_getElem?_getD, hidx'Get']; rfl
      rcases hctorsCase with hnil | ⟨c0, hsingle, hnF0⟩
      · have hlt := hfx.1; dsimp only [blockLfpDatum] at hlt; rw [hgetM, hnil] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
      · have hjx0 : jx = 0 := by
          have hlt := hfx.1; dsimp only [blockLfpDatum] at hlt; rw [hgetM, hsingle] at hlt
          simp only [List.length_singleton] at hlt; omega
        have hjy0 : jy = 0 := by
          have hlt := hfy.1; dsimp only [blockLfpDatum] at hlt; rw [hgetM, hsingle] at hlt
          simp only [List.length_singleton] at hlt; omega
        subst hjx0; subst hjy0
        have hctor0 : m'.ctors[0]? = some c0 := by rw [hsingle]; rfl
        obtain ⟨_, hnfLen, _⟩ := C.ctor_data idx' hidx'Lt m' hidx'Get' 0 (by rw [hsingle]; exact Nat.zero_lt_one) c0 hctor0 ψ'
        have hnilx : fsx = [] := List.eq_nil_of_length_eq_zero (by
          have := hfx.2.1.length_eq; dsimp only [blockLfpDatum] at this; omega)
        have hnily : fsy = [] := List.eq_nil_of_length_eq_zero (by
          have := hfy.2.1.length_eq; dsimp only [blockLfpDatum] at this; omega)
        rw [hnilx, hnily]

/-! ### `LfpCtorReads` helpers (`denoteMeta_uInstPisWith_phs_exists`, `denoteMeta_weaken_top_iter`) -/

private theorem denoteMeta_uInstPisWith_phs_exists {acval : Key md → (LevelParam → Nat) → AnnotTerm}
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
      rw [denoteMeta_eq_of_exprEqFvarTy (d + 1)
        ((ExprEqFvarTy.refl body).instantiate1 (ExprEqFvarTy.fvar _ _ _) 0), hb]
    have hmapEq : (List.range k).map (fun x => Expr.fvar (md := md) (d + x.succ) (.sort .zero)) =
        (List.range k).map (fun j => Expr.fvar (md := md) (d + 1 + j) (.sort .zero)) :=
      List.map_congr_left fun j _ => by congr 1; omega
    rw [hmapEq] at hinst
    obtain ⟨pds', bodyM, hlen', rfl, hden'⟩ := denoteMeta_uInstPisWith_phs_exists k (d + 1) hb' hinst
    exact ⟨(0, pwBit ψ mb.pw, taDom) :: pds', bodyM,
      by simp [hlen'], rfl, by rwa [show d + 1 + k = d + (k + 1) by omega] at hden'⟩
  | _ + 1, _, .bvar _, _, _, _, hinst | _ + 1, _, .fvar _ _, _, _, _, hinst
  | _ + 1, _, .sort _, _, _, _, hinst | _ + 1, _, .const _ _, _, _, _, hinst
  | _ + 1, _, .app _ _, _, _, _, hinst | _ + 1, _, .lam _ _ _, _, _, _, hinst
  | _ + 1, _, .letE _ _ _ _, _, _, _, hinst | _ + 1, _, .lit _, _, _, _, hinst
  | _ + 1, _, .proj _ _ _, _, _, _, hinst => by
    rw [List.range_succ_eq_map, List.map_cons] at hinst; cases hinst

private theorem denoteMeta_weaken_top_iter {env : Env md}
    {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (k : Nat), (acval n ψ).liftN 1 k = acval n ψ)
    {ψ : LevelParam → Nat} {d : Nat} {e : Expr md} {W : AnnotTerm}
    (hw : Expr.WScoped d e) (hden : denoteMeta acval env ψ d e = some W) :
    ∀ (n : Nat), denoteMeta acval env ψ (d + n) e = some (W.liftN n 0)
  | 0 => by rw [Nat.add_zero, hden, AnnotTerm.liftN_zero]
  | n + 1 => by
    rw [show d + (n + 1) = (d + n) + 1 by omega,
      denoteMeta_weaken_top hacl (hw.mono (by omega)),
      denoteMeta_weaken_top_iter hacl hw hden n, Option.map_some, AnnotTerm.liftN_liftN]
    congr 2; omega

private theorem fieldsEqOn_congr_ctx {Δ₁ Δ₂ : List AnnotTerm} :
    ∀ {As Bs : List AnnotTerm},
      (∀ σ : Nat → V, Sat V Δ₁ σ ↔ Sat V Δ₂ σ) →
      FieldsEqOn V Δ₂ As Bs → FieldsEqOn V Δ₁ As Bs
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | A :: As, B :: Bs, hiff, ⟨h0, htl⟩ =>
    ⟨fun ρ hρ => h0 ρ ((hiff ρ).mp hρ),
     fieldsEqOn_congr_ctx (fun σ => by
       have heta : cons (σ 0) (fun j => σ (j + 1)) = σ := by funext j; cases j <;> rfl
       constructor
       · intro hs; exact heta ▸ Sat_cons V ((hiff _).mp (Sat_tail hs)) (hs 0 A rfl)
       · intro hs; exact heta ▸ Sat_cons V ((hiff _).mpr (Sat_tail hs)) (hs 0 A rfl)) htl⟩

private theorem sat_append_congr_right {P : List AnnotTerm} :
    ∀ {T₁ T₂ : List AnnotTerm}, T₁.length = T₂.length →
      (∀ (mm : Nat) (ρp : Nat → V) (hs : List V),
        mm < T₁.length → Sat V P.reverse ρp → hs.length = mm →
        interp V (consList hs ρp) (T₁.getD mm default) =
        interp V (consList hs ρp) (T₂.getD mm default)) →
      ∀ (σ : Nat → V), Sat V (P ++ T₁).reverse σ ↔ Sat V (P ++ T₂).reverse σ := by
  intro T₁ T₂ hlen heq
  have go : ∀ (r : Nat), r ≤ T₁.length →
      ∀ (σ : Nat → V), Sat V (P ++ T₁.take r).reverse σ ↔ Sat V (P ++ T₂.take r).reverse σ := by
    intro r
    induction r with
    | zero => intro _ σ; simp
    | succ r ih =>
      intro hr σ
      have hr1 : r < T₁.length := by omega
      have hr2 : r < T₂.length := by omega
      have hrew : ∀ (T : List AnnotTerm) (hrT : r < T.length),
          (P ++ T.take (r + 1)).reverse = T[r] :: (P ++ T.take r).reverse := fun T hrT => by
        rw [List.take_succ, List.getElem?_eq_getElem hrT, Option.toList_some, ← List.append_assoc,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hrew T₁ hr1, hrew T₂ hr2]
      have hih := ih (by omega) (fun j => σ (j + 1))
      have hhead : Sat V (P ++ T₁.take r).reverse (fun j => σ (j + 1)) →
          interp V (fun j => σ (j + 1)) T₁[r] = interp V (fun j => σ (j + 1)) T₂[r] := by
        intro hsat
        let σ₁ := fun j => σ (j + 1)
        let hs := Semantics.frameIdx r σ₁
        let ρp := shiftE r 0 σ₁
        have hcons : consList hs ρp = σ₁ := consList_frameIdx r σ₁
        have hsatP : Sat V P.reverse ρp := by
          have h1 := Sat_drop hsat r
          rw [List.reverse_append, List.drop_append_of_le_length (by simp; omega),
            List.drop_eq_nil_of_le (by simp; omega), List.nil_append] at h1
          exact h1
        have h0 := heq r ρp hs hr1 hsatP (by simp [hs, Semantics.frameIdx])
        rw [hcons, getD_eq_of_lt hr1, getD_eq_of_lt hr2] at h0
        exact h0
      have heta : cons (σ 0) (fun j => σ (j + 1)) = σ := by funext j; cases j <;> rfl
      constructor
      · intro hs
        have htl := Sat_tail hs
        exact heta ▸ Sat_cons V (hih.mp htl) (hhead htl ▸ hs 0 _ rfl)
      · intro hs
        have htl := hih.mpr (Sat_tail hs)
        exact heta ▸ Sat_cons V htl ((hhead htl).symm ▸ hs 0 _ rfl)
  intro σ
  have h0 := go T₁.length (Nat.le_refl _) σ
  rwa [List.take_length, hlen, List.take_length] at h0

/-! ### Top-level exported theorem: `stageUniformFormersCtors_checked` -/

/-- **Stages 1–2 soundness for a declaratively checked uniform inductive block**:
extends `u : EnvModelU V μ env` to `u₂ : EnvModelU V μ (envAfterCtors spec env)` with
`ModelExt u.mp u₂.mp`, recording the block's `LfpDatum` `D ∈ u₂.lfpBlocks` with
`LfpClause u₂.mp.base2.acval D`, `D.names = spec.memberNames`, and exact tagged-tower
constructor injections `D.inj ψ c j fs = injW (D.w ψ) j (if D.w ψ = 0 then pt else mkTower (fs ++ [pt]))`. -/
theorem stageUniformFormersCtors_checked
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (u : EnvModelU V μ env) (hE : Ix.Kernel.EtaFamiliesClosed env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w) :
    ∃ (u₂ : EnvModelU V μ (envAfterCtors spec env)) (D : LfpDatum V md),
      ModelExt u.mp u₂.mp ∧
      D ∈ u₂.lfpBlocks ∧
      LfpClause u₂.mp.base2.acval D ∧
      D.names = spec.memberNames ∧
      ∀ (ψ : LevelParam → Nat) (c j : Nat) (fs : List V),
        D.inj ψ c j fs = injW (D.w ψ) j (if D.w ψ = 0 then pt else mkTower (fs ++ [pt])) := by
  -- 1. Extract former data, dummy Stage 1, constructor data, real Stage 1, constructor readings, real Stage 2
  let B := extractFormerBundle u h
  obtain ⟨u₁D, hacD, _, _⟩ := buildDummyStage1 u hE h B
  let C := extractCtorBundle u h B u₁D hacD
  obtain ⟨u₁, hac₁, hext₁, _⟩ := buildRealStage1 u hE h B u₁D hacD C
  obtain ⟨R⟩ := extractCtorReadReal u h B u₁D hacD C u₁ hac₁
  obtain ⟨u₂Raw, hac₂, hext₂, _⟩ := buildRealStage2 u hE h B u₁D hacD C u₁ hac₁ R
  let D := blockLfpDatum B C
  let env₁ := envAfterFormers spec env
  let envC := envAfterCtors spec env
  have hndMem : (spec.members.map (·.cv.name)).Nodup := members_names_nodup h.names_nodup
  have hndMemInfos : ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, memberInfo_name] using hndMem
  have hndCtors : (spec.flatCtors.map fun e => e.2.2.cv.name).Nodup := flatCtors_names_nodup h.names_nodup
  have hctorName : ∀ x : Nat × Nat × UniformCtorSpec md,
      (UniformBlockSpec.ctorInfo spec.nP x.2.2).name = x.2.2.cv.name := fun _ => rfl
  have hndCtorInfos : ((spec.flatCtors.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, hctorName] using hndCtors
  have hfreshC : ∀ e ∈ spec.flatCtors, env₁.find? e.2.2.cv.name = none := fun e he =>
    consInfos_find?_fresh env _ _ (h.names_fresh _ (ctorInfo_mem_blockInfos he)) fun ci hci heq => by
      obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hci
      exact formers_ctors_disjoint h.names_nodup hmem he heq
  have hDmember : ∀ mm, mm < D.k →
      ∃ mem, spec.members[mm]? = some mem ∧ D.member mm = mem.cv.name := fun mm hmm => by
    have hmmSpec : mm < spec.members.length := hmm
    refine ⟨spec.members[mm], List.getElem?_eq_getElem hmmSpec, ?_⟩
    unfold LfpDatum.member; dsimp only [D, blockLfpDatum]
    simp [UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmmSpec]
  have hDctor : ∀ c, c < D.k → ∀ j, j < D.nctors c →
      ∃ mem ct, spec.members[c]? = some mem ∧ mem.ctors[j]? = some ct ∧
        (c, j, ct) ∈ spec.flatCtors ∧ D.ctorName c j = ct.cv.name := fun c hc j hj => by
    have hcSpec : c < spec.members.length := hc
    have hmem : spec.members[c]? = some (spec.members[c]) := List.getElem?_eq_getElem hcSpec
    have hgetM : spec.members.getD c default = spec.members[c] := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
    have hjMem : j < (spec.members[c]).ctors.length := by dsimp only [D, blockLfpDatum] at hj; rwa [hgetM] at hj
    have hct : (spec.members[c]).ctors[j]? = some ((spec.members[c]).ctors[j]) := List.getElem?_eq_getElem hjMem
    refine ⟨spec.members[c], (spec.members[c]).ctors[j], hmem, hct,
      mem_flatCtors_iff.mpr ⟨_, hmem, hct⟩, ?_⟩
    dsimp only [D, blockLfpDatum]
    rw [hgetM, List.getD_eq_getElem?_getD, hct]; rfl
  have hfindMemC : ∀ mm, mm < D.k → ∀ mem, spec.members[mm]? = some mem →
      envC.find? mem.cv.name = some (.indInfo mem.cv mem.caps) := by
    intro mm hmm mem hmem
    have hmemIn : mem ∈ spec.members := List.mem_of_getElem? hmem
    have hne : ∀ c ∈ spec.flatCtors.map (fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2), c.name ≠ mem.cv.name :=
      fun c hc heq => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        exact formers_ctors_disjoint h.names_nodup hmemIn hx heq.symm
    change (consInfos env₁ (spec.flatCtors.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)).find? mem.cv.name = _
    rw [consInfos_find?_not_mem hne]
    exact consInfos_find?_mem env (spec.members.map UniformBlockSpec.memberInfo) hndMemInfos
      (UniformBlockSpec.memberInfo mem) (List.mem_map_of_mem hmemIn)
  have hfindCtorC : ∀ e ∈ spec.flatCtors,
      envC.find? e.2.2.cv.name = some (.ctorInfo e.2.2.cv spec.nP e.2.2.nF) := fun e he => by
    dsimp only [envC, envAfterCtors]
    exact consInfos_find?_mem env₁ (spec.flatCtors.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)
      hndCtorInfos (UniformBlockSpec.ctorInfo spec.nP e.2.2) (List.mem_map_of_mem he)
  have hres01 : ∀ {e : Expr md}, e.constsResolve env = true → ConstsBound env₁ e := fun {e} hre =>
    constsBound_of_constsResolve _ (Ix.Kernel.Expr.constsResolve_of_find (fun n hfn => by
      cases hf0 : env.find? n with
      | none => rw [hf0] at hfn; simp at hfn
      | some _ =>
        have hne : ∀ c ∈ spec.members.map UniformBlockSpec.memberInfo, c.name ≠ n := fun c hc heq => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
          have hfr := h.names_fresh _ (memberInfo_mem_blockInfos hx)
          rw [heq, hf0] at hfr; exact nomatch hfr
        dsimp only [env₁, envAfterFormers]
        rw [consInfos_find?_not_mem hne, hf0]; rfl) hre)
  have hmono12 : ∀ (φ' : LevelParam → Nat) (d : Nat) (e : Expr md) (ea : AnnotTerm),
      ConstsBound env₁ e → denoteMeta u₁.mp.base2.acval env₁ φ' d e = some ea →
      denoteMeta u₂Raw.mp.base2.acval envC φ' d e = some ea := by
    intro φ' d e ea hcb hden
    rw [hac₂]
    exact denoteMeta_consInfos_mono
      (spec.flatCtors.map fun x => UniformBlockSpec.ctorInfo spec.nP x.2.2)
      (spec.flatCtors.map fun x => (x.2.2.cv.name, realCtorLeaf R x.1 x.2.1))
      (by simp [List.map_map, Function.comp_def, hctorName])
      (fun ci hci => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hci; exact hfreshC x hx)
      hndCtorInfos
      (fun ci hci tbl hh => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci; exact nomatch hh)
      φ' d hcb hden
  have hacMem₂ : ∀ mm, mm < D.k → u₂Raw.mp.base2.acval (D.member mm) = realFormerLeaf B C mm := by
    intro mm hmm
    obtain ⟨mem, hmem, hmemEq⟩ := hDmember mm hmm
    have hmemIn : mem ∈ spec.members := List.mem_of_getElem? hmem
    rw [hmemEq, hac₂,
      acvalWithList_not_mem u₁.mp.base2.acval (fun x => x.2.2.cv.name) (fun x => realCtorLeaf R x.1 x.2.1)
        spec.flatCtors (fun hm => by
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
          exact formers_ctors_disjoint h.names_nodup hmemIn hx heq.symm),
      hac₁, acvalWithList_lookup u.mp.base2.acval (·.cv.name)
        (fun x => realFormerLeaf B C (memberIdx spec x)) spec.members hndMem mem hmemIn,
      memberIdx_eq hndMem hmem]
  have hacCtor₂ : ∀ c, c < D.k → ∀ j, j < D.nctors c →
      u₂Raw.mp.base2.acval (D.ctorName c j) = realCtorLeaf R c j := by
    intro c hc j hj
    obtain ⟨_, ct, _, _, hflat, hctEq⟩ := hDctor c hc j hj
    rw [hctEq, hac₂]
    exact acvalWithList_lookup u₁.mp.base2.acval (fun x => x.2.2.cv.name)
      (fun x => realCtorLeaf R x.1 x.2.1) spec.flatCtors hndCtors (c, j, ct) hflat
  -- 2. Assemble `LfpClause`
  have hPars := blockLfpDatum_pars u h B C
  have hL : LfpClause u₂Raw.mp.base2.acval D :=
    { kN := Nat.le_refl _
      idxOk := fun ψ ρp hρp c hc => by
        obtain ⟨hCI, _⟩ := extractCompIdxsOk u h B u₁D hacD ψ ρp hρp
        exact (hCI.2 c (by rw [IdssMem_length]; exact hc)).2.1
      maps := fun ψ ρp hρp => blockLfpDatum_maps u h B u₁D hacD C ψ ρp hρp
      fitAcc := fun ψ ρp hρp => blockLfpDatum_fitAcc u h B u₁D hacD C ψ ρp hρp
      fibre := fun ψ ρp hρp => blockLfpDatum_fibre u h B u₁D hacD C ψ ρp hρp
      leaf := fun mm hmm ψ ρ as is hspP hspI => by
        rw [hacMem₂ mm hmm]
        exact (realFormerLeaf_facts u h B u₁D hacD C hmm ψ).2.2 ρ as is hspP hspI
      mkZero := blockLfpDatum_mkZero B C
      mkInj := blockLfpDatum_mkInj B C
      ctor := fun c hc j ψ ρ as fs t hspP ht hHF => by
        obtain ⟨mem, ct, hmem, hct, _, _⟩ := hDctor c hc j hHF.1
        rw [hacCtor₂ c hc j hHF.1]
        exact (realCtorLeaf_facts u h B u₁D hacD C u₁ R hc hmem
          ((List.getElem?_eq_some_iff.mp hct).1) hct ψ).2.2.2 ρ as fs t hspP ht hHF
      parsLen := hPars.1
      parsSat := hPars.2.1
      parsSatInv := hPars.2.2
      resIdxFit := blockLfpDatum_resIdxFit u h B u₁D hacD C
      injNePt := blockLfpDatum_injNePt B C
      fieldsOk := fun ψ ρp hρp _ X hX c hc j hj =>
        ((rawChain_ok_and_stepChain_eq u h B u₁D hacD C hρp).1 X hX c hc j hj).1 }
  -- 3. Assemble `LfpStored`
  have hDlen : D.names.length = D.k := by simp [D, blockLfpDatum, UniformBlockSpec.memberNames]
  have hst : LfpStored envC D :=
    ⟨hDlen,
     fun mm hmm => by
       obtain ⟨mem, hmem, hmemEq⟩ := hDmember mm hmm
       exact ⟨mem.cv, mem.caps, hmemEq ▸ hfindMemC mm hmm mem hmem⟩,
     fun c hc j hj => by
       obtain ⟨_, ct, _, _, hflat, hctEq⟩ := hDctor c hc j hj
       exact ⟨ct.cv, spec.nP, ct.nF, hctEq ▸ hfindCtorC _ hflat⟩⟩
  -- 4. Assemble `LfpReads`
  have hR₁ : LfpReads u₁.mp.base2.acval env₁ D := lfpReads_at_stage1 u h B C u₁ hac₁
  have hrd : LfpReads u₂Raw.mp.base2.acval envC D := fun mm hmm => by
    obtain ⟨mem, hmem, hmemEq⟩ := hDmember mm hmm
    obtain ⟨cv, caps, hf1, hRψ⟩ := hR₁ mm hmm
    have hf1' : env₁.find? mem.cv.name = some (.indInfo mem.cv mem.caps) :=
      consInfos_find?_mem env (spec.members.map UniformBlockSpec.memberInfo) hndMemInfos
        (UniformBlockSpec.memberInfo mem) (List.mem_map_of_mem (List.mem_of_getElem? hmem))
    rw [hmemEq, hf1'] at hf1
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf1)
    have hresM : mem.cv.type.constsResolve env = true := by
      obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok mm hmm
      obtain rfl := Option.some.inj (hmem.symm.trans hget0)
      obtain ⟨_, _, _, _, _, _, _, _, hres0, _, _, _, _⟩ := hrun0
      exact hres0
    have hcbM₁ : ConstsBound env₁ mem.cv.type := hres01 hresM
    refine ⟨mem.cv, mem.caps, hmemEq ▸ hfindMemC mm hmm mem hmem, fun ψ => ?_⟩
    obtain ⟨ta, ab, hden1, hEq, hmap, hpos, hstr⟩ := hRψ ψ
    exact ⟨ta, ab, hmono12 ψ 0 mem.cv.type ta hcbM₁ hden1, hEq, hmap, hpos, hstr⟩
  -- 5. Assemble `LfpCtorReads`
  have hlenPar : ∀ ψ, (D.params ψ).length = spec.nP := fun ψ => by
    obtain ⟨_, _, _, _, _, hlen0, _⟩ := B.syn_reads 0 h.k_pos ψ
    simp [D, blockLfpDatum, Params, hlen0]
  have hrdC : LfpCtorReads u₂Raw.mp.base2.acval envC D := by
    refine ⟨hDlen, fun c hc j hj => ?_⟩
    obtain ⟨mem, ct, hmem, hct, hflat, hctEq⟩ := hDctor c hc j hj
    have hjMem : j < mem.ctors.length := (List.getElem?_eq_some_iff.mp hct).1
    obtain ⟨mem', _, _, hmem', _, _, _, hctors⟩ := h.ctors_ok c hc
    obtain rfl := Option.some.inj (hmem.symm.trans hmem')
    obtain ⟨ct', _, _, _, _, _, _, _, _, hct', _, hrunC, _, _, _, _, _, _, _, _, _, _, _, _,
      _, ⟨canon, hcanon, hocc⟩, _, _, _, _, _⟩ := hctors j hjMem
    obtain rfl := Option.some.inj (hct.symm.trans hct')
    obtain ⟨_, _, _, _, hlb0, hfv0, hannC, _, hresC, _⟩ := hrunC
    obtain ⟨hfvC, _⟩ := (judgeFrames_rulesJ env₁).annot_syntax hannC hfv0 hlb0
    have hlpsC : ct.cv.levelParams = spec.lps := h.ctor_lps _ hflat
    refine ⟨ct.cv, spec.nP, ct.nF, hctEq ▸ hfindCtorC _ hflat, hfvC, ?_, ?_, ?_⟩
    · intro mm hmm
      obtain ⟨memM, hmemM, hmemMEq⟩ := hDmember mm hmm
      exact ⟨memM.cv, memM.caps, hmemMEq ▸ hfindMemC mm hmm memM hmemM,
        (h.member_lps memM (List.mem_of_getElem? hmemM)).trans hlpsC.symm⟩
    · intro ψ dsC bodyC hden₂ hle ρ hρp
      obtain ⟨hden₁, hlenDs₁, _, _, _, hParIff, _⟩ := R.ctor_real c hc mem hmem j hjMem ct hct ψ
      have hden₂' := hmono12 ψ 0 ct.cv.type _ (constsBound_of_constsResolve _ hresC) hden₁
      have hmkEq : mkPisAV dsC bodyC = mkPisAV (R.dsC c j ψ) (R.bodyC c j ψ) :=
        Option.some.inj (hden₂.symm.trans hden₂')
      have htakeEq : dsC.take spec.nP = (R.dsC c j ψ).take spec.nP := by
        have hst1 := stripPisAV_mkPisAV (dsC.take spec.nP) (mkPisAV (dsC.drop spec.nP) bodyC)
        have hst2 := stripPisAV_mkPisAV ((R.dsC c j ψ).take spec.nP)
          (mkPisAV ((R.dsC c j ψ).drop spec.nP) (R.bodyC c j ψ))
        rw [← mkPisAV_append, List.take_append_drop, List.length_take_of_le hle] at hst1
        rw [← mkPisAV_append, List.take_append_drop, List.length_take_of_le (by omega)] at hst2
        rw [hmkEq, hst2] at hst1
        exact (Prod.mk.inj (Option.some.inj hst1)).1.symm
      rw [htakeEq]
      exact (hParIff ρ).mpr hρp
    · refine ⟨canon, by rwa [hlpsC], hocc, fun ψ => ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hCanonRead⟩ := R.ctor_real c hc mem hmem j hjMem ct hct ψ
      obtain ⟨habLen, hnfLen, _, _, _, hFeqOn, _⟩ := C.ctor_data c hc mem hmem j hjMem ct hct ψ
      have hcbCan : ConstsBound env₁ canon :=
        uNestCanonCrest_constsBound (constsBound_of_constsResolve _ hresC) hcanon
      have hdenCan₂ : denoteMeta u₂Raw.mp.base2.acval envC ψ (spec.nP + D.k) canon =
          some (mkPisAV (C.abCur c j ψ)
            (AnnotTerm.mkAppN (.bvar (ct.nF + (D.k - 1 - c))) (D.resIdx ψ c j))) :=
        hmono12 ψ (spec.nP + D.k) canon _ hcbCan (hCanonRead canon hcanon hocc)
      -- Construct `Tys`: uses `denoteMeta ... ty` when `uInstPisWith` succeeds, else `HoleTys`
      let Tys : List AnnotTerm :=
        (List.range D.k).map fun mm =>
          let cvm := (spec.members.getD mm default).cv
          match uInstPisWith (uNestPhs spec.nP) cvm.type with
          | some ty => (denoteMeta u₂Raw.mp.base2.acval envC ψ (spec.nP + mm) ty).getD
              ((HoleTys B ψ).getD mm default)
          | none => (HoleTys B ψ).getD mm default
      have hTysLen : Tys.length = D.k := by simp [Tys]
      have hHTLen : (HoleTys B ψ).length = D.k := by simp [HoleTys, D, blockLfpDatum]
      have hTysProps : ∀ mm, mm < D.k →
          ∃ memM, spec.members[mm]? = some memM ∧ D.member mm = memM.cv.name ∧
            (∀ ty, uInstPisWith (uNestPhs spec.nP) memM.cv.type = some ty →
              denoteMeta u₂Raw.mp.base2.acval envC ψ (spec.nP + mm) ty = some (Tys.getD mm default)) ∧
            (∀ (ρp : Nat → V) (hs : List V), Sat V (D.params ψ).reverse ρp → hs.length = mm →
              interp V (consList hs ρp) (Tys.getD mm default) =
              interp V (consList hs ρp) ((HoleTys B ψ).getD mm default)) := by
        intro mm hmm
        obtain ⟨memM, hmemM, hmemMEq⟩ := hDmember mm hmm
        have hgetM : spec.members.getD mm default = memM := by rw [List.getD_eq_getElem?_getD, hmemM]; rfl
        have hTysGet : Tys.getD mm default =
            match uInstPisWith (uNestPhs spec.nP) memM.cv.type with
            | some ty => (denoteMeta u₂Raw.mp.base2.acval envC ψ (spec.nP + mm) ty).getD
                ((HoleTys B ψ).getD mm default)
            | none => (HoleTys B ψ).getD mm default := by
          dsimp only [Tys]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmm,
            Option.map_some, Option.getD_some, hgetM]
        refine ⟨memM, hmemM, hmemMEq, ?_, ?_⟩
        · intro ty hty
          obtain ⟨cvM, capsM, hfM, hRψM⟩ := hrd mm hmm
          rw [hmemMEq, hfindMemC mm hmm memM hmemM] at hfM
          obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfM)
          obtain ⟨taM, abM, hdenM, _, _, _, _⟩ := hRψM ψ
          obtain ⟨pdsM, bodyM, _, rfl, hdenTy⟩ :=
            denoteMeta_uInstPisWith_phs_exists spec.nP 0 hdenM (by simpa [uNestPhs] using hty)
          have hfvM : memM.cv.type.hasFvar = false := by
            obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok mm hmm
            obtain rfl := Option.some.inj (hmemM.symm.trans hget0)
            obtain ⟨_, _, _, _, hlb0, hfv0, hann0, _, _, _, _, _, _⟩ := hrun0
            exact ((judgeFrames_rulesJ env).annot_syntax hann0 hfv0 hlb0).1
          have hwsTy : Expr.WScoped spec.nP ty :=
            uInstPisWith_wscoped_real (fun a ha => by
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
              simp only [Expr.WScoped]; exact ⟨List.mem_range.mp hk, trivial⟩)
              ((Expr.WScoped.of_not_hasFvar hfvM).mono (Nat.zero_le spec.nP)) hty
          have hdenLift := denoteMeta_weaken_top_iter u₂Raw.mp.base2.acval_closed hwsTy
            (by simpa using hdenTy) mm
          rw [hTysGet, hty]; dsimp only; rw [hdenLift]; rfl
        · intro ρp hs hρp hhsLen
          cases hty : uInstPisWith (uNestPhs spec.nP) memM.cv.type with
          | none => rw [hTysGet, hty]
          | some ty =>
            obtain ⟨cvM, capsM, hfM, hRψM⟩ := hrd mm hmm
            rw [hmemMEq, hfindMemC mm hmm memM hmemM] at hfM
            obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfM)
            obtain ⟨taM, abM, hdenM, _, _, _, _⟩ := hRψM ψ
            obtain ⟨pdsM, bodyM, hpdsLen, htaEq, hdenTy⟩ :=
              denoteMeta_uInstPisWith_phs_exists spec.nP 0 hdenM (by simpa [uNestPhs] using hty)
            have hfvM : memM.cv.type.hasFvar = false := by
              obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok mm hmm
              obtain rfl := Option.some.inj (hmemM.symm.trans hget0)
              obtain ⟨_, _, _, _, hlb0, hfv0, hann0, _, _, _, _, _, _⟩ := hrun0
              exact ((judgeFrames_rulesJ env).annot_syntax hann0 hfv0 hlb0).1
            have hwsTy : Expr.WScoped spec.nP ty :=
              uInstPisWith_wscoped_real (fun a ha => by
                obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
                simp only [Expr.WScoped]; exact ⟨List.mem_range.mp hk, trivial⟩)
                ((Expr.WScoped.of_not_hasFvar hfvM).mono (Nat.zero_le spec.nP)) hty
            have hdenLift := denoteMeta_weaken_top_iter u₂Raw.mp.base2.acval_closed hwsTy
              (by simpa using hdenTy) mm
            rw [hTysGet, hty]; dsimp only; rw [hdenLift, Option.getD_some]
            have hHTget : (HoleTys B ψ).getD mm default =
                (mkPisAV ((B.abSyn mm ψ).drop spec.nP) (.sort (B.wSort ψ))).liftN mm 0 := by
              have hmmSpec : mm < spec.members.length := hmm
              unfold HoleTys
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmmSpec]; rfl
            rw [hHTget, interp_liftN, interp_liftN,
              show shiftE mm 0 (consList hs ρp) = ρp by rw [← hhsLen, shiftE_consList]]
            -- Prove `interp V ρp bodyM = interp V ρp (mkPisAV ((B.abSyn mm ψ).drop spec.nP) (.sort (B.wSort ψ)))`
            obtain ⟨mem1, hmem1, hdenM0, _, hEqM0, _, _, _, _, _, hEqSyn0⟩ := B.mem_reads mm hmm ψ
            obtain rfl := Option.some.inj (hmemM.symm.trans hmem1)
            obtain ⟨mem2, _, hmem2, _, _, hlenS, hbitsS, _⟩ := B.syn_reads mm hmm ψ
            obtain rfl := Option.some.inj (hmemM.symm.trans hmem2)
            have hresM : memM.cv.type.constsResolve env = true := by
              obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok mm hmm
              obtain rfl := Option.some.inj (hmemM.symm.trans hget0)
              obtain ⟨_, _, _, _, _, _, _, _, hres0, _, _, _, _⟩ := hrun0
              exact hres0
            have hdenM2 : denoteMeta u₂Raw.mp.base2.acval envC ψ 0 memM.cv.type = some (B.taMem mm ψ) := by
              have hdenM1 : denoteMeta u₁.mp.base2.acval env₁ ψ 0 memM.cv.type = some (B.taMem mm ψ) := by
                rw [hac₁]
                exact denoteMeta_consInfos_mono
                  (spec.members.map UniformBlockSpec.memberInfo)
                  (spec.members.map fun x => (x.cv.name, realFormerLeaf B C (memberIdx spec x)))
                  (by simp [List.map_map, Function.comp_def, memberInfo_name])
                  (fun ci hci => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hci; exact h.names_fresh _ (memberInfo_mem_blockInfos hx))
                  hndMemInfos
                  (fun ci hci tbl hh => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hci; exact nomatch hh)
                  ψ 0 (constsBound_of_constsResolve _ hresM) hdenM0
              have hcbM₁ : ConstsBound env₁ memM.cv.type := hres01 hresM
              exact hmono12 ψ 0 memM.cv.type _ hcbM₁ hdenM1
            have htaM_eq : taM = B.taMem mm ψ := Option.some.inj (hdenM.symm.trans hdenM2)
            let as := Semantics.frameIdx spec.nP ρp
            let ρ₀ := shiftE spec.nP 0 ρp
            have hcons : consList as ρ₀ = ρp := consList_frameIdx spec.nP ρp
            have hsatSyn : Sat V (((B.abSyn mm ψ).take spec.nP).map (·.2.2)).reverse ρp :=
              (B.params_agree mm hmm ψ ρp).mp hρp
            have hspSyn : SpineFit ρ₀ (((B.abSyn mm ψ).take spec.nP).map (·.2.2)) as := by
              have h1 := spineFit_frameIdx_of_sat hsatSyn
              have hl : (((B.abSyn mm ψ).take spec.nP).map (·.2.2)).length = spec.nP := by simp [hlenS]
              simpa only [hl] using h1
            have hpiEq : interp V ρ₀ (mkPisAV pdsM bodyM) =
                interp V ρ₀ (mkPisAV ((B.abSyn mm ψ).take spec.nP ++ (B.abSyn mm ψ).drop spec.nP) (.sort (B.wSort ψ))) := by
              rw [List.take_append_drop, ← htaEq, htaM_eq, hEqM0 ρ₀, hEqSyn0 ρ₀]
            have hinv := (mkPisAV_eq_mkPisAV_sort_inv (by simp [hpdsLen, hlenS])
              (fun d hd => by rw [List.take_append_drop] at hd; exact hbitsS d hd) hpiEq).1 as hspSyn
            simpa only [hcons] using hinv.2
      refine ⟨hlenPar ψ, hnfLen, C.abCur c j ψ, Tys, hdenCan₂, habLen, hTysLen, ?_, ?_⟩
      · intro mm hmm
        obtain ⟨memM, hmemM, hmemMEq, htyRead, hInterpEq⟩ := hTysProps mm hmm
        refine ⟨memM.cv, memM.caps, hmemMEq ▸ hfindMemC mm hmm memM hmemM, htyRead, fun ρp X hρp hX => ?_⟩
        rw [hInterpEq ρp _ hρp (by simp)]
        obtain ⟨_, hIdEq⟩ := extractCompIdxsOk u h B u₁D hacD ψ ρp hρp
        have hSatΔ : Sat V (Δh B ψ) (D.frame ψ ρp X) := by
          have hFr : D.frame ψ ρp X =
              consList ((List.range spec.members.length).map fun m =>
                holeFam ρp (IdsMem B m ψ) fun vs => SetTheory.app (X m) (tupW (uComp spec m ψ) vs)) ρp := by
            unfold LfpDatum.frame LfpDatum.holeVal; dsimp only [D, blockLfpDatum]
            congr 1; apply List.map_congr_left; intro m hm; have hmLt := List.mem_range.mp hm
            rw [IdssMem_getD B hmLt ψ, usOf_getD spec hmLt ψ]
          rw [hFr]
          refine sat_Δh_of_inTupleSpace h B hρp (fun m hm => ?_) hIdEq
          have hXm := hX m hm; dsimp only [LfpDatum.idx, D, blockLfpDatum] at hXm
          rwa [usOf_getD spec hm ψ, IdssMem_getD B hm ψ] at hXm
        have hEntry := hSatΔ (D.k - 1 - mm) ((HoleTys B ψ).getD mm default) (by
          unfold Δh
          rw [List.getElem?_append_left (by rw [List.length_reverse, hHTLen]; omega),
            List.getElem?_reverse (by rw [hHTLen]; omega)]
          have hpos : (HoleTys B ψ).length - 1 - (D.k - 1 - mm) = mm := by rw [hHTLen]; omega
          rw [hpos, getD_eq_of_lt (by rw [hHTLen]; exact hmm), List.getElem?_eq_getElem (by rw [hHTLen]; exact hmm)])
        have hvalEq : D.frame ψ ρp X (D.k - 1 - mm) = D.holeVal ψ ρp X mm := by
          unfold LfpDatum.frame; exact consList_range_map_get _ ρp D.k mm hmm
        have hshEq : (fun j => D.frame ψ ρp X (j + (D.k - 1 - mm) + 1)) =
            consList ((List.range mm).map (D.holeVal ψ ρp X)) ρp := by
          funext i
          by_cases him : i < mm
          · have h1 := consList_range_map_get (D.holeVal ψ ρp X) ρp D.k (mm - 1 - i) (by omega)
            have h2 := consList_range_map_get (D.holeVal ψ ρp X) ρp mm (mm - 1 - i) (by omega)
            unfold LfpDatum.frame
            rw [show i + (D.k - 1 - mm) + 1 = D.k - 1 - (mm - 1 - i) by omega, h1,
              show mm - 1 - (mm - 1 - i) = i by omega] at *
            exact h2.symm
          · unfold LfpDatum.frame
            rw [consList_get_ge _ ρp (i + (D.k - 1 - mm) + 1) (by simp; omega),
              consList_get_ge _ ρp i (by simp; omega)]
            simp only [List.length_map, List.length_range]
            congr 1; omega
        rw [hvalEq, hshEq] at hEntry
        exact hEntry
      · have hSatIff : ∀ σ : Nat → V, Sat V (D.params ψ ++ Tys).reverse σ ↔ Sat V (Δh B ψ) σ := fun σ => by
          have h1 := sat_append_congr_right (hTysLen.trans hHTLen.symm) (fun mm ρp hs hmm hρp hhsLen => by
            obtain ⟨_, _, _, _, hEq⟩ := hTysProps mm (by omega)
            exact hEq ρp hs hρp hhsLen) σ
          simpa only [Δh, D, blockLfpDatum, List.reverse_append] using h1
        exact fieldsEqOn_congr_ctx hSatIff hFeqOn
  -- 6. Assemble `LfpOwn`
  have hown : LfpOwn envC D := by
    have hcont : ∀ c, c < D.k → ∀ mem, spec.members[c]? = some mem →
        uNestContainer envC mem.cv.name = some (spec.nP, mem.ctors.map fun ct => (ct.cv, ct.nF)) := by
      intro c hc mem hmem
      have hmemIn : mem ∈ spec.members := List.mem_of_getElem? hmem
      obtain ⟨_, hnP, hcapsCtors, _, _⟩ := h.members_caps_ok mem hmemIn
      unfold uNestContainer
      rw [hfindMemC c hc mem hmem]
      have hfilt : mem.caps.ctors.filterMap (uCtorLook envC.find? mem.cv.name) =
          mem.ctors.map fun ct => (ct.cv, spec.nP, ct.nF) := by
        rw [hcapsCtors]
        have go : ∀ (j0 : Nat) (cs : List (UniformCtorSpec md)),
            (∀ k ct, cs[k]? = some ct → mem.ctors[j0 + k]? = some ct) →
            (cs.map (·.cv.name)).filterMap (uCtorLook envC.find? mem.cv.name) =
              cs.map fun ct => (ct.cv, spec.nP, ct.nF) := by
          intro j0 cs
          induction cs generalizing j0 with
          | nil => intro _; rfl
          | cons ct cs ih =>
            intro hget
            have hct0 : mem.ctors[j0]? = some ct := by simpa using hget 0 ct rfl
            have hj0 : j0 < mem.ctors.length := (List.getElem?_eq_some_iff.mp hct0).1
            have hflat0 : (c, j0, ct) ∈ spec.flatCtors := mem_flatCtors_iff.mpr ⟨mem, hmem, hct0⟩
            obtain ⟨mem', _, _, hmem', _, _, _, hctors⟩ := h.ctors_ok c hc
            obtain rfl := Option.some.inj (hmem.symm.trans hmem')
            obtain ⟨ct', _, _, cbody, _, _, _, _, _, hct', _, _, hstrip, hresid, _⟩ := hctors j0 hj0
            obtain rfl := Option.some.inj (hct0.symm.trans hct')
            simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hresid
            have hlook : uCtorLook envC.find? mem.cv.name ct.cv.name = some (ct.cv, spec.nP, ct.nF) := by
              unfold uCtorLook
              rw [hfindCtorC _ hflat0, Option.bind_some]
              exact uCtorEntry_self rfl hstrip hresid.1.1
            simp only [List.map_cons, List.filterMap_cons, hlook]
            congr 1
            exact ih (j0 + 1) fun k ct1 hk => by
              simpa [show j0 + 1 + k = j0 + (k + 1) by omega] using hget (k + 1) ct1 hk
        exact go 0 mem.ctors fun k ct hk => by simpa using hk
      dsimp only; rw [hfilt]
      cases hcs : mem.ctors with
      | nil => simp [uNestPick, hnP]
      | cons ct0 rest => simp [uNestPick, List.map_map, Function.comp_def]
    have hlvlNodup : ∀ c, c < D.k → ∀ mem, spec.members[c]? = some mem → mem.cv.levelParams.Nodup := by
      have hlp_nodup : ∀ (lps : List LevelParam), Ix.Kernel.LevelParam.nodup lps = true → lps.Nodup := by
        intro lps
        induction lps with
        | nil => intro _; exact List.nodup_nil
        | cons p ps ih =>
          intro hnd
          simp only [Ix.Kernel.LevelParam.nodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
          exact List.nodup_cons.mpr ⟨(fun hm => by
            have hc : ps.contains p = true := by simp [hm]
            rw [hc] at hnd; exact nomatch hnd.1), ih hnd.2⟩
      intro c hc mem hmem
      obtain ⟨mem0, _, _, _, _, _, hget0, _, _, hrun0, _⟩ := h.formers_ok c hc
      obtain rfl := Option.some.inj (hmem.symm.trans hget0)
      obtain ⟨_, _, _, hndLp, _, _, _, _, _, _, _, _, _⟩ := hrun0
      exact hlp_nodup _ hndLp
    refine
      { ctors := fun c hc => by
          obtain ⟨mem, hmem, hmemEq⟩ := hDmember c hc
          have hgetM : spec.members.getD c default = mem := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
          refine ⟨spec.nP, mem.ctors.map fun ct => (ct.cv, ct.nF), hmemEq ▸ hcont c hc mem hmem,
            by dsimp only [D, blockLfpDatum]; rw [hgetM]; simp, fun j hj => ?_⟩
          have hjMem : j < mem.ctors.length := by simpa using hj
          have hct : mem.ctors[j]? = some (mem.ctors[j]) := List.getElem?_eq_getElem hjMem
          have hflat : (c, j, mem.ctors[j]) ∈ spec.flatCtors := mem_flatCtors_iff.mpr ⟨mem, hmem, hct⟩
          have hnameEq : D.ctorName c j = (mem.ctors[j]).cv.name := by
            dsimp only [D, blockLfpDatum]; rw [hgetM, List.getD_eq_getElem?_getD, hct]; rfl
          simpa only [hnameEq, List.getElem_map] using hfindCtorC _ hflat
        noCtors := fun c hc nP' hnc => by
          obtain ⟨mem, hmem, hmemEq⟩ := hDmember c hc
          rw [hmemEq, hcont c hc mem hmem, Option.some.injEq, Prod.mk.injEq] at hnc
          obtain ⟨rfl, _⟩ := hnc
          refine ⟨mem.cv, mem.caps, hmemEq ▸ hfindMemC c hc mem hmem, hlvlNodup c hc mem hmem, hlenPar, fun mm hmm => ?_⟩
          obtain ⟨memM, hmemM, hmemMEq⟩ := hDmember mm hmm
          exact ⟨memM.cv, memM.caps, hmemMEq ▸ hfindMemC mm hmm memM hmemM,
            (h.member_lps memM (List.mem_of_getElem? hmemM)).trans
              (h.member_lps mem (List.mem_of_getElem? hmem)).symm⟩
        lvlNodup := fun c hc => by
          obtain ⟨mem, hmem, hmemEq⟩ := hDmember c hc
          exact ⟨mem.cv, mem.caps, hmemEq ▸ hfindMemC c hc mem hmem, hlvlNodup c hc mem hmem⟩
        ctorConcl := fun c hc j hj => by
          obtain ⟨mem, ct, hmem, hct, hflat, hctEq⟩ := hDctor c hc j hj
          have hjMem : j < mem.ctors.length := (List.getElem?_eq_some_iff.mp hct).1
          obtain ⟨mem', _, _, hmem', _, _, _, hctors⟩ := h.ctors_ok c hc
          obtain rfl := Option.some.inj (hmem.symm.trans hmem')
          obtain ⟨ct', _, cbs, cbody, _, _, _, _, _, hct', _, _, hstrip, hresid, _⟩ := hctors j hjMem
          obtain rfl := Option.some.inj (hct.symm.trans hct')
          simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hresid
          have hmemEq : D.member c = mem.cv.name := by
            obtain ⟨mem0, hmem0, hEq0⟩ := hDmember c hc
            obtain rfl := Option.some.inj (hmem.symm.trans hmem0)
            exact hEq0
          have hlpsC : ct.cv.levelParams = spec.lps := h.ctor_lps _ hflat
          refine ⟨ct.cv, spec.nP, ct.nF, hctEq ▸ hfindCtorC _ hflat, cbs, cbody.getAppArgs, ?_, ?_⟩
          · have hrebuilt : Expr.mkAppN (.const (D.member c) (ct.cv.levelParams.map .param)) cbody.getAppArgs = cbody := by
              rw [hmemEq, hlpsC, ← hresid.1.1]; exact Expr.mkAppN_getApp cbody
            rwa [hrebuilt]
          · intro ψ
            obtain ⟨mem1, hmem1, _, _, _, hlenM, _⟩ := B.mem_reads c hc ψ
            obtain rfl := Option.some.inj (hmem.symm.trans hmem1)
            have hidsLen : (D.ids c ψ).length = mem.nIdx := by
              dsimp only [D, blockLfpDatum]; rw [IdssMem_getD B hc ψ]; simp [IdsMem, hlenM]
            rw [hresid.1.2, hidsLen]
        capsCtors := fun c hc cv caps hf => by
          obtain ⟨mem, hmem, hmemEq⟩ := hDmember c hc
          rw [hmemEq, hfindMemC c hc mem hmem] at hf
          obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
          obtain ⟨_, hnP, hcapsCtors, _, _⟩ := h.members_caps_ok mem (List.mem_of_getElem? hmem)
          have hgetM : spec.members.getD c default = mem := by rw [List.getD_eq_getElem?_getD, hmem]; rfl
          refine ⟨by dsimp only [D, blockLfpDatum]; rw [hcapsCtors, hgetM]; simp,
            fun j hj => by
              dsimp only [D, blockLfpDatum] at hj ⊢
              rw [hgetM] at hj ⊢
              rw [hcapsCtors, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl,
            fun ψ => (hlenPar ψ).trans hnP.symm⟩
        formerSort := fun c hc cv caps hf => by
          obtain ⟨mem, hmem, hmemEq⟩ := hDmember c hc
          rw [hmemEq, hfindMemC c hc mem hmem] at hf
          obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
          obtain ⟨mem0, synTy, _, bsSyn, sSyn, _, hmem0, _, _, hrun0, hdisj, hsynStrip, hsSyn, _⟩ :=
            h.formers_ok c hc
          obtain rfl := Option.some.inj (hmem.symm.trans hmem0)
          obtain ⟨_, hnP, _, _, _⟩ := h.members_caps_ok mem (List.mem_of_getElem? hmem)
          obtain ⟨_, _, _, _, hlb0, hfv0, hann0, hlpsDef0, _, _, _, _, _⟩ := hrun0
          have hfvM : mem.cv.type.hasFvar = false :=
            ((judgeFrames_rulesJ env).annot_syntax hann0 hfv0 hlb0).1
          have hlpsM : mem.cv.levelParams = spec.lps := h.member_lps mem (List.mem_of_getElem? hmem)
          have hlpsSyn : synTy.allLevelParamsDefined spec.lps = true := by
            rcases hdisj with rfl | ⟨_, _, _, hrunS, _⟩
            · exact hlpsM ▸ hlpsDef0
            · obtain ⟨_, _, _, _, _, _, _, hlpsDefS, _, _, _, _, _⟩ := hrunS
              exact hlpsM ▸ hlpsDefS
          have hwSyn : ∀ ψ, Level.eval ψ sSyn = D.w ψ := fun ψ => by
            have hsDef : sSyn.allParamsDefined spec.lps = true :=
              Expr.allLevelParamsDefined_stripPis_body (spec.nP + mem.nIdx) hsynStrip hlpsSyn
            dsimp only [D, blockLfpDatum]
            rw [B.wSort_eq, ← hsSyn (restrictLP spec.lps ψ), level_eval_restrictLP ψ hsDef]
          have hid : ∀ ψ, (D.ids c ψ).length = mem.nIdx := fun ψ => by
            obtain ⟨mem1, hmem1, _, _, _, hlenM, _⟩ := B.mem_reads c hc ψ
            obtain rfl := Option.some.inj (hmem.symm.trans hmem1)
            dsimp only [D, blockLfpDatum]; rw [IdssMem_getD B hc ψ]; simp [IdsMem, hlenM]
          have hdisj' : mem.cv.type = synTy ∨
              ((∀ j, mem.cv.type.piBinders.2 ≠ .bvar j) ∧
               (∀ s₀, mem.cv.type.piBinders.2 = .sort s₀ →
                  mem.cv.type.piBinders.1.length = spec.nP + mem.nIdx ∧
                  ∀ φ : LevelParam → Nat, Level.eval φ s₀ = Level.eval φ sSyn)) := by
            rcases hdisj with heq | ⟨hnb, hsg, _⟩
            · exact Or.inl heq
            · exact Or.inr ⟨hnb, fun s₀ hs₀ =>
                ⟨(hsg s₀ hs₀).1, fun φ => ((hsg s₀ hs₀).2 φ).trans (hsSyn φ).symm⟩⟩
          exact formerSort_of_alias_or_direct hfvM hnP hsynStrip hwSyn hid hdisj' }
  have hndD : D.names.Nodup := hndMem
  have hDlen : D.names.length = D.k := by
    simp [D, blockLfpDatum, UniformBlockSpec.memberNames]
  have hall : ∀ mm, mm < D.k → ∀ cv caps,
      envC.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names := by
    intro mm hmm cv caps hf
    obtain ⟨mem, hmem, hmemEq⟩ := hDmember mm hmm
    rw [hmemEq, hfindMemC mm hmm mem hmem] at hf
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
    exact (h.members_caps_ok mem (List.mem_of_getElem? hmem)).1
  have hex : spec.memberNames.reverse.filter (fun n => !D.names.contains n) = [] := by
    rw [List.filter_eq_nil_iff]
    intro n hn
    have hmem : n ∈ D.names := by simpa [D, blockLfpDatum] using hn
    simp [hmem]
  let u₂ : EnvModelU V μ envC := u₂Raw.addLfpEx D hL hst hrd hrdC hndD hDlen hall hown rfl hex
  exact ⟨u₂, D, hext₁.trans hext₂, List.mem_cons_self, hL, rfl, fun _ _ _ _ => rfl⟩

end RealStage2AndRegistration

end Ix.Kernel.Model.Uniform
