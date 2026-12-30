module

public import IxCK.Kernel.Verify.CoreFastThmBlind
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Model.StoreCompanions
public import IxCK.Kernel.Model.StoreFold
public import IxCK.Kernel.Model.BasisCons
public import IxCK.Kernel.Model.Capstone
public import IxCK.Kernel.Model.Iota
public import IxCK.Kernel.Verify.Rename.Frame
public import IxCK.Kernel.Verify.Rename.Model
public import IxCK.Kernel.Model.FoldU
public import IxCK.Kernel.Semantics.WeakenU.Block
import IxCK.Kernel.Model.Inductives.Uniform.BlockSound

set_option maxHeartbeats 2400000

@[expose] public section

/-!
# Partition coherence (`K1–K5`), theorem-value-blind weakening, and multi-leaf gluing

Completes the soundness chain for partitioned checking where assuming leaves install
coherent placeholder values for assumed theorems (e.g. `.thmInfo cv (.sort .zero)`)
while the owning leaf checks and installs the real annotated proof term
(`.thmInfo cv jv`), and every leaf runs `checkDeclTrieFinal` using only syntactic
leaf invariants (no `EnvModelT` and no `ThmValOk` on individual leaves):

1. **Covariant judgement lift (`rulesJND → rulesJ`)**: `JudgementsHom`,
   `DeclRunJ.mapJ_indRoutes`, `DeclRunJ.nd_to_rulesJ_indRoutes`, and
   `foldRulesRoutesND` (preserving `EnvModelT V μ` including full `ThmValOk`).
2. **Symmetric `EnvThmEquiv` congruence & `K1` weakening**:
   `DeclRunJ.congr_thmEquiv_indRoutes` transfers any `rulesJND` declaration run across
   any `EnvThmEquiv env₁ env₂` preserving the exact `added` list (including real
   annotated theorem proofs); composing with existing `DeclRunJ.weaken_indRoutes`
   at `env.eraseThmVals` / `X.eraseThmVals` yields `DeclRunJ.weaken_thmBlind_indRoutes`
   along any `EnvExtThmBlind env X`.
3. **Explicit `K1–K5` coherence laws & `C1–C6` assumed-step preservation**:
   * `K1`: theorem placeholder coherence (`ConstCoherent (.thmInfo cv (.sort .zero)) (.thmInfo cv jv)`);
   * `K2`: native inductive `IndCaps` determination (including default `{}` caps for
     multi-constructor and zero-constructor inductives);
   * `K3`: modeled inductive blocks install default `{}` caps and zero projection tables;
   * `K4`: recursor records agree verbatim (`RecRule` fields including `fire`, `k`, `eta`, `paramsBlind`);
   * `K5`: `Rules.Annot` is environment-free and `ConstCoherent` preserves `ConstantVal`;
   * `advanceAssumed_preserves_envExtThmBlind`: `advanceAssumedListFinal` /
     `installIdempSpec` preserves `EnvExtThmBlind env X` across coherent assumed batches.
4. **Cross-leaf isolation (`Rename`/`Frame` and `.model` keys)**:
   connects `EnvFrame` (`Rename/Frame.lean`) with `EnvExtThmBlind` and proves
   leaf-local `auxKey _ .model` isolation (`twinEnvCompat_of_leaf_invariants`).
5. **Multi-leaf DAG gluing capstone**:
   `PartitionStep`, `PartitionSchedule`, `partition_fold_envModelT`,
   `partition_glued_model_sound`, `partition_no_proof_of_False`, and
   `partition_no_proof_of_Empty` (both on the glued union `X` and on every leaf).
6. **The uniform inductive route**: leaf steps carry `DeclUniformRunJ rulesJND RedND`
   (`checkDeclTrieFinal_step_rulesJND`); `DeclRunJ.weaken_coherent_uniform` transports them
   to the glued environment through `DeclUniformRunJ.weakenU` (`Semantics/WeakenU/Block.lean`)
   at `EnvExtCoherent`, and the glued fold runs on `EnvModelTU` (`Model/FoldU.lean`) with the
   uniform installer's model step `UniformStepSound`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model Ix.Kernel.Rules

universe w

/-! ## Part 1: Covariant judgement morphisms (`JudgementsHom`) and `rulesJND → rulesJ` -/

/-- A covariant morphism between two declaration judgement packages that preserves
stored theorem values identically. -/
structure JudgementsHom (J₁ J₂ : Judgements md) : Prop where
  annot : ∀ {env d e e'}, J₁.annot env d e e' → J₂.annot env d e e'
  infer : ∀ {env d e t}, J₁.infer env d e t → J₂.infer env d e t
  defeq : ∀ {env d a b}, J₁.defeq env d a b → J₂.defeq env d a b
  sort : ∀ {env d t u}, J₁.sort env d t u → J₂.sort env d t u
  isZero : ∀ {u}, J₁.isZero u → J₂.isZero u
  thmValue : ∀ (v v' : Expr md), J₁.thmValue v v' = J₂.thmValue v v'

/-- Every `Red.deltaThm`-free judgement in `rulesJND` embeds into full `Model.rulesJ`. -/
theorem rulesJND_to_rulesJ : JudgementsHom (rulesJND (md := md)) (rulesJ (md := md)) where
  annot := fun h => h
  infer := fun h => inferND_self h
  defeq := fun h => defEqND_self h
  sort := fun h => redND_self h
  isZero := fun h => h
  thmValue := fun _ _ => rfl

namespace Semantics

section MapJ

variable {J₁ J₂ : Judgements md} (hH : JudgementsHom J₁ J₂)
include hH

theorem ConstantValRunJ.mapJ {env : Env md} {cv : ConstantVal md} {type' : Expr md}
    (h : ConstantValRunJ J₁ env cv type') : ConstantValRunJ J₂ env cv type' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, stype, u, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, hH.annot h7, h8, h9, stype, u, hH.infer h10, hH.sort h11⟩

theorem ConstantValCheckJ.mapJ {env : Env md} {cv cv' : ConstantVal md}
    (h : ConstantValCheckJ J₁ env cv cv') : ConstantValCheckJ J₂ env cv cv' := by
  obtain ⟨type', hcv, heq⟩ := h
  exact ⟨type', hcv.mapJ hH, heq⟩

theorem ValueFrontRunJ.mapJ {env : Env md} {cv : ConstantVal md} {value type' value' : Expr md}
    (h : ValueFrontRunJ J₁ env cv value type' value') :
    ValueFrontRunJ J₂ env cv value type' value' := by
  obtain ⟨h1, h2, h3, h4, h5, vtype, h6, h7⟩ := h
  exact ⟨h1, h2, hH.annot h3, h4, h5, vtype, hH.infer h6, hH.defeq h7⟩

theorem NatEqsRunJ.mapJ {env : Env md} {eqs : List (Expr md × Expr md)}
    (h : NatEqsRunJ J₁ env eqs) : NatEqsRunJ J₂ env eqs :=
  fun eq heq => hH.defeq (h eq heq)

theorem DivModCertsJ.mapJ {env : Env md} {c : Key md} {annVal : Expr md} :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      DivModCertsJ J₁ env c annVal stmts proofs → DivModCertsJ J₂ env c annVal stmts proofs
  | _, _, .nil => .nil
  | _, _, .cons hg ha hi hd rest =>
    .cons hg (hH.annot ha) (hH.infer hi) (hH.defeq hd) (DivModCertsJ.mapJ rest)

theorem DivModCertRunJ.mapJ {env env₂ : Env md} {c : Key md} {value' : Expr md}
    (h : DivModCertRunJ J₁ env env₂ c value') : DivModCertRunJ J₂ env env₂ c value' := by
  obtain ⟨hg, proofs, hpg, hcs⟩ := h
  exact ⟨hg, proofs, hpg, hcs.mapJ hH⟩

theorem DeclDefnRunJ.mapJ {env env₂ : Env md} {cv : ConstantVal md} {value : Expr md}
    {hint : ReducibilityHint} (h : DeclDefnRunJ J₁ env cv value hint env₂) :
    DeclDefnRunJ J₂ env cv value hint env₂ := by
  obtain ⟨type', value', hcv, hvf, henv, hnat, hdm⟩ := h
  exact ⟨type', value', hcv.mapJ hH, hvf.mapJ hH, henv,
    fun hn => let ⟨g1, g2, g3⟩ := hnat hn; ⟨g1, g2, g3.mapJ hH⟩,
    fun hd => (hdm hd).mapJ hH⟩

theorem DeclThmRunJ.mapJ {env env₂ : Env md} {cv : ConstantVal md} {value : Expr md}
    (h : DeclThmRunJ J₁ env cv value env₂) : DeclThmRunJ J₂ env cv value env₂ := by
  obtain ⟨type', value', hcv, ⟨stype, u, hi, hs, hz⟩, hvf, henv⟩ := h
  refine ⟨type', value', hcv.mapJ hH, ⟨stype, u, hH.infer hi, hH.sort hs, hH.isZero hz⟩,
    hvf.mapJ hH, ?_⟩
  rw [← hH.thmValue value value']; exact henv

theorem DeclOpaqueRunJ.mapJ {env env₂ : Env md} {cv : ConstantVal md} {value : Expr md}
    (h : DeclOpaqueRunJ J₁ env cv value env₂) : DeclOpaqueRunJ J₂ env cv value env₂ := by
  obtain ⟨type', value', hcv, hvf, henv⟩ := h
  exact ⟨type', value', hcv.mapJ hH, hvf.mapJ hH, henv⟩

theorem DeclAxiomRunJ.mapJ {env env₂ : Env md} {cv : ConstantVal md}
    (h : DeclAxiomRunJ J₁ env cv env₂) : DeclAxiomRunJ J₂ env cv env₂ := by
  rcases h with hqs | ⟨type', hcv, hrest⟩
  · exact Or.inl hqs
  · exact Or.inr ⟨type', hcv.mapJ hH, hrest⟩

theorem DefEqListJ.mapJ {env : Env md} {d : Nat} :
    ∀ {as bs : List (Expr md)}, DefEqListJ J₁ env d as bs → DefEqListJ J₂ env d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨hH.defeq h1, DefEqListJ.mapJ h2⟩

theorem TypedListJ.mapJ {env : Env md} {d : Nat} :
    ∀ {as bs : List (Expr md)}, TypedListJ J₁ env d as bs → TypedListJ J₂ env d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨ty, hi, hd⟩, h2⟩ => ⟨⟨ty, hH.infer hi, hH.defeq hd⟩, TypedListJ.mapJ h2⟩

theorem IotaRunsJ.mapJ {envSelf : Env md} {depth : Nat}
    {idxL idxR domL domR preL preR lamL lamR : List (Expr md)}
    {rhsS rhsApplied alphaS lhsS : Expr md}
    (h : IotaRunsJ J₁ envSelf depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS) :
    IotaRunsJ J₂ envSelf depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨tl, h6a, h6b⟩, ⟨tr, h7a, h7b⟩⟩ := h
  exact ⟨h1.mapJ hH, h2.mapJ hH, h3.mapJ hH, h4.mapJ hH, hH.defeq h5,
    ⟨tl, hH.infer h6a, hH.defeq h6b⟩, ⟨tr, hH.infer h7a, hH.defeq h7b⟩⟩

theorem MemberValRunJ.mapJ {env' : Env md} {blockNames : List (Key md)} {cv cvA : ConstantVal md}
    (h : MemberValRunJ J₁ env' blockNames cv cvA) : MemberValRunJ J₂ env' blockNames cv cvA := by
  obtain ⟨type', hcv, hrest⟩ := h
  exact ⟨type', hcv.mapJ hH, hrest⟩

theorem IndMembersRunJ.mapJ {blockNames : List (Key md)} {caps : IndCaps md} :
    ∀ {env' env₂ : Env md} {cs : List (ConstantInfo md)},
      IndMembersRunJ J₁ blockNames caps env' cs env₂ →
      IndMembersRunJ J₂ blockNames caps env' cs env₂
  | _, _, [], h => h
  | _, _, ci :: _, ⟨cvA, hmv, hrest⟩ => by
    refine ⟨cvA, hmv.mapJ hH, ?_⟩
    cases ci with
    | indInfo _ _ => exact IndMembersRunJ.mapJ hrest
    | ctorInfo _ _ _ => exact IndMembersRunJ.mapJ hrest
    | _ => exact hrest

theorem ProvisionRecsRunJ.mapJ {blockNames : List (Key md)} :
    ∀ {envAcc envSelf : Env md} {recs : List (ConstantInfo md)}
      {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      ProvisionRecsRunJ J₁ blockNames envAcc recs envSelf checked →
      ProvisionRecsRunJ J₂ blockNames envAcc recs envSelf checked
  | _, _, [], _, h => h
  | _, _, _ :: _, _, ⟨cvA, mI, rP, rules, rest', hci, hmv, hrest, hchk⟩ =>
    ⟨cvA, mI, rP, rules, rest', hci, hmv.mapJ hH, ProvisionRecsRunJ.mapJ hrest, hchk⟩

theorem IotaThmRunJ.mapJ {env' envSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP j : Nat} {r : RecRule md}
    {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    (h : IotaThmRunJ J₁ env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA) :
    IotaThmRunJ J₂ env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA := by
  obtain ⟨cvt, fvs, tbody, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP, crest2, ldoms, lrest,
    g1, g2, g3, g4, g5, g6, ldomsL, lrest2, k1, k2, k3⟩ := h
  exact ⟨cvt, fvs, tbody, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP, crest2, ldoms, lrest,
    g1, g2, g3, g4, g5, g6, ldomsL, lrest2, k1, k2.mapJ hH, k3.mapJ hH⟩

theorem IotaThmNRunJ.mapJ {env' envSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP j : Nat} {r : RecRule md}
    {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    {lvls : List Level} {pins : List (Expr md)}
    (h : IotaThmNRunJ J₁ env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins) :
    IotaThmNRunJ J₂ env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins := by
  obtain ⟨hnest, cvt, fvs, tbody, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP, crestP, xFvsP, ldoms,
    g1, g2, g3, g4, g5, ldomsL, lrest2, k1, k2, k3⟩ := h
  exact ⟨hnest, cvt, fvs, tbody, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP, crestP, xFvsP, ldoms,
    g1, g2, g3, g4, g5, ldomsL, lrest2, k1, k2.mapJ hH, k3.mapJ hH⟩

theorem IotaRuleRunJ.mapJ {env' envSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP j : Nat} {r r' : RecRule md}
    (h : IotaRuleRunJ J₁ env' envSelf f cvName lps tyA mI rP j r r') :
    IotaRuleRunJ J₂ env' envSelf f cvName lps tyA mI rP j r r' := by
  obtain ⟨cvj, cnP, cnF, rhsA, h1, h2, h3, h4, h5, h6, h7, h8, ⟨t', h9⟩, fire, h10, hbr⟩ := h
  refine ⟨cvj, cnP, cnF, rhsA, h1, h2, h3, h4, hH.annot h5, h6, h7, h8, ⟨t', hH.infer h9⟩, fire, h10, ?_⟩
  rcases hbr with ⟨hp, hf, hthm⟩ | ⟨hp, lvls, pins, hf, hthm⟩
  · exact Or.inl ⟨hp, hf, hthm.mapJ hH⟩
  · exact Or.inr ⟨hp, lvls, pins, hf, hthm.mapJ hH⟩

theorem IotaRulesRunJ.mapJ {env' envSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP : Nat} :
    ∀ {j : Nat} {rs out : List (RecRule md)},
      IotaRulesRunJ J₁ env' envSelf f cvName lps tyA mI rP j rs out →
      IotaRulesRunJ J₂ env' envSelf f cvName lps tyA mI rP j rs out
  | _, [], _, h => h
  | _, _ :: _, _, ⟨r', rest', h1, h2, h3⟩ => ⟨r', rest', h1.mapJ hH, IotaRulesRunJ.mapJ h2, h3⟩

theorem IndRecsFoldRunJ.mapJ {blockNames : List (Key md)} {envBase envSelf : Env md} :
    ∀ {acc out : Env md} {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      IndRecsFoldRunJ J₁ blockNames envBase envSelf acc checked out →
      IndRecsFoldRunJ J₂ blockNames envBase envSelf acc checked out
  | _, _, [], h => h
  | _, _, _ :: _, ⟨rules', h1, h2⟩ => ⟨rules', h1.mapJ hH, IndRecsFoldRunJ.mapJ h2⟩

theorem IndRecsRunJ.mapJ {blockNames : List (Key md)} {env₂ env₃ : Env md}
    {recs : List (ConstantInfo md)} (h : IndRecsRunJ J₁ blockNames env₂ recs env₃) :
    IndRecsRunJ J₂ blockNames env₂ recs env₃ := by
  rcases h with h0 | ⟨hne, heq, envSelf, checked, hprov, hfold⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hne, heq, envSelf, checked, hprov.mapJ hH, hfold.mapJ hH⟩

theorem DeclIndRunJ.mapJ {env env₂ : Env md} {block : List (ConstantInfo md)}
    (h : DeclIndRunJ J₁ env block env₂) : DeclIndRunJ J₂ env block env₂ := by
  obtain ⟨hsplit, envM, hmem, hrecs⟩ := h
  exact ⟨hsplit, envM, hmem.mapJ hH, hrecs.mapJ hH⟩

theorem FormerStoredJ.mapJ {env : Env md} {nIdx : Nat} {cvTa₀ cvTa cvS : ConstantVal md}
    (h : FormerStoredJ J₁ env nIdx cvTa₀ cvTa cvS) : FormerStoredJ J₂ env nIdx cvTa₀ cvTa cvS := by
  rcases h with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, hH.defeq h2, h3⟩

theorem SumIndRunJ.mapJ {env envI : Env md} {p p' : InductiveShape md}
    {capsOf : InductiveShape md → IndCaps md} {cvTa : ConstantVal md}
    (h : SumIndRunJ J₁ env p capsOf envI cvTa p') :
    SumIndRunJ J₂ env p capsOf envI cvTa p' := by
  obtain ⟨cvTa₀, s, bs, cvS, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨cvTa₀, s, bs, cvS, h1.mapJ hH, ?_, h3, h4.mapJ hH, h5, h6⟩
  rcases h2 with rfl | ⟨ty, hty⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ty, hty.mapJ hH⟩

theorem FieldSortsJ.mapJ {env : Env md} {isProp large : Bool} {s : Level} {nP n : Nat}
    {fvs idxArgs : List (Expr md)} {sorts : List Level}
    (h : FieldSortsJ J₁ env isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ J₂ env isProp large s nP fvs idxArgs n sorts := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, h1, h2, h3, h4, h5, h6⟩ := h.2 i hi
  exact ⟨fv, ty, u, h1, h2, hH.infer h3, hH.sort h4, h5, h6⟩

theorem StructDomsJ.mapJ {env : Env md} {off n : Nat} {fvs doms : List (Expr md)}
    (h : StructDomsJ J₁ env off fvs doms n) : StructDomsJ J₂ env off fvs doms n := by
  intro i hi
  obtain ⟨a, b, h1, h2, h3⟩ := h i hi
  exact ⟨a, b, h1, h2, hH.defeq h3⟩

theorem SharedStructDomsJ.mapJ {env : Env md} {fvs tfvs : List (Expr md)} {n : Nat}
    (h : SharedStructDomsJ J₁ env fvs tfvs n) : SharedStructDomsJ J₂ env fvs tfvs n := by
  intro i hi
  obtain ⟨a, b, a', h1, h2, h3, h4, h5⟩ := h i hi
  exact ⟨a, b, a', h1, h2, h3, hH.defeq h4, h5⟩

theorem SumCtorRunJ.mapJ {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvC : ConstantVal md}
    {nF : Nat} {cvTa cvCa : ConstantVal md} {sorts : List Level}
    (h : SumCtorRunJ J₁ env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    SumCtorRunJ J₂ env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨⟨cvCa₀, h0, hbr⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    h1, h2, hdoms, h3, h4, h5, h6, h7⟩ := h
  refine ⟨⟨cvCa₀, h0.mapJ hH, ?_⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    h1, h2, ?_, h3, h4, h5, h6, h7.mapJ hH⟩
  · rcases hbr with rfl | ⟨ty', hty'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty', hty'.mapJ hH⟩
  · rcases hdoms with hd | hd
    · exact Or.inl (hd.mapJ hH)
    · exact Or.inr (hd.mapJ hH)

theorem SumCtorsRunJ.mapJ {env₀ env : Env md} {T : Key md} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md}
    {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (h : SumCtorsRunJ J₁ env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    SumCtorsRunJ J₂ env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  refine ⟨h.1, h.2.1, fun j c cA h1 h2 => ?_⟩
  obtain ⟨hnf, sorts, hs, hc⟩ := h.2.2 j c cA h1 h2
  exact ⟨hnf, sorts, hs, hc.mapJ hH⟩

theorem NativeRecRunJ.mapJ {env : Env md} {p : NativeParts md} {cvTa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)} {cvRa : ConstantVal md} {rhss : List (Expr md)}
    (h : NativeRecRunJ J₁ env p cvTa ctorsA cvRa rhss) :
    NativeRecRunJ J₂ env p cvTa ctorsA cvRa rhss := by
  obtain ⟨h1, h2, cvRi, recTy, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, cvRi, recTy, h3.mapJ hH, h4, h5, h6, h7, h8, hH.defeq h9, h10, h11⟩

theorem RecStoredJ.mapJ {env : Env md} {p : NativeParts md} {cvRg : ConstantVal md}
    {rhsG : List (Expr md)} {cvRa : ConstantVal md} {rhss : List (Expr md)}
    (h : RecStoredJ J₁ env p cvRg rhsG cvRa rhss) :
    RecStoredJ J₂ env p cvRg rhsG cvRa rhss := by
  rcases h with h1 | ⟨cvRi, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · exact Or.inl h1
  · exact Or.inr ⟨cvRi, h1.mapJ hH, h2, h3, h4, h5, Forall₂.imp (fun _ _ ha => hH.annot ha) h6, h7, h8, h9⟩

theorem NativeRecJ.mapJ {env : Env md} {p : NativeParts md} {cvTa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)} {cvRa : ConstantVal md} {rhss : List (Expr md)}
    (h : NativeRecJ J₁ env p cvTa ctorsA cvRa rhss) :
    NativeRecJ J₂ env p cvTa ctorsA cvRa rhss := by
  obtain ⟨cvRg, rhsG, h1, h2⟩ := h
  exact ⟨cvRg, rhsG, h1.mapJ hH, h2.mapJ hH⟩

theorem DeclNativeRunJ.mapJ {env env₂ : Env md} {p₀ : NativeParts md}
    (h : DeclNativeRunJ J₁ env p₀ env₂) : DeclNativeRunJ J₂ env p₀ env₂ := by
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    h1.mapJ hH, h2, h3.mapJ hH, h4, h5, h6, h7, h8.mapJ hH, h9, h10.mapJ hH, h11, h12⟩

theorem DeclNativeNoRecRunJ.mapJ {env env₂ : Env md} {p₀ : NativeParts md}
    (h : DeclNativeNoRecRunJ J₁ env p₀ env₂) : DeclNativeNoRecRunJ J₂ env p₀ env₂ := by
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    h1.mapJ hH, h2, h3.mapJ hH, h4, h5, h6, h7.mapJ hH, h8, h9, h10⟩

theorem TwinRuleJ.mapJ {env envSelf : Env md} {f : Key md → Key md} {recName : Key md}
    {lps : List LevelParam} {cvW' : ConstantVal md} {mI rP : Nat} {rW rW' rC : RecRule md}
    (h : TwinRuleJ J₁ env envSelf f recName lps cvW' mI rP rW rW' rC) :
    TwinRuleJ J₂ env envSelf f recName lps cvW' mI rP rW rW' rC := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    rhsG, h18, h19, hbr⟩ := h
  refine ⟨h1, h2, h3, h4, hH.annot h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    rhsG, h18, h19, ?_⟩
  rcases hbr with hA | ⟨a1, a2, a3, a4, rty, hrty⟩ | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl ⟨a1, a2, a3, a4, rty, hH.infer hrty⟩)
  · exact Or.inr (Or.inr hC)

theorem DeclRecTwinRunJ.mapJ {env env₂ : Env md} {block : List (ConstantInfo md)}
    (h : DeclRecTwinRunJ J₁ env block env₂) : DeclRecTwinRunJ J₂ env block env₂ := by
  obtain ⟨ws, f, hne, hblk, henv₂, hnd, hfr, hf, hws⟩ := h
  refine ⟨ws, f, hne, hblk, henv₂, hnd, hfr, hf, fun w hw => ?_⟩
  obtain ⟨hc, hlf, hfind, hlps, hmod, ⟨tyG, hw1, hw2, htybr⟩, hlen, hrules⟩ := hws w hw
  refine ⟨hc.mapJ hH, hlf, hfind, hlps, hmod, ⟨tyG, hw1, hw2, ?_⟩, hlen,
    Forall₂.imp (fun _ _ hr => hr.mapJ hH) hrules⟩
  rcases htybr with hA | ⟨a1, a2, a3, a4, sty, hsty⟩ | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl ⟨a1, a2, a3, a4, sty, hH.infer hsty⟩)
  · exact Or.inr (Or.inr hC)

theorem IndRoutesJ.mapJ {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (h : IndRoutesJ J₁ env block nP env₂) : IndRoutesJ J₂ env block nP env₂ := by
  rcases h with ⟨p₀, hp, hN⟩ | hM | ⟨p₀, hp, hNR⟩ | hT
  · exact Or.inl ⟨p₀, hp, hN.mapJ hH⟩
  · exact Or.inr (Or.inl (hM.mapJ hH))
  · exact Or.inr (Or.inr (Or.inl ⟨p₀, hp, hNR.mapJ hH⟩))
  · exact Or.inr (Or.inr (Or.inr (hT.mapJ hH)))

theorem DeclRunJ.mapJ_indRoutes {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ J₁ (IndRoutesJ J₁ env) env d env₂) :
    DeclRunJ J₂ (IndRoutesJ J₂ env) env d env₂ := by
  cases d with
  | defnDecl _ _ _ => exact h.mapJ hH
  | thmDecl _ _ => exact h.mapJ hH
  | opaqueDecl _ _ => exact h.mapJ hH
  | axiomDecl _ => exact h.mapJ hH
  | basisDecl _ => exact h
  | quotDecl k _ => cases k <;> exact h
  | indDecl block nP =>
    simp only [DeclRunJ] at h ⊢
    cases hpin : basisPinHit block with
    | some kind => rw [hpin] at h; exact h
    | none => rw [hpin] at h; exact h.mapJ hH

theorem DeclsRunJ.mapJ_indRoutes {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ J₁ (IndRoutesJ J₁) env ds env') :
    DeclsRunJ J₂ (IndRoutesJ J₂) env ds env' := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.mapJ_indRoutes hH) ih

end MapJ

theorem DeclRunJ.nd_to_rulesJ_indRoutes {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d env₂ :=
  h.mapJ_indRoutes rulesJND_to_rulesJ

/-- Fold `rulesJND` declaration streams directly into `EnvModelT V μ` (with full `ThmValOk`). -/
theorem foldRulesRoutesND {V : Type w} [SetTheory V] {μ : CheckMode}
    {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJND (IndRoutesJ rulesJND) env ds env')
    (h0 : EnvModelT V μ env) : EnvModelT V μ env' :=
  foldRulesRoutes (h.mapJ_indRoutes rulesJND_to_rulesJ) h0

/-- Single-step `rulesJND` preservation of `EnvModelT V μ`. -/
theorem declStep_preservesT_rulesJND {V : Type w} [SetTheory V] {μ : CheckMode}
    {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂)
    (h0 : EnvModelT V μ env) : EnvModelT V μ env₂ :=
  foldRulesRoutesND (.cons h .nil) h0

end Semantics

/-! ## Part 2: Non-`Prop` projection-guard & theorem-value-blind equivalence (`EnvCohEquiv`, `EnvExtCoherent`) -/

section CohEquivCore

/-- For every non-`Prop` structure (`tbl₁.structSort.evalOne ≠ 0`), `Rules.FireSem` is
vacuously true regardless of `tbl.guards` (explaining why assuming leaves can elide
field-sort inference on `Type`-valued structures with zero semantic effect on `Rules`). -/
theorem fireSem_nonProp_guards_irrel {tbl₁ tbl₂ : ProjTable md}
    (hss : tbl₁.structSort = tbl₂.structSort)
    (hnz : tbl₁.structSort.evalOne ≠ 0) (i : Nat) (us : List Level) :
    Rules.FireSem (tbl₁.entry i) us ↔ Rules.FireSem (tbl₂.entry i) us := by
  constructor
  · intro _ hstruct
    have h0 := Level.isEquiv_sound (by simpa [ProjTable.entry, ← hss] using hstruct) (fun _ => 1)
    rw [← Level.evalOne_eq] at h0
    dsimp only [Level.eval] at h0
    exact absurd h0 hnz
  · intro _ hstruct
    have h0 := Level.isEquiv_sound (by simpa [ProjTable.entry] using hstruct) (fun _ => 1)
    rw [← Level.evalOne_eq] at h0
    dsimp only [Level.eval] at h0
    exact absurd h0 hnz

/-- Normalize a projection table's `guards` list to `[]` whenever `structSort.evalOne ≠ 0`
(every non-`Prop` structure). On `Prop` structures (`structSort.evalOne = 0`), leaves `tbl`
unchanged so exact guard matching is preserved. -/
def ProjTable.canonNonPropGuards (tbl : ProjTable md) : ProjTable md :=
  if tbl.structSort.evalOne == 0 then tbl else { tbl with guards := [] }

@[simp] theorem ProjTable.canonNonPropGuards_structName (tbl : ProjTable md) :
    tbl.canonNonPropGuards.structName = tbl.structName := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_levelParams (tbl : ProjTable md) :
    tbl.canonNonPropGuards.levelParams = tbl.levelParams := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_numParams (tbl : ProjTable md) :
    tbl.canonNonPropGuards.numParams = tbl.numParams := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_ctor (tbl : ProjTable md) :
    tbl.canonNonPropGuards.ctor = tbl.ctor := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_numFields (tbl : ProjTable md) :
    tbl.canonNonPropGuards.numFields = tbl.numFields := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_structSort (tbl : ProjTable md) :
    tbl.canonNonPropGuards.structSort = tbl.structSort := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_bodies (tbl : ProjTable md) :
    tbl.canonNonPropGuards.bodies = tbl.bodies := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_off (tbl : ProjTable md) :
    tbl.canonNonPropGuards.off = tbl.off := by
  unfold ProjTable.canonNonPropGuards; split <;> rfl

@[simp] theorem ProjTable.canonNonPropGuards_idemp (tbl : ProjTable md) :
    tbl.canonNonPropGuards.canonNonPropGuards = tbl.canonNonPropGuards := by
  unfold ProjTable.canonNonPropGuards
  by_cases h : (tbl.structSort.evalOne == 0) = true
  · simp [h]
  · simp [h]

theorem ProjTable.canonNonPropGuards_fireSem (tbl : ProjTable md) (i : Nat) (us : List Level) :
    Rules.FireSem (tbl.entry i) us ↔ Rules.FireSem (tbl.canonNonPropGuards.entry i) us := by
  unfold ProjTable.canonNonPropGuards
  by_cases h : (tbl.structSort.evalOne == 0) = true
  · rw [if_pos h]
  · rw [if_neg h]
    have hnz : tbl.structSort.evalOne ≠ 0 := by simpa [beq_iff_eq] using h
    exact fireSem_nonProp_guards_irrel (tbl₁ := tbl) (tbl₂ := { tbl with guards := [] }) rfl hnz i us

theorem ProjTable.canonNonPropGuards_eq_fields {tbl₁ tbl₂ : ProjTable md}
    (h : tbl₁.canonNonPropGuards = tbl₂.canonNonPropGuards) :
    tbl₁.structName = tbl₂.structName ∧
    tbl₁.levelParams = tbl₂.levelParams ∧
    tbl₁.numParams = tbl₂.numParams ∧
    tbl₁.ctor = tbl₂.ctor ∧
    tbl₁.numFields = tbl₂.numFields ∧
    tbl₁.structSort = tbl₂.structSort ∧
    tbl₁.bodies = tbl₂.bodies ∧
    tbl₁.off = tbl₂.off ∧
    (∀ i us, Rules.FireSem (tbl₁.entry i) us ↔ Rules.FireSem (tbl₂.entry i) us) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i us => ?_⟩
  · simpa using congrArg ProjTable.structName h
  · simpa using congrArg ProjTable.levelParams h
  · simpa using congrArg ProjTable.numParams h
  · simpa using congrArg ProjTable.ctor h
  · simpa using congrArg ProjTable.numFields h
  · simpa using congrArg ProjTable.structSort h
  · simpa using congrArg ProjTable.bodies h
  · simpa using congrArg ProjTable.off h
  · exact (tbl₁.canonNonPropGuards_fireSem i us).trans
      (by rw [h]; exact (tbl₂.canonNonPropGuards_fireSem i us).symm)

/-- Canonicalize a `ConstantInfo` for partition coherence: erase stored theorem values
(`.thmInfo cv _ ↦ .thmInfo cv (.bvar 0)`), erase non-semantic definition reducibility hints
(`.defnInfo cv v _ ↦ .defnInfo cv v .opaque`), and erase semantically vacuous `guards` lists
on non-`Prop` projection tables (`ProjTable.canonNonPropGuards`). -/
def ConstantInfo.canonCoherent : ConstantInfo md → ConstantInfo md
  | .thmInfo cv _ => .thmInfo cv (.bvar 0)
  | .defnInfo cv v _ => .defnInfo cv v .opaque
  | .projInfo tbl => .projInfo tbl.canonNonPropGuards
  | c => c

@[simp] theorem ConstantInfo.canonCoherent_toConstantVal (c : ConstantInfo md) :
    c.canonCoherent.toConstantVal = c.toConstantVal := by
  cases c with
  | projInfo tbl =>
    simp only [ConstantInfo.canonCoherent, ConstantInfo.toConstantVal,
      ProjTable.canonNonPropGuards_structName, ProjTable.canonNonPropGuards_levelParams]
  | _ => rfl

@[simp] theorem ConstantInfo.canonCoherent_name (c : ConstantInfo md) :
    c.canonCoherent.name = c.name := by
  simp only [ConstantInfo.name, ConstantInfo.canonCoherent_toConstantVal]

@[simp] theorem ConstantInfo.canonCoherent_isTowerEntry (c : ConstantInfo md) :
    c.canonCoherent.isTowerEntry = c.isTowerEntry := by
  cases c <;> rfl

@[simp] theorem ConstantInfo.canonCoherent_idemp (c : ConstantInfo md) :
    c.canonCoherent.canonCoherent = c.canonCoherent := by
  cases c with
  | projInfo tbl => simp only [ConstantInfo.canonCoherent, ProjTable.canonNonPropGuards_idemp]
  | _ => rfl

@[simp] theorem ConstantInfo.canonCoherent_eraseThmVal (c : ConstantInfo md) :
    c.eraseThmVal.canonCoherent = c.canonCoherent := by
  cases c <;> rfl

@[simp] theorem ConstantInfo.eraseThmVal_canonCoherent (c : ConstantInfo md) :
    c.canonCoherent.eraseThmVal = c.canonCoherent := by
  cases c <;> rfl

/-- Whether `c` is a theorem, definition, or projection table (the three constant kinds
normalized by `ConstantInfo.canonCoherent`). -/
def ConstantInfo.isThmOrProj : ConstantInfo md → Bool
  | .thmInfo _ _ => true
  | .defnInfo _ _ _ => true
  | .projInfo _ => true
  | _ => false

theorem ConstantInfo.canonCoherent_of_nonThmProj {c : ConstantInfo md}
    (h : c.isThmOrProj = false) : c.canonCoherent = c := by
  cases c <;> first | rfl | exact nomatch h

theorem ConstantInfo.canonCoherent_eq_nonThmProj_iff {c c' : ConstantInfo md}
    (hnt : c'.isThmOrProj = false) : c.canonCoherent = c' ↔ c = c' := by
  cases c with
  | thmInfo _ _ =>
    cases c' with
    | thmInfo _ _ | defnInfo _ _ _ | projInfo _ => exact nomatch hnt
    | _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | defnInfo _ _ _ =>
    cases c' with
    | thmInfo _ _ | defnInfo _ _ _ | projInfo _ => exact nomatch hnt
    | _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | projInfo _ =>
    cases c' with
    | thmInfo _ _ | defnInfo _ _ _ | projInfo _ => exact nomatch hnt
    | _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ => exact Iff.rfl

theorem ConstantInfo.canonCoherent_eq_nonThmProj_mp {c c' : ConstantInfo md}
    (h : c.canonCoherent = c') (hnt : c'.isThmOrProj = false) : c = c' :=
  (ConstantInfo.canonCoherent_eq_nonThmProj_iff hnt).mp h

theorem ConstantInfo.canonCoherent_eq_thmInfo_iff {c : ConstantInfo md}
    {cv : ConstantVal md} {v : Expr md} :
    c.canonCoherent = .thmInfo cv v ↔ v = .bvar 0 ∧ ∃ v₀, c = .thmInfo cv v₀ := by
  cases c with
  | thmInfo cv₀ v₀ =>
    constructor
    · intro h; cases h; exact ⟨rfl, v₀, rfl⟩
    · rintro ⟨rfl, _, h⟩; cases h; rfl
  | _ => exact ⟨(fun h => nomatch h), (fun ⟨_, _, h⟩ => nomatch h)⟩

theorem ConstantInfo.canonCoherent_eq_defnInfo_iff {c : ConstantInfo md}
    {cv : ConstantVal md} {v : Expr md} {h : ReducibilityHint} :
    c.canonCoherent = .defnInfo cv v h ↔ h = .opaque ∧ ∃ h₀, c = .defnInfo cv v h₀ := by
  cases c with
  | defnInfo cv₀ v₀ h₀ =>
    constructor
    · intro heq; cases heq; exact ⟨rfl, h₀, rfl⟩
    · rintro ⟨rfl, _, heq⟩; cases heq; rfl
  | _ => exact ⟨(fun heq => nomatch heq), (fun ⟨_, _, heq⟩ => nomatch heq)⟩

theorem ConstantInfo.canonCoherent_eq_projInfo_iff {c : ConstantInfo md}
    {tbl' : ProjTable md} :
    c.canonCoherent = .projInfo tbl' ↔ ∃ tbl, c = .projInfo tbl ∧ tbl.canonNonPropGuards = tbl' := by
  cases c with
  | projInfo tbl =>
    constructor
    · intro h; exact ⟨tbl, rfl, ConstantInfo.projInfo.inj h⟩
    · rintro ⟨_, h, rfl⟩; cases h; rfl
  | _ => exact ⟨(fun h => nomatch h), (fun ⟨_, h, _⟩ => nomatch h)⟩

theorem ConstantInfo.canonCoherent_eq_iff {c₁ c₂ : ConstantInfo md} :
    c₁.canonCoherent = c₂.canonCoherent ↔
      (∃ cv v₁ v₂, c₁ = .thmInfo cv v₁ ∧ c₂ = .thmInfo cv v₂) ∨
      (∃ cv v h₁ h₂, c₁ = .defnInfo cv v h₁ ∧ c₂ = .defnInfo cv v h₂) ∨
      (∃ tbl₁ tbl₂, c₁ = .projInfo tbl₁ ∧ c₂ = .projInfo tbl₂ ∧
        tbl₁.canonNonPropGuards = tbl₂.canonNonPropGuards) ∨
      c₁ = c₂ := by
  cases c₁ with
  | thmInfo cv₁ v₁ =>
    cases c₂ with
    | thmInfo cv₂ v₂ =>
      constructor
      · intro h
        have hcv : cv₁ = cv₂ := congrArg ConstantInfo.toConstantVal h
        subst hcv
        exact Or.inl ⟨cv₁, v₁, v₂, rfl, rfl⟩
      · rintro (⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · cases h1; cases h2; rfl
        · exact nomatch h1
        · exact nomatch h1
        · cases h; rfl
    | _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h2
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h
  | defnInfo cv₁ v₁ h₁ =>
    cases c₂ with
    | defnInfo cv₂ v₂ h₂ =>
      constructor
      · intro h
        have hEq := ConstantInfo.defnInfo.inj h
        rcases hEq with ⟨rfl, rfl, _⟩
        exact Or.inr (Or.inl ⟨cv₁, v₁, h₁, h₂, rfl, rfl⟩)
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · cases h1; cases h2; rfl
        · exact nomatch h1
        · cases h; rfl
    | _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h2
        · exact nomatch h1
        · exact nomatch h
  | projInfo tbl₁ =>
    cases c₂ with
    | projInfo tbl₂ =>
      constructor
      · intro h
        exact Or.inr (Or.inr (Or.inl ⟨tbl₁, tbl₂, rfl, rfl, ConstantInfo.projInfo.inj h⟩))
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, h2, hcg⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · cases h1; cases h2; exact congrArg ConstantInfo.projInfo hcg
        · cases h; rfl
    | _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, h2, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h2
        · exact nomatch h
  | _ =>
    cases c₂ with
    | thmInfo _ _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h
    | defnInfo _ _ _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h
    | projInfo _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h
    | _ =>
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inr h))
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h1
        · exact h

/-- Canonicalize all stored constants in an environment via `ConstantInfo.canonCoherent`. -/
def Env.canonCoherent (env : Env md) : Env md :=
  ⟨env.consts.map ConstantInfo.canonCoherent⟩

private theorem list_find?_map_pred_pc {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ a, p (f a) = q a) : ∀ (xs : List α), (xs.map f).find? p = (xs.find? q).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.find?_cons, hpq]
    cases q x with
    | true => rfl
    | false => exact list_find?_map_pred_pc f p q hpq xs

theorem Env.find?_canonCoherent (env : Env md) (k : Key md) :
    env.canonCoherent.find? k = (env.find? k).map ConstantInfo.canonCoherent := by
  unfold Env.canonCoherent Env.find?
  exact list_find?_map_pred_pc ConstantInfo.canonCoherent (·.name == k) (·.name == k)
    (fun c => by simp only [ConstantInfo.canonCoherent_name]) env.consts

theorem Env.canonCoherent_idemp (env : Env md) :
    env.canonCoherent.canonCoherent = env.canonCoherent := by
  unfold Env.canonCoherent
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact ConstantInfo.canonCoherent_idemp c

theorem Env.canonCoherent_cons (c : ConstantInfo md) (env : Env md) :
    (⟨c :: env.consts⟩ : Env md).canonCoherent = ⟨c.canonCoherent :: env.canonCoherent.consts⟩ := rfl

theorem Env.canonCoherent_append (cs : List (ConstantInfo md)) (env : Env md) :
    (⟨cs ++ env.consts⟩ : Env md).canonCoherent =
      ⟨cs.map ConstantInfo.canonCoherent ++ env.canonCoherent.consts⟩ := by
  simp only [Env.canonCoherent, List.map_append]

theorem Env.eraseThmVals_canonCoherent (env : Env md) :
    env.canonCoherent.eraseThmVals = env.canonCoherent := by
  unfold Env.eraseThmVals Env.canonCoherent
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact ConstantInfo.eraseThmVal_canonCoherent c

theorem Env.find?_canonCoherent_eq_none_iff (env : Env md) (k : Key md) :
    env.canonCoherent.find? k = none ↔ env.find? k = none := by
  rw [Env.find?_canonCoherent, Option.map_eq_none_iff]

theorem Env.find?_canonCoherent_isSome (env : Env md) (k : Key md) :
    (env.canonCoherent.find? k).isSome = (env.find? k).isSome := by
  rw [Env.find?_canonCoherent, Option.isSome_map]

theorem Env.find?_canonCoherent_nonThmProj_iff {env : Env md} {k : Key md} {c : ConstantInfo md}
    (hnt : c.isThmOrProj = false) :
    env.canonCoherent.find? k = some c ↔ env.find? k = some c := by
  rw [Env.find?_canonCoherent, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c₀, hc₀, heq⟩
    rw [ConstantInfo.canonCoherent_eq_nonThmProj_iff hnt] at heq
    subst heq; exact hc₀
  · intro hc
    exact ⟨c, hc, ConstantInfo.canonCoherent_of_nonThmProj hnt⟩

theorem Env.find?_canonCoherent_nonThmProj_mp {env : Env md} {k : Key md} {c : ConstantInfo md}
    (hf : env.canonCoherent.find? k = some c) (hnt : c.isThmOrProj = false) :
    env.find? k = some c :=
  (Env.find?_canonCoherent_nonThmProj_iff hnt).mp hf

theorem Env.find?_canonCoherent_nonThmProj_mpr {env : Env md} {k : Key md} {c : ConstantInfo md}
    (hf : env.find? k = some c) (hnt : c.isThmOrProj = false) :
    env.canonCoherent.find? k = some c :=
  (Env.find?_canonCoherent_nonThmProj_iff hnt).mpr hf

theorem Env.find?_canonCoherent_defnInfo_iff {env : Env md} {k : Key md}
    {cv : ConstantVal md} {v : Expr md} {h : ReducibilityHint} :
    env.canonCoherent.find? k = some (.defnInfo cv v h) ↔
      h = .opaque ∧ ∃ h₀, env.find? k = some (.defnInfo cv v h₀) := by
  rw [Env.find?_canonCoherent, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c₀, hc₀, heq⟩
    obtain ⟨rfl, h₀, rfl⟩ := ConstantInfo.canonCoherent_eq_defnInfo_iff.mp heq
    exact ⟨rfl, h₀, hc₀⟩
  · rintro ⟨rfl, h₀, hc₀⟩
    exact ⟨.defnInfo cv v h₀, hc₀, rfl⟩

theorem Expr.constsResolve_canonCoherent (env : Env md) :
    ∀ e : Expr md, e.constsResolve env.canonCoherent = e.constsResolve env
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) => by simp only [Expr.constsResolve, Env.find?_canonCoherent_isSome]
  | .lit (.strVal _) => by simp only [Expr.constsResolve, Env.find?_canonCoherent_isSome]
  | .const _ _ => by simp only [Expr.constsResolve, Env.find?_canonCoherent_isSome]
  | .fvar _ ty => Expr.constsResolve_canonCoherent env ty
  | .app f a => by
    simp only [Expr.constsResolve, Expr.constsResolve_canonCoherent env f,
      Expr.constsResolve_canonCoherent env a]
  | .lam ty b _ => by
    simp only [Expr.constsResolve, Expr.constsResolve_canonCoherent env ty,
      Expr.constsResolve_canonCoherent env b]
  | .forallE ty b _ => by
    simp only [Expr.constsResolve, Expr.constsResolve_canonCoherent env ty,
      Expr.constsResolve_canonCoherent env b]
  | .letE ty v b _ => by
    simp only [Expr.constsResolve, Expr.constsResolve_canonCoherent env ty,
      Expr.constsResolve_canonCoherent env v, Expr.constsResolve_canonCoherent env b]
  | .proj _ _ e => by
    simp only [Expr.constsResolve, Env.find?_canonCoherent_isSome,
      Expr.constsResolve_canonCoherent env e]

/-- Two environments agree on every lookup up to stored theorem values and non-`Prop`
projection-table `guards` (`ConstantInfo.canonCoherent`). -/
def EnvCohEquiv (env₁ env₂ : Env md) : Prop :=
  ∀ k : Key md,
    (env₁.find? k).map ConstantInfo.canonCoherent =
      (env₂.find? k).map ConstantInfo.canonCoherent

namespace EnvCohEquiv

theorem refl (env : Env md) : EnvCohEquiv env env := fun _ => rfl

theorem symm {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) : EnvCohEquiv env₂ env₁ :=
  fun k => (h k).symm

theorem trans {env₁ env₂ env₃ : Env md}
    (h₁ : EnvCohEquiv env₁ env₂) (h₂ : EnvCohEquiv env₂ env₃) : EnvCohEquiv env₁ env₃ :=
  fun k => (h₁ k).trans (h₂ k)

theorem of_thmEquiv {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) : EnvCohEquiv env₁ env₂ := by
  intro k
  have hk := congrArg (Option.map ConstantInfo.canonCoherent) (h k)
  simpa only [Option.map_map, Function.comp_def, ConstantInfo.canonCoherent_eraseThmVal] using hk

theorem of_canonCoherent_right (env : Env md) : EnvCohEquiv env env.canonCoherent := by
  intro k
  rw [Env.find?_canonCoherent]
  cases env.find? k with
  | none => rfl
  | some c => exact congrArg some (ConstantInfo.canonCoherent_idemp c).symm

theorem of_canonCoherent_left (env : Env md) : EnvCohEquiv env.canonCoherent env :=
  (of_canonCoherent_right env).symm

theorem cons_same {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (c : ConstantInfo md) :
    EnvCohEquiv ⟨c :: env₁.consts⟩ ⟨c :: env₂.consts⟩ := by
  intro k
  simp only [Env.find?, List.find?_cons]
  cases (c.name == k) with
  | true => rfl
  | false => exact h k

theorem append_same {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) :
    ∀ (cs : List (ConstantInfo md)),
      EnvCohEquiv ⟨cs ++ env₁.consts⟩ ⟨cs ++ env₂.consts⟩
  | [] => h
  | c :: cs => (append_same h cs).cons_same c

theorem find?_eq_none_iff {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (k : Key md) :
    env₁.find? k = none ↔ env₂.find? k = none := by
  rw [← Option.map_eq_none_iff (f := ConstantInfo.canonCoherent), h k, Option.map_eq_none_iff]

theorem find?_isSome {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (k : Key md) :
    (env₁.find? k).isSome = (env₂.find? k).isSome := by
  rw [← Option.isSome_map (f := ConstantInfo.canonCoherent), h k, Option.isSome_map]

theorem find?_isNone {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (k : Key md) :
    (env₁.find? k).isNone = (env₂.find? k).isNone := by
  rw [← Option.isNone_map (f := ConstantInfo.canonCoherent), h k, Option.isNone_map]

theorem find?_nonThmProj_iff {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md} (hnt : c.isThmOrProj = false) :
    env₁.find? k = some c ↔ env₂.find? k = some c := by
  rw [← Env.find?_canonCoherent_nonThmProj_iff (env := env₁) hnt,
    ← Env.find?_canonCoherent_nonThmProj_iff (env := env₂) hnt,
    Env.find?_canonCoherent, Env.find?_canonCoherent, h k]

theorem find?_nonThmProj_mp {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md} (hf : env₁.find? k = some c)
    (hnt : c.isThmOrProj = false) : env₂.find? k = some c :=
  (h.find?_nonThmProj_iff hnt).mp hf

theorem find?_nonThmProj_mpr {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md} (hf : env₂.find? k = some c)
    (hnt : c.isThmOrProj = false) : env₁.find? k = some c :=
  (h.find?_nonThmProj_iff hnt).mpr hf

theorem find_cases {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (k : Key md) :
    (env₁.find? k = none ∧ env₂.find? k = none) ∨
    (∃ cv v₁ v₂, env₁.find? k = some (.thmInfo cv v₁) ∧ env₂.find? k = some (.thmInfo cv v₂)) ∨
    (∃ cv v h₁ h₂, env₁.find? k = some (.defnInfo cv v h₁) ∧ env₂.find? k = some (.defnInfo cv v h₂)) ∨
    (∃ tbl₁ tbl₂, env₁.find? k = some (.projInfo tbl₁) ∧ env₂.find? k = some (.projInfo tbl₂) ∧
      tbl₁.canonNonPropGuards = tbl₂.canonNonPropGuards) ∨
    (∃ c, env₁.find? k = some c ∧ env₂.find? k = some c) := by
  have hk := h k
  cases h1 : env₁.find? k with
  | none =>
    rw [h1] at hk
    cases h2 : env₂.find? k with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some _ => rw [h2] at hk; exact nomatch hk
  | some c₁ =>
    rw [h1] at hk
    cases h2 : env₂.find? k with
    | none => rw [h2] at hk; exact nomatch hk
    | some c₂ =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rcases ConstantInfo.canonCoherent_eq_iff.mp hk with
        ⟨cv, v₁, v₂, rfl, rfl⟩ | ⟨cv, v, h₁, h₂, rfl, rfl⟩ | ⟨t1, t2, rfl, rfl, hcg⟩ | rfl
      · exact Or.inr (Or.inl ⟨cv, v₁, v₂, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨cv, v, h₁, h₂, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t1, t2, rfl, rfl, hcg⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c₁, rfl, rfl⟩)))

theorem constsResolve_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (e : Expr md) :
    e.constsResolve env₁ = e.constsResolve env₂ := by
  have his : ∀ k, (env₁.find? k).isSome = (env₂.find? k).isSome := h.find?_isSome
  induction e with
  | bvar _ | sort _ => rfl
  | lit l =>
    cases l with
    | natVal _ => simp only [Expr.constsResolve, his]
    | strVal _ => simp only [Expr.constsResolve, his]
  | const _ _ => simp only [Expr.constsResolve, his]
  | fvar _ _ iht => exact iht
  | app _ _ ihf iha => simp only [Expr.constsResolve, ihf, iha]
  | lam _ _ _ iht ihb => simp only [Expr.constsResolve, iht, ihb]
  | forallE _ _ _ iht ihb => simp only [Expr.constsResolve, iht, ihb]
  | letE _ _ _ _ iht ihv ihb => simp only [Expr.constsResolve, iht, ihv, ihb]
  | proj _ _ _ ihe => simp only [Expr.constsResolve, his, ihe]

theorem findCV?_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (k : Key md) :
    env₁.findCV? k = env₂.findCV? k := by
  unfold Env.findCV?
  rcases h.find_cases k with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨t1, t2, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; rfl
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    obtain ⟨hsn, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
    simp only [Option.map_some, ConstantInfo.toConstantVal, hsn, hlps]
  · rw [h1, h2]

theorem findProj?_coh {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    {sn : Key md} {i : Nat} {e : ProjEntry md}
    (hp : env₁.eraseThmVals.findProj? sn i = some e) :
    ∃ e', env₂.eraseThmVals.findProj? sn i = some e' ∧
      e'.levelParams = e.levelParams ∧
      e'.numParams = e.numParams ∧
      e'.ctor = e.ctor ∧
      e'.numFields = e.numFields ∧
      e'.body = e.body ∧
      e'.structSort = e.structSort ∧
      e'.off = e.off ∧
      ∀ us, Rules.FireSem e us ↔ Rules.FireSem e' us := by
  rw [Env.findProj?_eraseThmVals] at hp ⊢
  unfold Env.findProj? at hp ⊢
  rcases h.find_cases (projTableName sn) with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨t1, t2, h1, h2, hcg⟩ | ⟨c, h1, h2⟩
  · rw [h1] at hp; exact nomatch hp
  · rw [h1] at hp; exact nomatch hp
  · rw [h1] at hp; exact nomatch hp
  · rw [h1] at hp; rw [h2]; dsimp only at hp ⊢
    obtain ⟨_, hlps, hnP, hct, hnF, hss, hbod, hoff, hfire⟩ :=
      ProjTable.canonNonPropGuards_eq_fields hcg
    by_cases hi : i < t1.numFields
    · rw [if_pos hi] at hp
      obtain rfl := Option.some.inj hp
      rw [if_pos (hnF ▸ hi)]
      exact ⟨t2.entry i, rfl, hlps.symm, hnP.symm, hct.symm, hnF.symm,
        by simp only [ProjTable.entry, hbod], hss.symm, hoff.symm, fun us => hfire i us⟩
    · rw [if_neg hi] at hp; exact nomatch hp
  · rw [h1] at hp; rw [h2]
    exact ⟨e, hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩

theorem findProj?_isSome {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (sn : Key md) (i : Nat) :
    (env₁.eraseThmVals.findProj? sn i).isSome = (env₂.eraseThmVals.findProj? sn i).isSome := by
  cases hp : env₁.eraseThmVals.findProj? sn i with
  | none =>
    cases hp2 : env₂.eraseThmVals.findProj? sn i with
    | none => rfl
    | some e2 =>
      obtain ⟨e1, hp1, _⟩ := h.symm.findProj?_coh hp2
      rw [hp] at hp1; exact nomatch hp1
  | some e1 =>
    obtain ⟨e2, hp2, _⟩ := h.findProj?_coh hp
    rw [hp2]; rfl

theorem find_erase_nonThmProj {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md}
    (hf : env₁.eraseThmVals.find? k = some c) (hnt : c.isThmOrProj = false) :
    env₂.eraseThmVals.find? k = some c := by
  have hnotThm : c.isThm = false := by cases c <;> first | rfl | exact nomatch hnt
  have hf1 : env₁.find? k = some c := Env.find?_eraseThmVals_nonThm_mp hf hnotThm
  exact Env.find?_eraseThmVals_nonThm_mpr (h.find?_nonThmProj_mp hf1 hnt) hnotThm

theorem find_erase_any {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md} (hf : env₁.eraseThmVals.find? k = some c) :
    ∃ c', env₂.eraseThmVals.find? k = some c' ∧
      c'.isTowerEntry = c.isTowerEntry ∧ c'.toConstantVal = c.toConstantVal := by
  rw [Env.find?_eraseThmVals] at hf ⊢
  obtain ⟨c₁, hc₁, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hk := h k
  rw [hc₁] at hk
  cases hc₂ : env₂.find? k with
  | none => rw [hc₂] at hk; exact nomatch hk
  | some c₂ =>
    rw [hc₂] at hk
    have hcc : c₁.canonCoherent = c₂.canonCoherent := Option.some.inj hk
    refine ⟨c₂.eraseThmVal, rfl, ?_, ?_⟩
    · rw [ConstantInfo.eraseThmVal_isTowerEntry, ConstantInfo.eraseThmVal_isTowerEntry,
        ← ConstantInfo.canonCoherent_isTowerEntry c₂, ← hcc, ConstantInfo.canonCoherent_isTowerEntry]
    · rw [ConstantInfo.eraseThmVal_toConstantVal, ConstantInfo.eraseThmVal_toConstantVal,
        ← ConstantInfo.canonCoherent_toConstantVal c₂, ← hcc, ConstantInfo.canonCoherent_toConstantVal]

theorem unfoldDefinition_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (e : Expr md) :
    unfoldDefinition env₁.eraseThmVals e = unfoldDefinition env₂.eraseThmVals e := by
  unfold unfoldDefinition
  cases e.getAppFn with
  | const n _ =>
    dsimp only
    rcases h.find_cases n with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some,
        ConstantInfo.eraseThmVal]
  | _ => rfl

theorem natLitSupported_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) :
    natLitSupported env₁.eraseThmVals = natLitSupported env₂.eraseThmVals := by
  unfold natLitSupported
  congr 1
  · congr 1
    · rcases h.find_cases natName with
        ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal] <;>
        rfl
    · rcases h.find_cases natZeroName with
        ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal] <;>
        rfl
  · rcases h.find_cases natSuccName with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal] <;>
      rfl

theorem strLitSupported_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) :
    strLitSupported env₁.eraseThmVals = strLitSupported env₂.eraseThmVals := by
  have hcv : ∀ (p : Option (ConstantInfo md) → Bool) (k : Key md),
      (∀ c₁ c₂, c₁.toConstantVal = c₂.toConstantVal → p (some c₁) = p (some c₂)) →
      p (env₁.eraseThmVals.find? k) = p (env₂.eraseThmVals.find? k) := by
    intro p k hp
    rcases h.find_cases k with
      ⟨h1, h2⟩ | ⟨cv, v₁, v₂, h1, h2⟩ | ⟨cv, v, h₁, h₂, h1, h2⟩ | ⟨t1, t2, h1, h2, hcg⟩ | ⟨c, h1, h2⟩
    · simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none]
    · simp only [Env.find?_eraseThmVals, h1, h2, Option.map_some, ConstantInfo.eraseThmVal]
    · simp only [Env.find?_eraseThmVals, h1, h2, Option.map_some, ConstantInfo.eraseThmVal]
      exact hp (.defnInfo cv v h₁) (.defnInfo cv v h₂) rfl
    · simp only [Env.find?_eraseThmVals, h1, h2, Option.map_some, ConstantInfo.eraseThmVal]
      have hcc : (ConstantInfo.projInfo t1).canonCoherent = (ConstantInfo.projInfo t2).canonCoherent :=
        congrArg ConstantInfo.projInfo hcg
      exact hp (.projInfo t1) (.projInfo t2)
        (by rw [← ConstantInfo.canonCoherent_toConstantVal, hcc, ConstantInfo.canonCoherent_toConstantVal])
    · simp only [Env.find?_eraseThmVals, h1, h2, Option.map_some]
  unfold strLitSupported
  rw [h.natLitSupported_erase_eq,
    hcv stringTyOk _ (fun _ _ heq => by simp only [stringTyOk, heq]),
    hcv stringOfListTyOk _ (fun _ _ heq => by simp only [stringOfListTyOk, heq]),
    hcv listTyOk _ (fun _ _ heq => by simp only [listTyOk, heq]),
    hcv listNilTyOk _ (fun _ _ heq => by simp only [listNilTyOk, heq]),
    hcv listConsTyOk _ (fun _ _ heq => by simp only [listConsTyOk, heq]),
    hcv charTyOk _ (fun _ _ heq => by simp only [charTyOk, heq]),
    hcv charOfNatTyOk _ (fun _ _ heq => by simp only [charOfNatTyOk, heq])]

theorem natOpStored_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (c : Key md) :
    natOpStored env₁.eraseThmVals c = natOpStored env₂.eraseThmVals c := by
  unfold natOpStored
  rcases h.find_cases c with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal]

theorem natAddTyOk_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) :
    Rules.natAddTyOk (env₁.eraseThmVals.find? natAddName) =
      Rules.natAddTyOk (env₂.eraseThmVals.find? natAddName) := by
  rcases h.find_cases natAddName with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some,
      ConstantInfo.eraseThmVal, Rules.natAddTyOk]

theorem isUnitLikeTy_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (e : Expr md) :
    isUnitLikeTy env₁.eraseThmVals e = isUnitLikeTy env₂.eraseThmVals e := by
  cases e with
  | const c us =>
    simp only [isUnitLikeTy]
    congr 1
    · congr 1
      rcases h.find_cases punitName with
        ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal]
    · rcases h.find_cases punitRecName with
        ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal]
  | _ => rfl

private theorem list_all_eq_of_eq {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      list_all_eq_of_eq (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem towerSlotsAll_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (T : Key md) (nF : Nat) :
    towerSlotsAll env₁.eraseThmVals T nF = towerSlotsAll env₂.eraseThmVals T nF := by
  unfold towerSlotsAll
  exact list_all_eq_of_eq fun j _ => h.findProj?_isSome T j

theorem etaProjs_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (T : Key md) (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjs env₁.eraseThmVals T us targs b nF = etaProjs env₂.eraseThmVals T us targs b nF := by
  unfold etaProjs
  rw [h.towerSlotsAll_erase_eq]

theorem etaFabArgsE_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (T : Key md) (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaFabArgsE env₁.eraseThmVals T us targs b nF = etaFabArgsE env₂.eraseThmVals T us targs b nF := by
  unfold etaFabArgsE
  rw [h.etaProjs_erase_eq]

theorem recSlotsAll_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (T : Key md) (nF : Nat) :
    recSlotsAll env₁.eraseThmVals T nF = recSlotsAll env₂.eraseThmVals T nF := by
  unfold recSlotsAll
  apply list_all_eq_of_eq
  intro j _
  rcases h.find_cases (projFnName T j) with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal]

theorem headTypePW_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (e : Expr md) (n : Nat) :
    headTypePW env₁.eraseThmVals.find? e n = headTypePW env₂.eraseThmVals.find? e n := by
  cases e with
  | const I us =>
    simp only [headTypePW]
    rcases h.find_cases I with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some,
        ConstantInfo.eraseThmVal, ConstantInfo.isTowerEntry, ConstantInfo.toConstantVal, ↓reduceIte] <;>
      rfl
  | _ => rfl

theorem typeSortPW_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (e : Expr md) :
    typeSortPW env₁.eraseThmVals.find? e = typeSortPW env₂.eraseThmVals.find? e := by
  unfold typeSortPW
  cases e with
  | forallE _ _ _ | sort _ => rfl
  | _ => dsimp only; exact headTypePW_erase_eq h _ _

theorem headProofPW_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (e : Expr md) :
    headProofPW env₁.eraseThmVals.find? e = headProofPW env₂.eraseThmVals.find? e := by
  cases e with
  | const c us =>
    simp only [headProofPW]
    have hts : ∀ ty, typeSortPW env₁.eraseThmVals.find? ty = typeSortPW env₂.eraseThmVals.find? ty :=
      typeSortPW_erase_eq h
    rcases h.find_cases c with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some,
        ConstantInfo.eraseThmVal, ConstantInfo.isTowerEntry, ConstantInfo.toConstantVal, hts, ↓reduceIte] <;>
      rfl
  | fvar _ ty =>
    simp only [headProofPW]
    exact typeSortPW_erase_eq h ty
  | _ => rfl

theorem proofPW_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (e : Expr md) :
    proofPW env₁.eraseThmVals.find? e = proofPW env₂.eraseThmVals.find? e := by
  unfold proofPW
  cases e with
  | lam _ _ _ => rfl
  | _ => dsimp only; exact headProofPW_erase_eq h _

theorem isProofFast_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (a : Expr md) :
    isProofFast env₁.eraseThmVals.find? a = isProofFast env₂.eraseThmVals.find? a := by
  unfold isProofFast
  rw [h.proofPW_erase_eq]

end EnvCohEquiv

mutual

/-- `RedND` is invariant under `EnvCohEquiv` (non-`Prop` projection guards are semantically
vacuous by `fireSem_nonProp_guards_irrel`). -/
theorem redND_of_cohEquiv {env₁ env₂ : Env md} (hx : EnvCohEquiv env₁ env₂) :
    ∀ {d : Nat} {e e' : Expr md}, Rules.RedND env₁ d e e' → Rules.RedND env₂ d e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h₁ h₂ => .trans (redND_of_cohEquiv hx h₁) (redND_of_cohEquiv hx h₂)
  | _, _, _, .appFn h => .appFn (redND_of_cohEquiv hx h)
  | _, _, _, .projArg h => .projArg (redND_of_cohEquiv hx h)
  | _, _, _, .appArg h => .appArg (redND_of_cohEquiv hx h)
  | _, _, _, .betaGate hnev => .betaGate hnev
  | _, _, _, .beta hta hd => .beta (inferND_of_cohEquiv hx hta) (defEqND_of_cohEquiv hx hd)
  | _, _, _, .delta hu => .delta (by rw [← hx.unfoldDefinition_eq]; exact hu)
  | _, _, _, .deltaThm hf _ _ hvb _ _ _ _ _ =>
    absurd hvb (Rules.no_deltaThm_eraseThmVals hf)
  | _, _, _, .eqProof hhead hfE hp hwp hbp hlp ha hda hb hdb hTT hred hv => by
    obtain ⟨ci', hci', -, -⟩ := hx.find_erase_any hfE
    exact .eqProof hhead hci' (inferND_of_cohEquiv hx hp) hwp hbp hlp
      (inferND_of_cohEquiv hx ha) (defEqND_of_cohEquiv hx hda)
      (inferND_of_cohEquiv hx hb) (defEqND_of_cohEquiv hx hdb)
      (inferND_of_cohEquiv hx hTT) (redND_of_cohEquiv hx hred) hv
  | _, _, _, .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b hia hra hib hrb hde =>
    .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b
      (inferND_of_cohEquiv hx hia) (redND_of_cohEquiv hx hra)
      (inferND_of_cohEquiv hx hib) (redND_of_cohEquiv hx hrb)
      (defEqND_of_cohEquiv hx hde)
  | _, _, _, .natLit h => .natLit (by rw [← hx.natLitSupported_erase_eq]; exact h)
  | _, _, _, .natZeroLit h => .natZeroLit (by rw [← hx.natLitSupported_erase_eq]; exact h)
  | _, _, _, .strLit h => .strLit (by rw [← hx.strLitSupported_erase_eq]; exact h)
  | _, _, _, .strLitFold h => .strLitFold (by rw [← hx.strLitSupported_erase_eq]; exact h)
  | _, _, _, .natSucc hsup hw hn =>
    .natSucc (by rw [← hx.natLitSupported_erase_eq]; exact hsup) (redND_of_cohEquiv hx hw) hn
  | _, _, _, .natPred hst hw hn =>
    .natPred (by rw [← hx.natOpStored_erase_eq]; exact hst) (redND_of_cohEquiv hx hw) hn
  | _, _, _, .natOp hc hst hwa hn₁ hwb hn₂ hr =>
    .natOp hc (by rw [← hx.natOpStored_erase_eq]; exact hst) (redND_of_cohEquiv hx hwa) hn₁
      (redND_of_cohEquiv hx hwb) hn₂ hr
  | _, _, _, .natAddSucc hs ht =>
    .natAddSucc (by rw [← hx.natLitSupported_erase_eq]; exact hs)
      (by rw [← hx.natAddTyOk_erase_eq]; exact ht)
  | _, _, _, .natAddZero hs ht hw hn =>
    .natAddZero (by rw [← hx.natLitSupported_erase_eq]; exact hs)
      (by rw [← hx.natAddTyOk_erase_eq]; exact ht) (redND_of_cohEquiv hx hw) hn
  | _, _, _, .proj hent hhead hi hlen hus hfire hctor hcerts => by
    obtain ⟨e', hent', hlps, hnP, hct, hnF, _, _, _, hfireEq⟩ := hx.findProj?_coh hent
    have hctor' := hx.find_erase_nonThmProj hctor rfl
    rw [← hct] at hctor'
    have hproj := Rules.Red.proj hent' (by rw [hct]; exact hhead) (by rw [hnF]; exact hi)
      (by rw [hnP, hnF]; exact hlen) (by rw [hlps]; exact hus) ((hfireEq _).mp hfire)
      hctor' (certsND_of_cohEquiv hx hcerts)
    simpa only [hnP] using hproj
  | _, _, _, .iota hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hfire hlv
      hparams hcertR hcertC hres hidx =>
    .iota hhead (hx.find_erase_nonThmProj hrec rfl) hlen hus
      (redND_of_cohEquiv hx hmajor) hmhead
      (hx.find_erase_nonThmProj hctor rfl) hrule hmlen hfire hlv
      (fun hc => defEqListND_of_cohEquiv hx (hparams hc))
      (certsND_of_cohEquiv hx hcertR) (certsND_of_cohEquiv hx hcertC) hres
      (fun hne => defEqListND_of_cohEquiv hx (hidx hne))
  | _, _, _, .rescueK hrec hk hctor hres hind htm htmaj hthead hlv hnP hfab hws hb hlv'
      hcerts htf hdt hpi =>
    .rescueK (hx.find_erase_nonThmProj hrec rfl) hk
      (hx.find_erase_nonThmProj hctor rfl) hres
      (hx.find_erase_nonThmProj hind rfl)
      (inferND_of_cohEquiv hx htm) (redND_of_cohEquiv hx htmaj) hthead hlv hnP hfab hws hb hlv'
      (certsND_of_cohEquiv hx hcerts) (inferND_of_cohEquiv hx htf)
      (defEqND_of_cohEquiv hx hdt) (defEqND_of_cohEquiv hx hpi)
  | _, _, _, .rescueEta (major := major) (tmaj := tmaj) (T := T) (ust := ust) (caps := caps)
      hrec heta hctor hres hind htm htmaj hthead hlen hlv hnz hfab hws hb hlv'
      hcerts hproj hpi => by
    have hargs := hx.etaFabArgsE_erase_eq T ust tmaj.getAppArgs major caps.etaFields
    exact .rescueEta (hx.find_erase_nonThmProj hrec rfl) heta
      (hx.find_erase_nonThmProj hctor rfl) hres
      (hx.find_erase_nonThmProj hind rfl)
      (inferND_of_cohEquiv hx htm) (redND_of_cohEquiv hx htmaj) hthead hlen hlv hnz
      (by rw [← hargs]; exact hfab) hws hb hlv'
      (by rw [← hargs]; exact certsND_of_cohEquiv hx hcerts)
      (fun hno => by
        rw [← hx.towerSlotsAll_erase_eq] at hno
        exact etaProjCertsND_of_cohEquiv hx (hproj hno))
      (defEqND_of_cohEquiv hx hpi)
  | _, _, _, .rescueAnd hrec hctor hres hind htm htmaj hthead hlen hlv hslots hfab hws hb hlv'
      hcerts htf hdt hpi =>
    .rescueAnd (hx.find_erase_nonThmProj hrec rfl)
      (hx.find_erase_nonThmProj hctor rfl) hres
      (hx.find_erase_nonThmProj hind rfl)
      (inferND_of_cohEquiv hx htm) (redND_of_cohEquiv hx htmaj) hthead hlen hlv
      (fun j hj => by
        obtain ⟨e, hfe, hct, hnP, hnF, hfire⟩ := hslots j hj
        obtain ⟨e', hfe', _, hnP', hct', hnF', _, _, _, hfireEq⟩ := hx.findProj?_coh hfe
        exact ⟨e', hfe', hct'.trans hct, hnP'.trans hnP, hnF'.trans hnF, (hfireEq _).mp hfire⟩)
      hfab hws hb hlv' (certsND_of_cohEquiv hx hcerts) (inferND_of_cohEquiv hx htf)
      (defEqND_of_cohEquiv hx hdt) (defEqND_of_cohEquiv hx hpi)

theorem defEqND_of_cohEquiv {env₁ env₂ : Env md} (hx : EnvCohEquiv env₁ env₂) :
    ∀ {d : Nat} {a b : Expr md}, Rules.DefEqND env₁ d a b → Rules.DefEqND env₂ d a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (defEqND_of_cohEquiv hx h)
  | _, _, _, .redL hr hd => .redL (redND_of_cohEquiv hx hr) (defEqND_of_cohEquiv hx hd)
  | _, _, _, .sort h => .sort h
  | _, _, _, .fvar => .fvar
  | _, _, _, .const h => .const h
  | _, _, _, .natZero => .natZero
  | _, _, _, .natSucc h => .natSucc (defEqND_of_cohEquiv hx h)
  | _, _, _, .natOffset hs ht ha hb h =>
    .natOffset (by rw [← hx.natLitSupported_erase_eq]; exact hs)
      (fun ho => by rw [← hx.natAddTyOk_erase_eq]; exact ht ho) ha hb (defEqND_of_cohEquiv hx h)
  | _, _, _, .forallE ht hb hpw =>
    .forallE (defEqND_of_cohEquiv hx ht) (defEqND_of_cohEquiv hx hb) hpw
  | _, _, _, .lam ht hb hpw =>
    .lam (defEqND_of_cohEquiv hx ht) (defEqND_of_cohEquiv hx hb) hpw
  | _, _, _, .app hf ha => .app (defEqND_of_cohEquiv hx hf) (defEqND_of_cohEquiv hx ha)
  | _, _, _, .proj h => .proj (defEqND_of_cohEquiv hx h)
  | _, _, _, .eta htb hwtb ht hb hpw =>
    .eta (inferND_of_cohEquiv hx htb) (redND_of_cohEquiv hx hwtb)
      (defEqND_of_cohEquiv hx ht) (defEqND_of_cohEquiv hx hb) hpw
  | _, _, _, .proofFast ha hb =>
    .proofFast (by rw [← hx.isProofFast_erase_eq]; exact ha)
      (by rw [← hx.isProofFast_erase_eq]; exact hb)
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0 =>
    .proofIrrel (inferND_of_cohEquiv hx hta) (inferND_of_cohEquiv hx htta)
      (redND_of_cohEquiv hx hu) hu0
      (inferND_of_cohEquiv hx htb) (inferND_of_cohEquiv hx httb)
      (redND_of_cohEquiv hx hv) hv0
  | _, _, _, .unitLike hta hwta hua htb hwtb hub =>
    .unitLike (inferND_of_cohEquiv hx hta) (redND_of_cohEquiv hx hwta)
      (by rw [← hx.isUnitLikeTy_erase_eq]; exact hua)
      (inferND_of_cohEquiv hx htb) (redND_of_cohEquiv hx hwtb)
      (by rw [← hx.isUnitLikeTy_erase_eq]; exact hub)
  | _, _, _, .structEta (b := b) (wtb := wtb) (T := T) (us' := us') (caps := caps)
      htb hwtb hhead hctor hlen hthead hind heta hetaCtor hresT hresc htlen hlv hlps
      hslots hus hcerts hproj hparams hfields => by
    have hslots' : (towerSlotsAll env₂.eraseThmVals T caps.etaFields ||
        recSlotsAll env₂.eraseThmVals T caps.etaFields) = true := by
      rw [← hx.towerSlotsAll_erase_eq, ← hx.recSlotsAll_erase_eq]; exact hslots
    have hprojs := hx.etaProjs_erase_eq T us' wtb.getAppArgs b caps.etaFields
    exact .structEta (inferND_of_cohEquiv hx htb) (redND_of_cohEquiv hx hwtb) hhead
      (hx.find_erase_nonThmProj hctor rfl) hlen hthead
      (hx.find_erase_nonThmProj hind rfl) heta hetaCtor hresT hresc
      htlen hlv hlps hslots' hus (certsND_of_cohEquiv hx hcerts)
      (fun hno => by
        rw [← hx.towerSlotsAll_erase_eq] at hno
        exact etaProjCertsND_of_cohEquiv hx (hproj hno))
      (defEqListND_of_cohEquiv hx hparams)
      (by rw [← hprojs]; exact defEqListND_of_cohEquiv hx hfields)
  | _, _, _, .structUnit hta hwta hthead hind hunit hresT htlen hlv htb hwtb hd hcerts =>
    .structUnit (inferND_of_cohEquiv hx hta) (redND_of_cohEquiv hx hwta) hthead
      (hx.find_erase_nonThmProj hind rfl) hunit hresT htlen hlv
      (inferND_of_cohEquiv hx htb) (redND_of_cohEquiv hx hwtb) (defEqND_of_cohEquiv hx hd)
      (certsND_of_cohEquiv hx hcerts)
  | _, _, _, .proofIrrelTy hta htta hu hu0 htb hde =>
    .proofIrrelTy (inferND_of_cohEquiv hx hta) (inferND_of_cohEquiv hx htta)
      (redND_of_cohEquiv hx hu) hu0
      (inferND_of_cohEquiv hx htb) (defEqND_of_cohEquiv hx hde)
  | _, _, _, .unitLikeTy hta hwta hthead hind hunit htlen hcerts hres htb hde =>
    .unitLikeTy (inferND_of_cohEquiv hx hta) (redND_of_cohEquiv hx hwta) hthead
      (hx.find_erase_nonThmProj hind rfl) hunit htlen
      (certsND_of_cohEquiv hx hcerts)
      (hres.elim Or.inl (fun hu => Or.inr (by rw [← hx.isUnitLikeTy_erase_eq]; exact hu)))
      (inferND_of_cohEquiv hx htb) (defEqND_of_cohEquiv hx hde)
  | _, _, _, .structEtaTy hhead hctor hlen hind heta hetaCtor hpos htw hta hwta hcerts
      htb hde hfields =>
    .structEtaTy hhead (hx.find_erase_nonThmProj hctor rfl) hlen
      (hx.find_erase_nonThmProj hind rfl) heta hetaCtor hpos
      (by rw [← hx.towerSlotsAll_erase_eq]; exact htw)
      (inferND_of_cohEquiv hx hta) (redND_of_cohEquiv hx hwta) (certsND_of_cohEquiv hx hcerts)
      (inferND_of_cohEquiv hx htb) (defEqND_of_cohEquiv hx hde) (defEqListND_of_cohEquiv hx hfields)
  | _, _, _, .eqProof hfE haf hab hbf hbb hpf hpb hp ha hda hb hdb hTT hred hv => by
    obtain ⟨ci', hci', -, -⟩ := hx.find_erase_any hfE
    exact .eqProof hci' haf hab hbf hbb hpf hpb (inferND_of_cohEquiv hx hp)
      (inferND_of_cohEquiv hx ha) (defEqND_of_cohEquiv hx hda)
      (inferND_of_cohEquiv hx hb) (defEqND_of_cohEquiv hx hdb)
      (inferND_of_cohEquiv hx hTT) (redND_of_cohEquiv hx hred) hv
  | _, _, _, .instClosed hlen hla hlb haf hab hbf hbb hde =>
    .instClosed hlen hla hlb haf hab hbf hbb (defEqND_of_cohEquiv hx hde)
  | _, _, _, .transClosed hbf hbb hb'f hb'b hib hpr hab hbc =>
    .transClosed hbf hbb hb'f hb'b (inferND_of_cohEquiv hx hib) (piRedND_of_cohEquiv hx hpr)
      (defEqND_of_cohEquiv hx hab) (defEqND_of_cohEquiv hx hbc)

theorem inferND_of_cohEquiv {env₁ env₂ : Env md} (hx : EnvCohEquiv env₁ env₂) :
    ∀ {g : Rules.Grade} {d : Nat} {e t : Expr md},
      Rules.InferND env₁ g d e t → Rules.InferND env₂ g d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | g, d, _, _, .const (n := n) (us := us) hf hnt hlen => by
    obtain ⟨ci', hci', ht, hcv⟩ := hx.find_erase_any hf
    have hconst : Rules.InferND env₂ g d (.const n us)
        (ci'.toConstantVal.type.instantiateLevelParams ci'.toConstantVal.levelParams us) :=
      Rules.Infer.const hci' (by rw [ht]; exact hnt) (by rw [hcv]; exact hlen)
    rw [hcv] at hconst
    exact hconst
  | _, _, _, _, .natLit h => .natLit (by rw [← hx.natLitSupported_erase_eq]; exact h)
  | _, _, _, _, .strLit h => .strLit (by rw [← hx.strLitSupported_erase_eq]; exact h)
  | _, _, _, _, .forallE hty hu hb hv hpw =>
    .forallE (inferND_of_cohEquiv hx hty) (redND_of_cohEquiv hx hu)
      (inferND_of_cohEquiv hx hb) (redND_of_cohEquiv hx hv) hpw
  | _, _, _, _, .lam hty hu hb hpwI hbtt hv hpw =>
    .lam (fun hg => inferND_of_cohEquiv hx (hty hg)) (fun hg => redND_of_cohEquiv hx (hu hg))
      (inferND_of_cohEquiv hx hb) hpwI
      (fun hn => inferND_of_cohEquiv hx (hbtt hn)) (fun hn => redND_of_cohEquiv hx (hv hn)) hpw
  | _, _, _, _, .lamPW hty hu hb hnone hts =>
    .lamPW (fun hg => inferND_of_cohEquiv hx (hty hg)) (fun hg => redND_of_cohEquiv hx (hu hg))
      (inferND_of_cohEquiv hx hb) hnone (by rw [← hx.typeSortPW_erase_eq]; exact hts)
  | _, _, _, _, .app hf hwf ha hde =>
    .app (inferND_of_cohEquiv hx hf) (redND_of_cohEquiv hx hwf)
      (inferND_of_cohEquiv hx ha) (defEqND_of_cohEquiv hx hde)
  | _, _, _, _, .appSkip hf hwf hnev =>
    .appSkip (inferND_of_cohEquiv hx hf) (redND_of_cohEquiv hx hwf) hnev
  | _, _, _, _, .proj hpe hte hhead hent hlen hus hfire => by
    obtain ⟨e', hent', hlps, hnP, _, _, hbody, _, _, hfireEq⟩ := hx.findProj?_coh hent
    have hinf := Rules.Infer.proj (inferND_of_cohEquiv hx hpe) (redND_of_cohEquiv hx hte) hhead
      hent' (by rw [hnP]; exact hlen) (by rw [hlps]; exact hus) ((hfireEq _).mp hfire)
    unfold ProjEntry.typeAt at hinf ⊢
    rw [hbody, hlps] at hinf
    exact hinf

theorem certsND_of_cohEquiv {env₁ env₂ : Env md} (hx : EnvCohEquiv env₁ env₂) :
    ∀ {d : Nat} {lic : Bool} {T : Expr md} {args : List (Expr md)},
      Rules.CertsND env₁ d lic T args → Rules.CertsND env₂ d lic T args
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip hlic hnev rest => .skip hlic hnev (certsND_of_cohEquiv hx rest)
  | _, _, _, _, .cert hta hd rest =>
    .cert (inferND_of_cohEquiv hx hta) (defEqND_of_cohEquiv hx hd) (certsND_of_cohEquiv hx rest)

theorem defEqListND_of_cohEquiv {env₁ env₂ : Env md} (hx : EnvCohEquiv env₁ env₂) :
    ∀ {d : Nat} {as bs : List (Expr md)},
      Rules.DefEqListND env₁ d as bs → Rules.DefEqListND env₂ d as bs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h rest => .cons (defEqND_of_cohEquiv hx h) (defEqListND_of_cohEquiv hx rest)

theorem etaProjCertsND_of_cohEquiv {env₁ env₂ : Env md} (hx : EnvCohEquiv env₁ env₂) :
    ∀ {d : Nat} {T : Key md} {us' : List Level} {targs : List (Expr md)} {b : Expr md}
      {lpsT : List LevelParam} {is : List Nat},
      Rules.EtaProjCertsND env₁ d T us' targs b lpsT is →
      Rules.EtaProjCertsND env₂ d T us' targs b lpsT is
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hf hlps hsp hcerts rest =>
    .cons (hx.find_erase_nonThmProj hf rfl) hlps hsp
      (certsND_of_cohEquiv hx hcerts) (etaProjCertsND_of_cohEquiv hx rest)

theorem piRedND_of_cohEquiv {env₁ env₂ : Env md} (hx : EnvCohEquiv env₁ env₂) :
    ∀ {d : Nat} {e e' : Expr md}, Rules.PiRedND env₁ d e e' → Rules.PiRedND env₂ d e e'
  | _, _, _, .ofRed h => .ofRed (redND_of_cohEquiv hx h)
  | _, _, _, .app hf ha => .app (piRedND_of_cohEquiv hx hf) (piRedND_of_cohEquiv hx ha)
  | _, _, _, .forallE hws hA hB =>
    .forallE hws (piRedND_of_cohEquiv hx hA) (piRedND_of_cohEquiv hx hB)
  | _, _, _, .lam hws hA hB =>
    .lam hws (piRedND_of_cohEquiv hx hA) (piRedND_of_cohEquiv hx hB)

end

/-- **Coherent environment extension (`EnvExtCoherent`)**: generalizes `EnvExtThmBlind`
by allowing `.projInfo` entries on non-`Prop` structures (`structSort.evalOne ≠ 0`) to
differ in their semantically vacuous `guards` list (`fireSem_nonProp_guards_irrel`). -/
structure EnvExtCoherent (env X : Env md) : Prop where
  find : ∀ {k : Key md} {c : ConstantInfo md}, env.find? k = some c →
    ∃ cX, X.find? k = some cX ∧ c.canonCoherent = cX.canonCoherent
  tables : ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
    env.find? T = some (.indInfo cv caps) →
      (X.find? (projTableName T)).map ConstantInfo.canonCoherent =
        (env.find? (projTableName T)).map ConstantInfo.canonCoherent

namespace EnvExtCoherent

theorem refl (env : Env md) : EnvExtCoherent env env where
  find := fun hf => ⟨_, hf, rfl⟩
  tables := fun _ => rfl

theorem trans {env₁ env₂ env₃ : Env md}
    (h₁ : EnvExtCoherent env₁ env₂) (h₂ : EnvExtCoherent env₂ env₃) :
    EnvExtCoherent env₁ env₃ where
  find := fun hf => by
    obtain ⟨c₂, hf₂, heq₁⟩ := h₁.find hf
    obtain ⟨c₃, hf₃, heq₂⟩ := h₂.find hf₂
    exact ⟨c₃, hf₃, heq₁.trans heq₂⟩
  tables := fun hT => by
    obtain ⟨c₂, hf₂, heq⟩ := h₁.find hT
    have hc₂ : c₂ = .indInfo _ _ := ConstantInfo.canonCoherent_eq_nonThmProj_mp heq.symm rfl
    subst hc₂
    exact (h₂.tables hf₂).trans (h₁.tables hT)

theorem of_envExt {env X : Env md} (h : EnvExt env X) : EnvExtCoherent env X where
  find := fun hf => ⟨_, h.find hf, rfl⟩
  tables := fun hT => congrArg (Option.map ConstantInfo.canonCoherent) (h.tables hT)

theorem of_envExtThmBlind {env X : Env md} (h : EnvExtThmBlind env X) : EnvExtCoherent env X where
  find := fun {k} {c} hf => by
    cases c with
    | thmInfo cv _ =>
      obtain ⟨v', hf'⟩ := h.find hf
      exact ⟨.thmInfo cv v', hf', rfl⟩
    | _ => exact ⟨_, h.find hf, rfl⟩
  tables := fun hT => by
    have ht := congrArg (Option.map ConstantInfo.canonCoherent) (h.tables hT)
    simpa only [Option.map_map, Function.comp_def, ConstantInfo.canonCoherent_eraseThmVal] using ht

theorem toEnvExt_canonCoherent {env X : Env md} (h : EnvExtCoherent env X) :
    EnvExt env.canonCoherent X.canonCoherent where
  find := fun {k} {c} hf => by
    rw [Env.find?_canonCoherent] at hf ⊢
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨cX, hcX, heq⟩ := h.find hc₀
    rw [hcX, Option.map_some, heq]
  tables := fun {T} {cv} {caps} hT => by
    have hT₀ : env.find? T = some (.indInfo cv caps) :=
      Env.find?_canonCoherent_nonThmProj_mp hT rfl
    rw [Env.find?_canonCoherent, Env.find?_canonCoherent]
    exact h.tables hT₀

theorem of_envExt_canonCoherent {env X : Env md} (h : EnvExt env.canonCoherent X.canonCoherent) :
    EnvExtCoherent env X where
  find := fun {k} {c} hf => by
    have hf' := h.find (by rw [Env.find?_canonCoherent, hf]; rfl)
    rw [Env.find?_canonCoherent] at hf'
    obtain ⟨cX, hcX, heq⟩ := Option.map_eq_some_iff.mp hf'
    exact ⟨cX, hcX, heq.symm⟩
  tables := fun {T} {cv} {caps} hT => by
    have hT₀ : env.canonCoherent.find? T = some (.indInfo cv caps) :=
      Env.find?_canonCoherent_nonThmProj_mpr hT rfl
    have ht := h.tables hT₀
    rwa [Env.find?_canonCoherent, Env.find?_canonCoherent] at ht

theorem find?_eq_none_of {env X : Env md} (hx : EnvExtCoherent env X)
    {k : Key md} (hX : X.find? k = none) : env.find? k = none := by
  have hXe : X.canonCoherent.find? k = none := (Env.find?_canonCoherent_eq_none_iff X k).mpr hX
  exact (Env.find?_canonCoherent_eq_none_iff env k).mp (hx.toEnvExt_canonCoherent.find?_eq_none_of hXe)

theorem find_nonThmProj {env X : Env md} (hx : EnvExtCoherent env X)
    {k : Key md} {c : ConstantInfo md} (hf : env.find? k = some c)
    (hnt : c.isThmOrProj = false) : X.find? k = some c := by
  obtain ⟨cX, hcX, heq⟩ := hx.find hf
  rw [ConstantInfo.canonCoherent_of_nonThmProj hnt] at heq
  rw [ConstantInfo.canonCoherent_eq_nonThmProj_mp heq.symm hnt] at hcX
  exact hcX

theorem find?_isSome_eq_nonThmProj {env X : Env md} (hx : EnvExtCoherent env X)
    {k : Key md} {cX : ConstantInfo md} (hX : X.find? k = some cX)
    (hnt : cX.isThmOrProj = false) (hs : (env.find? k).isSome = true) :
    env.find? k = some cX := by
  cases hf : env.find? k with
  | none => rw [hf] at hs; exact nomatch hs
  | some c =>
    obtain ⟨cX', hcX', heq⟩ := hx.find hf
    rw [hX] at hcX'
    obtain rfl := Option.some.inj hcX'
    rw [ConstantInfo.canonCoherent_of_nonThmProj hnt] at heq
    rw [ConstantInfo.canonCoherent_eq_nonThmProj_mp heq hnt]

theorem find_proj_coh {env X : Env md} (hx : EnvExtCoherent env X)
    {k : Key md} {tbl : ProjTable md} (hf : env.find? k = some (.projInfo tbl)) :
    ∃ tblX, X.find? k = some (.projInfo tblX) ∧
      tbl.canonNonPropGuards = tblX.canonNonPropGuards := by
  obtain ⟨cX, hcX, heq⟩ := hx.find hf
  obtain ⟨tblX, rfl, hcg⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp heq.symm
  exact ⟨tblX, hcX, hcg.symm⟩

theorem find_defnInfo {env X : Env md} (hx : EnvExtCoherent env X)
    {k : Key md} {cv : ConstantVal md} {v : Expr md} {h : ReducibilityHint}
    (hf : env.find? k = some (.defnInfo cv v h)) :
    ∃ hX, X.find? k = some (.defnInfo cv v hX) := by
  obtain ⟨cX, hcX, heq⟩ := hx.find hf
  obtain ⟨_, hX, rfl⟩ := ConstantInfo.canonCoherent_eq_defnInfo_iff.mp heq.symm
  exact ⟨hX, hcX⟩

end EnvExtCoherent

end CohEquivCore

section ThmEquivGuards

private theorem list_append_cancel_right {α : Type} {a b c : List α} (h : a ++ c = b ++ c) :
    a = b := by
  have hrev : c.reverse ++ a.reverse = c.reverse ++ b.reverse := by
    rw [← List.reverse_append, ← List.reverse_append, h]
  have hrev2 : a.reverse = b.reverse := List.append_cancel_left hrev
  simpa only [List.reverse_reverse] using congrArg List.reverse hrev2

private theorem list_all_congr_pc {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      list_all_congr_pc (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem EnvCohEquiv.natLitSupported_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂) :
    natLitSupported env₁ = natLitSupported env₂ := by
  rw [← natLitSupported_eraseThmVals env₁, ← natLitSupported_eraseThmVals env₂]
  exact heq.natLitSupported_erase_eq

theorem EnvCohEquiv.natOpGuard_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂) (c : Key md) :
    natOpGuard env₁ c = natOpGuard env₂ c := by
  unfold natOpGuard
  rw [heq.natLitSupported_eq]
  congr 1
  · congr 1
    apply list_all_congr_pc
    intro n _
    rcases heq.find_cases n with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      rw [h1, h2]
  · split
    · congr 1
      · rcases heq.find_cases boolTrueName with
          ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; rfl
        · rw [h1, h2]; rfl
        · rw [h1, h2]
          obtain ⟨_, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
          simp only [ConstantInfo.toConstantVal, hlps]
        · rw [h1, h2]
      · rcases heq.find_cases boolFalseName with
          ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; rfl
        · rw [h1, h2]; rfl
        · rw [h1, h2]
          obtain ⟨_, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
          simp only [ConstantInfo.toConstantVal, hlps]
        · rw [h1, h2]
    · rfl

theorem EnvCohEquiv.natOpCod_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (c : Key md) (e : Expr md) : natOpCod env₁ c e = natOpCod env₂ c e := by
  unfold natOpCod
  split
  · congr 1
    rcases heq.find_cases boolName with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      obtain ⟨_, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
      simp only [ConstantInfo.toConstantVal, hlps]
    · rw [h1, h2]
  · rfl

theorem EnvCohEquiv.natOpTyPinned_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (c : Key md) (ty : Expr md) : natOpTyPinned env₁ c ty = natOpTyPinned env₂ c ty := by
  unfold natOpTyPinned
  split
  · cases ty with
    | forallE _ body _ => dsimp only; rw [heq.natOpCod_eq]
    | _ => rfl
  · cases ty with
    | forallE _ inner _ =>
      cases inner with
      | forallE _ body _ => dsimp only; rw [heq.natOpCod_eq]
      | _ => rfl
    | _ => rfl

theorem EnvCohEquiv.natOpStoredOk_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (n : Key md) : natOpStoredOk env₁ n = natOpStoredOk env₂ n := by
  unfold natOpStoredOk
  rcases heq.find_cases n with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨c₁, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]; dsimp only; rw [heq.natOpTyPinned_eq]
  · rw [h1, h2]
  · rw [h1, h2]
    cases c₁ with
    | defnInfo cv _ _ => dsimp only; rw [heq.natOpTyPinned_eq]
    | _ => rfl

theorem EnvCohEquiv.divModEnvGuard_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (c : Key md) : divModEnvGuard env₁ c = divModEnvGuard env₂ c := by
  unfold divModEnvGuard
  rw [heq.natOpGuard_eq c]
  have hall : (natOpDeps c).all (natOpStoredOk env₁) = (natOpDeps c).all (natOpStoredOk env₂) :=
    list_all_congr_pc fun n _ => heq.natOpStoredOk_eq n
  have heqA : (env₁.find? eqName == some eqA) = (env₂.find? eqName == some eqA) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => heq.find?_nonThmProj_mp h rfl, fun h => heq.find?_nonThmProj_mpr h rfl⟩
  rw [hall, heqA]
  congr 1
  · congr 1
    rcases heq.find_cases boolTrueName with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      obtain ⟨_, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
      simp only [ConstantInfo.toConstantVal, hlps]
    · rw [h1, h2]
  · rcases heq.find_cases boolFalseName with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      obtain ⟨_, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
      simp only [ConstantInfo.toConstantVal, hlps]
    · rw [h1, h2]

theorem EnvCohEquiv.divModCertGuard_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (c : Key md) (annVal : Expr md) (hyps : List (Expr md)) (eqE proof : Expr md) :
    divModCertGuard env₁ c annVal hyps eqE proof = divModCertGuard env₂ c annVal hyps eqE proof := by
  unfold divModCertGuard
  have hall : (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env₁) =
      (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env₂) :=
    list_all_congr_pc fun e _ => heq.constsResolve_eq e
  rw [heq.constsResolve_eq, hall, heq.constsResolve_eq]

theorem EnvCohEquiv.divModCertsGuard_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (proofs : List (Expr md)) (c : Key md) (annVal : Expr md) :
    divModCertsGuard proofs env₁ c annVal = divModCertsGuard proofs env₂ c annVal := by
  unfold divModCertsGuard
  exact list_all_congr_pc fun p _ => heq.divModCertGuard_eq c annVal p.1.1 p.1.2 p.2

theorem EnvCohEquiv.stdAxiomOk_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (cvA : ConstantVal md) : stdAxiomOk env₁ cvA = stdAxiomOk env₂ cvA := by
  unfold stdAxiomOk
  split
  · congr 1
    congr 1
    · congr 1
      · congr 1
        · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun h => heq.find?_nonThmProj_mp h rfl, fun h => heq.find?_nonThmProj_mpr h rfl⟩
        · rcases heq.find_cases iffName with
            ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
            rw [h1, h2]
      · rcases heq.find_cases iffIntroName with
          ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
          rw [h1, h2]
    · rcases heq.find_cases iffRecName with
        ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        rw [h1, h2]
  · split
    · congr 1
      congr 1
      · congr 1
        · rcases heq.find_cases nonemptyName with
            ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
            rw [h1, h2]
        · rcases heq.find_cases nonemptyIntroName with
            ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
            rw [h1, h2]
      · rcases heq.find_cases nonemptyRecName with
          ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
          rw [h1, h2]
    · rfl

theorem EnvCohEquiv.nestedRuleShape_eq {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvCohEquiv env₁ env₂) (hS : EnvCohEquiv envS₁ envS₂)
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP cnP j : Nat) :
    nestedRuleShape env₁ envS₁ cvName lps tyA mI rP cnP j =
      nestedRuleShape env₂ envS₂ cvName lps tyA mI rP cnP j := by
  unfold nestedRuleShape
  rw [h₁.findCV?_eq]
  have hall : ∀ pins : List (Expr md),
      pins.all (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
        p.constsResolve envS₁ && p.allLevelParamsDefined lps) =
      pins.all (fun p => !p.hasFvar && p.looseBVarsBounded rP &&
        p.constsResolve envS₂ && p.allLevelParamsDefined lps) :=
    fun pins => list_all_congr_pc fun p _ => by rw [hS.constsResolve_eq p]
  split
  · cases tyA.stripPis mI with
    | none => rfl
    | some pr =>
      rcases pr with ⟨_, body⟩
      cases body with
      | forallE dom _ _ =>
        dsimp only
        cases dom.getAppFn with
        | const _ _ => dsimp only; rw [hall]
        | _ => rfl
      | _ => rfl
  · rfl

theorem EnvCohEquiv.recRuleKOf_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (ctor : Key md) : recRuleKOf env₁.find? ctor = recRuleKOf env₂.find? ctor := by
  unfold recRuleKOf
  rcases heq.find_cases ctor with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨c, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]
    cases c with
    | ctorInfo cvj _ cnF =>
      dsimp only
      cases (cvj.type.piResult).getAppFn with
      | const T _ =>
        dsimp only
        rcases heq.find_cases T with
          ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2⟩ | ⟨_, _, _, _, ht1, ht2⟩ | ⟨_, _, ht1, ht2, _⟩ | ⟨_, ht1, ht2⟩ <;>
          rw [ht1, ht2]
      | _ => rfl
    | _ => rfl

theorem EnvCohEquiv.recRuleEtaOf_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (recName ctor : Key md) :
    recRuleEtaOf env₁.find? recName ctor = recRuleEtaOf env₂.find? recName ctor := by
  unfold recRuleEtaOf
  rcases heq.find_cases ctor with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨c, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]
    cases c with
    | ctorInfo cvj _ _ =>
      dsimp only
      cases (cvj.type.piResult).getAppFn with
      | const T _ =>
        dsimp only
        rcases heq.find_cases T with
          ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2⟩ | ⟨_, _, _, _, ht1, ht2⟩ | ⟨_, _, ht1, ht2, _⟩ | ⟨_, ht1, ht2⟩ <;>
          rw [ht1, ht2]
      | _ => rfl
    | _ => rfl

theorem EnvCohEquiv.recRuleBits_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (recName : Key md) (rl : RecRule md) :
    recRuleBits env₁.find? recName rl = recRuleBits env₂.find? recName rl := by
  unfold recRuleBits
  rw [heq.recRuleKOf_eq, heq.recRuleEtaOf_eq]

theorem EnvCohEquiv.sumRules_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      sumRules env₁.find? recName nP mI rP recTy cs rhss =
        sumRules env₂.find? recName nP mI rP recTy cs rhss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, rhs :: rhss => by
    simp only [sumRules, heq.recRuleBits_eq, heq.sumRules_eq recName nP mI rP recTy cs rhss]

theorem EnvCohEquiv.nativeOpenedOk_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (cty : Expr md) (nF : Nat)
    (ks : List RecFieldKind) :
    nativeOpenedOk env₁ T lps nP nIdx cty nF ks =
      nativeOpenedOk env₂ T lps nP nIdx cty nF ks := by
  have hsh : ∀ e : Expr md, e.constsResolveShallow env₁ = e.constsResolveShallow env₂ :=
    fun e => heq.constsResolve_eq e.eraseFvarTypes
  unfold nativeOpenedOk
  cases openPisAtFvars nP cty 0 with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨fvsP, crest⟩
    dsimp only
    cases openPisAtFvars nF crest nP with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨xFvs, xrest⟩
      dsimp only
      congr 1
      · exact list_all_congr_pc fun e _ => hsh e
      · apply list_all_congr_pc
        intro i _
        cases xFvs[i]? with
        | none => rfl
        | some x =>
          cases ks.getD i .ordinary with
          | ordinary => exact hsh _
          | recursive =>
            dsimp only
            have hr : (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₁) =
                (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₂) :=
              list_all_congr_pc fun e _ => hsh e
            rw [hr]
          | reflexive =>
            dsimp only
            cases openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
            | none => rfl
            | some q =>
              rcases q with ⟨afvs, body⟩
              dsimp only
              have ha : afvs.all (fun a => a.fvarTypeD.constsResolveShallow env₁) =
                  afvs.all (fun a => a.fvarTypeD.constsResolveShallow env₂) :=
                list_all_congr_pc fun a _ => hsh _
              have hb : (body.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₁) =
                  (body.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₂) :=
                list_all_congr_pc fun e _ => hsh e
              rw [ha, hb]
          | negative | unsupported => rfl

theorem EnvCohEquiv.nativeFieldsOk_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind)) :
    nativeFieldsOk env₁ T lps nP nIdx ctorsA kinds =
      nativeFieldsOk env₂ T lps nP nIdx ctorsA kinds := by
  unfold nativeFieldsOk
  congr 1
  apply list_all_congr_pc
  intro j _
  cases ctorsA[j]? with
  | none => rfl
  | some cA =>
    cases kinds[j]? with
    | none => rfl
    | some ks => dsimp only; rw [heq.nativeOpenedOk_eq]

theorem EnvCohEquiv.checkNativeRules_ok {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {rlps : List LevelParam} {T : Key md} {lps : List LevelParam}
    {elim : LevelParam} {large : Bool} {nP nIdx : Nat} {tty : Expr md}
    {ctors : List (Key md × Nat × Expr md × List Nat)} {recC : Key md} {rlvls : List Level} :
    ∀ {k j : Nat} {rhss : List (Expr md)},
      checkNativeRules (m := CheckM md) env₁ rlps T lps elim large nP nIdx tty ctors recC rlvls k j = .ok rhss →
      checkNativeRules (m := CheckM md) env₂ rlps T lps elim large nP nIdx tty ctors recC rlvls k j = .ok rhss
  | 0, _, _, h => h
  | k + 1, j, rhss, h => by
    unfold checkNativeRules at h ⊢
    obtain ⟨rhs, hrh, h⟩ := Ix.Kernel.exceptBind_ok h
    by_cases h1 : (rhs.allLevelParamsDefined rlps && rhs.constsResolve env₁ &&
        rhs.looseBVarsBounded 0 && !rhs.hasFvar) = true
    · rw [if_pos h1] at h
      have h1' : (rhs.allLevelParamsDefined rlps && rhs.constsResolve env₂ &&
          rhs.looseBVarsBounded 0 && !rhs.hasFvar) = true := by
        rw [← heq.constsResolve_eq rhs]; exact h1
      obtain ⟨rest, hrest, h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hrest₂ := heq.checkNativeRules_ok hrest
      rw [hrh]
      simp only [bind, Except.bind]
      rw [if_pos h1']
      simp only [hrest₂, pure, Except.pure]
    · rw [if_neg h1] at h
      exfalso
      simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem EnvCohEquiv.consSumCtors_same {nP : Nat} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {env₁ env₂ : Env md},
      EnvCohEquiv env₁ env₂ →
      EnvCohEquiv (consSumCtors nP ctorsA env₁) (consSumCtors nP ctorsA env₂)
  | [], _, _, h => h
  | c :: _, _, _, h => by
    simp only [consSumCtors]
    exact EnvCohEquiv.consSumCtors_same (h.cons_same (.ctorInfo c.1 nP c.2))

theorem EnvCohEquiv.checkStructProjTable_eq {env₁ env₂ env₁' : Env md}
    (heq : EnvCohEquiv env₁ env₂)
    {T C : Key md} {lps : List LevelParam} {nP nF : Nat} {resSort : Level}
    {guards : List Level} {off : Nat} {cvCa : ConstantVal md}
    (h : checkStructProjTable (m := CheckM md) T C lps nP nF resSort guards off cvCa env₁ = .ok env₁') :
    ∃ tbl, env₁' = ⟨.projInfo tbl :: env₁.consts⟩ ∧
      checkStructProjTable (m := CheckM md) T C lps nP nF resSort guards off cvCa env₂ =
        .ok ⟨.projInfo tbl :: env₂.consts⟩ := by
  obtain ⟨bodies, hb, ⟨hsize, hall⟩, hfn, ht, rfl⟩ := Ix.Kernel.checkStructProjTable_inv h
  have hall₂ : bodies.all (fun b => !b.hasFvar &&
      b.allLevelParamsDefined lps && b.constsResolve env₂ &&
      b.looseBVarsBounded (nP + 1)) = true := by
    refine Array.all_eq_true_iff_forall_mem.mpr fun b hbm => ?_
    have hbi := (Array.all_eq_true_iff_forall_mem.mp hall) b hbm
    rw [← heq.constsResolve_eq b]
    exact hbi
  have hfn₂ : (List.range nF).all (fun j => (env₂.find? (projFnName T j)).isNone) = true := by
    rw [← list_all_congr_pc fun j _ => heq.find?_isNone (projFnName T j)]
    exact hfn
  have ht₂ : env₂.find? (projTableName T) = none :=
    (heq.find?_eq_none_iff (projTableName T)).mp ht
  exact ⟨⟨T, lps, nP, C, nF, resSort, bodies, guards, off⟩, rfl,
    checkStructProjTable_of hb ⟨hsize, hall₂⟩ hfn₂ ht₂⟩

theorem EnvCohEquiv.checkNativeTable_eq {env₁ env₂ env₁' : Env md}
    (heq : EnvCohEquiv env₁ env₂)
    {p : NativeParts md} {ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (h : checkNativeTable (m := CheckM md) p ctorsA sortss env₁ = .ok env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      checkNativeTable (m := CheckM md) p ctorsA sortss env₂ = .ok ⟨added ++ env₂.consts⟩ := by
  unfold checkNativeTable at h ⊢
  cases ctorsA with
  | nil =>
    obtain rfl := Except.ok.inj h; exact ⟨[], rfl, rfl⟩
  | cons cA restC =>
    cases restC with
    | cons _ _ => obtain rfl := Except.ok.inj h; exact ⟨[], rfl, rfl⟩
    | nil =>
      cases sortss with
      | nil => obtain rfl := Except.ok.inj h; exact ⟨[], rfl, rfl⟩
      | cons sorts restS =>
        cases restS with
        | cons _ _ => obtain rfl := Except.ok.inj h; exact ⟨[], rfl, rfl⟩
        | nil =>
          dsimp only at h ⊢
          by_cases h0 : (p.nIdx == 0) = true
          · rw [if_pos h0] at h ⊢
            obtain ⟨tbl, rfl, h2⟩ := heq.checkStructProjTable_eq h
            exact ⟨[.projInfo tbl], rfl, h2⟩
          · rw [if_neg h0] at h ⊢
            obtain rfl := Except.ok.inj h
            exact ⟨[], rfl, rfl⟩

theorem EnvCohEquiv.wrapperArity_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (w : Key md) : wrapperArity env₁.find? w = wrapperArity env₂.find? w := by
  unfold wrapperArity
  rcases heq.find_cases w with
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    rw [h1, h2]

theorem EnvCohEquiv.consumeWrapper_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (t : Expr md) : consumeWrapper env₁.find? t = consumeWrapper env₂.find? t := by
  unfold consumeWrapper
  cases t.getAppFn with
  | const w _ =>
    cases t.getAppArgs with
    | nil => rfl
    | cons _ _ => simp only [heq.wrapperArity_eq]
  | _ => rfl

end ThmEquivGuards

namespace Semantics

mutual

theorem WrapRel.of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂) :
    ∀ {g d : Expr md}, WrapRel env₁.find? g d → WrapRel env₂.find? g d
  | _, _, .bvar i => .bvar i
  | _, _, .fvar h => .fvar (WrapRel.of_cohEquiv heq h)
  | _, _, .sort h => .sort h
  | _, _, .const h => .const h
  | _, _, .lit l => .lit l
  | _, _, .app hf ha => .app (WrapRel.of_cohEquiv heq hf) (WrapRel.of_cohEquiv heq ha)
  | _, _, .lam hpw ht hb => .lam hpw (WrapDom.of_cohEquiv heq ht) (WrapRel.of_cohEquiv heq hb)
  | _, _, .forallE hpw ht hb => .forallE hpw (WrapDom.of_cohEquiv heq ht) (WrapRel.of_cohEquiv heq hb)
  | _, _, .letE ht hv hb =>
    .letE (WrapRel.of_cohEquiv heq ht) (WrapRel.of_cohEquiv heq hv) (WrapRel.of_cohEquiv heq hb)
  | _, _, .proj h => .proj (WrapRel.of_cohEquiv heq h)
  | _, _, .zeta h => .zeta (WrapRel.of_cohEquiv heq h)

theorem WrapDom.of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂) :
    ∀ {t t' : Expr md}, WrapDom env₁.find? t t' → WrapDom env₂.find? t t'
  | _, _, .keep h => .keep (WrapRel.of_cohEquiv heq h)
  | _, _, .consume hc hr =>
    .consume (by rw [← heq.consumeWrapper_eq]; exact hc) (WrapDom.of_cohEquiv heq hr)

end

theorem ConsumeStar.of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {t c : Expr md} (h : ConsumeStar env₁.find? t c) : ConsumeStar env₂.find? t c := by
  induction h with
  | refl t => exact .refl t
  | step hc _ ih => exact .step (by rw [← heq.consumeWrapper_eq]; exact hc) ih

theorem SymWrapT.of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {a b : Expr md} (h : SymWrapT env₁.find? a b) : SymWrapT env₂.find? a b := by
  induction h with
  | bvar i => exact .bvar i
  | fvar i t t' => exact .fvar i t t'
  | sort h => exact .sort h
  | const h => exact .const h
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lamL hpw hc _ _ ih1 ih2 => exact .lamL hpw (hc.of_cohEquiv heq) ih1 ih2
  | lamR hpw hc _ _ ih1 ih2 => exact .lamR hpw (hc.of_cohEquiv heq) ih1 ih2
  | forallEL hpw hc _ _ ih1 ih2 => exact .forallEL hpw (hc.of_cohEquiv heq) ih1 ih2
  | forallER hpw hc _ _ ih1 ih2 => exact .forallER hpw (hc.of_cohEquiv heq) ih1 ih2
  | proj _ ih => exact .proj ih

theorem TwinRuleMatch.of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {f : Key md → Key md} {tyW' rhsC rhsW' : Expr md}
    (h : TwinRuleMatch env₁.find? f tyW' rhsC rhsW') :
    TwinRuleMatch env₂.find? f tyW' rhsC rhsW' :=
  ⟨h.1.of_cohEquiv heq, h.2⟩

/-! ### Symmetric `EnvCohEquiv` congruence for every `rulesJND` declaration record -/

theorem rulesJND_infer_of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {d : Nat} {e t : Expr md} (h : rulesJND.infer env₁ d e t) : rulesJND.infer env₂ d e t :=
  inferND_of_cohEquiv heq h

theorem rulesJND_defeq_of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {d : Nat} {a b : Expr md} (h : rulesJND.defeq env₁ d a b) : rulesJND.defeq env₂ d a b :=
  defEqND_of_cohEquiv heq h

theorem rulesJND_sort_of_cohEquiv {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {d : Nat} {t : Expr md} {u : Level} (h : rulesJND.sort env₁ d t u) :
    rulesJND.sort env₂ d t u :=
  redND_of_cohEquiv heq h

theorem ConstantValRunJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {cv : ConstantVal md} {type' : Expr md}
    (h : ConstantValRunJ rulesJND env₁ cv type') : ConstantValRunJ rulesJND env₂ cv type' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, stype, u, h10, h11⟩ := h
  exact ⟨by rw [← heq.find?_isNone]; exact h1, h2, h3, h4, h5, h6, h7, h8,
    by rw [← heq.constsResolve_eq]; exact h9, stype, u,
    rulesJND_infer_of_cohEquiv heq h10, rulesJND_sort_of_cohEquiv heq h11⟩

theorem ConstantValCheckJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {cv cv' : ConstantVal md} (h : ConstantValCheckJ rulesJND env₁ cv cv') :
    ConstantValCheckJ rulesJND env₂ cv cv' := by
  obtain ⟨type', hcv, hq⟩ := h
  exact ⟨type', hcv.congr_cohEquiv_rulesJND heq, hq⟩

theorem ValueFrontRunJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {cv : ConstantVal md} {value type' value' : Expr md}
    (h : ValueFrontRunJ rulesJND env₁ cv value type' value') :
    ValueFrontRunJ rulesJND env₂ cv value type' value' := by
  obtain ⟨h1, h2, h3, h4, h5, vtype, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, by rw [← heq.constsResolve_eq]; exact h5, vtype,
    rulesJND_infer_of_cohEquiv heq h6, rulesJND_defeq_of_cohEquiv heq h7⟩

theorem DivModCertsJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {c : Key md} {annVal : Expr md} :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      DivModCertsJ rulesJND env₁ c annVal stmts proofs →
      DivModCertsJ rulesJND env₂ c annVal stmts proofs
  | _, _, .nil => .nil
  | _, _, .cons hg ha hi hd rest =>
    .cons (by rw [← heq.divModCertGuard_eq]; exact hg) ha
      (rulesJND_infer_of_cohEquiv heq hi) (rulesJND_defeq_of_cohEquiv heq hd)
      (DivModCertsJ.congr_cohEquiv_rulesJND heq rest)

theorem BasisInstallRun.congr_cohEquiv :
    ∀ {cis : List (ConstantInfo md)} {env₁ env₁' env₂ : Env md},
      EnvCohEquiv env₁ env₂ →
      BasisInstallRun env₁ cis env₁' →
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧ BasisInstallRun env₂ cis ⟨added ++ env₂.consts⟩
  | [], env₁, env₁', env₂, _, h => by
    subst h; exact ⟨[], rfl, rfl⟩
  | ci :: rest, env₁, env₁', env₂, heq, ⟨hnone, hrest⟩ => by
    obtain ⟨added, h1, h2⟩ := BasisInstallRun.congr_cohEquiv (heq.cons_same ci) hrest
    refine ⟨added ++ [ci], by rw [h1]; simp [List.append_assoc], ?_⟩
    refine ⟨by rw [← heq.find?_isNone]; exact hnone, ?_⟩
    simpa [List.append_assoc] using h2

theorem DeclBasisRun.congr_cohEquiv {env₁ env₁' env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {kind : BasisKind} (h : DeclBasisRun env₁ kind env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧ DeclBasisRun env₂ kind ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hEq, hinst⟩ := h
  obtain ⟨added, rfl, hinst₂⟩ := BasisInstallRun.congr_cohEquiv heq hinst
  exact ⟨added, rfl, fun hk => heq.find?_nonThmProj_mp (hEq hk) rfl, hinst₂⟩

theorem DefEqListJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {d : Nat} : ∀ {as bs : List (Expr md)},
      DefEqListJ rulesJND env₁ d as bs → DefEqListJ rulesJND env₂ d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ =>
    ⟨rulesJND_defeq_of_cohEquiv heq h1, DefEqListJ.congr_cohEquiv_rulesJND heq h2⟩

theorem TypedListJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {d : Nat} : ∀ {as bs : List (Expr md)},
      TypedListJ rulesJND env₁ d as bs → TypedListJ rulesJND env₂ d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨ty, hi, hd⟩, h2⟩ =>
    ⟨⟨ty, rulesJND_infer_of_cohEquiv heq hi, rulesJND_defeq_of_cohEquiv heq hd⟩,
     TypedListJ.congr_cohEquiv_rulesJND heq h2⟩

theorem IotaRunsJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {depth : Nat} {idxL idxR domL domR preL preR lamL lamR : List (Expr md)}
    {rhsS rhsApplied alphaS lhsS : Expr md}
    (h : IotaRunsJ rulesJND env₁ depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS) :
    IotaRunsJ rulesJND env₂ depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨tl, h6a, h6b⟩, ⟨tr, h7a, h7b⟩⟩ := h
  exact ⟨h1.congr_cohEquiv_rulesJND heq, h2.congr_cohEquiv_rulesJND heq,
    h3.congr_cohEquiv_rulesJND heq, h4.congr_cohEquiv_rulesJND heq,
    rulesJND_defeq_of_cohEquiv heq h5,
    ⟨tl, rulesJND_infer_of_cohEquiv heq h6a, rulesJND_defeq_of_cohEquiv heq h6b⟩,
    ⟨tr, rulesJND_infer_of_cohEquiv heq h7a, rulesJND_defeq_of_cohEquiv heq h7b⟩⟩

theorem MemberValRunJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {blockNames : List (Key md)} {cv cvA : ConstantVal md}
    (h : MemberValRunJ rulesJND env₁ blockNames cv cvA) :
    MemberValRunJ rulesJND env₂ blockNames cv cvA := by
  obtain ⟨type', hcv, heqA, hsuf, cvm, mval, hint, hfm, hlps, hty⟩ := h
  have hcanon : env₂.canonCoherent.find? (auxKey cvA.name .model) =
      some (.defnInfo cvm mval .opaque) := by
    rw [Env.find?_canonCoherent, ← heq (auxKey cvA.name .model), hfm]; rfl
  obtain ⟨_, hint₂, hfm₂⟩ := Env.find?_canonCoherent_defnInfo_iff.mp hcanon
  exact ⟨type', hcv.congr_cohEquiv_rulesJND heq, heqA, hsuf, cvm, mval, hint₂, hfm₂, hlps, hty⟩

theorem IndMembersRunJ.congr_cohEquiv_rulesJND {blockNames : List (Key md)} {caps : IndCaps md} :
    ∀ {cs : List (ConstantInfo md)} {env₁ env₁' env₂ : Env md},
      EnvCohEquiv env₁ env₂ →
      IndMembersRunJ rulesJND blockNames caps env₁ cs env₁' →
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        IndMembersRunJ rulesJND blockNames caps env₂ cs ⟨added ++ env₂.consts⟩
  | [], env₁, env₁', env₂, _, h => by subst h; exact ⟨[], rfl, rfl⟩
  | ci :: rest, env₁, env₁', env₂, heq, ⟨cvA, hmv, hrest⟩ => by
    cases ci with
    | indInfo _ _ =>
      obtain ⟨added, h1, h2⟩ :=
        IndMembersRunJ.congr_cohEquiv_rulesJND (heq.cons_same (.indInfo cvA caps)) hrest
      exact ⟨added ++ [.indInfo cvA caps], by rw [h1]; simp [List.append_assoc],
        ⟨cvA, hmv.congr_cohEquiv_rulesJND heq, by simpa [List.append_assoc] using h2⟩⟩
    | ctorInfo _ nP nF =>
      obtain ⟨added, h1, h2⟩ :=
        IndMembersRunJ.congr_cohEquiv_rulesJND (heq.cons_same (.ctorInfo cvA nP nF)) hrest
      exact ⟨added ++ [.ctorInfo cvA nP nF], by rw [h1]; simp [List.append_assoc],
        ⟨cvA, hmv.congr_cohEquiv_rulesJND heq, by simpa [List.append_assoc] using h2⟩⟩
    | _ => exact nomatch hrest

theorem ProvisionRecsRunJ.congr_cohEquiv_rulesJND {blockNames : List (Key md)} :
    ∀ {recs : List (ConstantInfo md)} {env₁ envS₁ env₂ : Env md}
      {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      EnvCohEquiv env₁ env₂ →
      ProvisionRecsRunJ rulesJND blockNames env₁ recs envS₁ checked →
      ∃ added, envS₁ = ⟨added ++ env₁.consts⟩ ∧
        ProvisionRecsRunJ rulesJND blockNames env₂ recs ⟨added ++ env₂.consts⟩ checked
  | [], env₁, envS₁, env₂, checked, _, ⟨h1, h2⟩ => by
    subst h1; exact ⟨[], rfl, rfl, h2⟩
  | ci :: rest, env₁, envS₁, env₂, checked, heq, ⟨cvA, mI, rP, rules, rest', hci, hmv, hrest, hchk⟩ => by
    obtain ⟨added, h1, h2⟩ :=
      ProvisionRecsRunJ.congr_cohEquiv_rulesJND (heq.cons_same (.recInfo cvA mI rP [])) hrest
    exact ⟨added ++ [.recInfo cvA mI rP []], by rw [h1]; simp [List.append_assoc],
      ⟨cvA, mI, rP, rules, rest', hci, hmv.congr_cohEquiv_rulesJND heq,
        by simpa [List.append_assoc] using h2, hchk⟩⟩

theorem IotaThmRunJ.congr_cohEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvCohEquiv env₁ env₂) (hS : EnvCohEquiv envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    (h : IotaThmRunJ rulesJND env₁ envS₁ f cvName lps tyA mI rP j r cvj cnP cnF rhsA) :
    IotaThmRunJ rulesJND env₂ envS₂ f cvName lps tyA mI rP j r cvj cnP cnF rhsA := by
  obtain ⟨cvt, fvs, tbody, hfcv, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP, crest2, ldoms, lrest,
    g1, g2, g3, g4, g5, g6, ldomsL, lrest2, k1, k2, k3⟩ := h
  exact ⟨cvt, fvs, tbody, by rw [← h₁.findCV?_eq]; exact hfcv, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP, crest2, ldoms, lrest,
    g1, g2, g3, g4, g5, g6, ldomsL, lrest2, k1,
    k2.congr_cohEquiv_rulesJND hS, k3.congr_cohEquiv_rulesJND hS⟩

theorem IotaThmNRunJ.congr_cohEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvCohEquiv env₁ env₂) (hS : EnvCohEquiv envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    {lvls : List Level} {pins : List (Expr md)}
    (h : IotaThmNRunJ rulesJND env₁ envS₁ f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins) :
    IotaThmNRunJ rulesJND env₂ envS₂ f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins := by
  obtain ⟨hnest, cvt, fvs, tbody, hfcv, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP, crestP, xFvsP, ldoms,
    g1, g2, g3, g4, g5, ldomsL, lrest2, k1, k2, k3⟩ := h
  exact ⟨by rw [← h₁.nestedRuleShape_eq hS]; exact hnest,
    cvt, fvs, tbody, by rw [← h₁.findCV?_eq]; exact hfcv, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP, crestP, xFvsP, ldoms,
    g1, g2, g3, g4, g5, ldomsL, lrest2, k1,
    k2.congr_cohEquiv_rulesJND hS, k3.congr_cohEquiv_rulesJND hS⟩

theorem IotaRuleRunJ.congr_cohEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvCohEquiv env₁ env₂) (hS : EnvCohEquiv envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r r' : RecRule md}
    (h : IotaRuleRunJ rulesJND env₁ envS₁ f cvName lps tyA mI rP j r r') :
    IotaRuleRunJ rulesJND env₂ envS₂ f cvName lps tyA mI rP j r r' := by
  obtain ⟨cvj, cnP, cnF, rhsA, hfc, h2, h3, h4, h5, h6, h7, h8, ⟨t', h9⟩, fire, h10, hbr⟩ := h
  refine ⟨cvj, cnP, cnF, rhsA, h₁.find?_nonThmProj_mp hfc rfl,
    h2, h3, h4, h5, h6, by rw [← hS.constsResolve_eq]; exact h7, h8,
    ⟨t', rulesJND_infer_of_cohEquiv hS h9⟩, fire, by rw [← h₁.recRuleBits_eq]; exact h10, ?_⟩
  rcases hbr with ⟨hp, hf, hthm⟩ | ⟨hp, lvls, pins, hf, hthm⟩
  · exact Or.inl ⟨hp, hf, hthm.congr_cohEquiv_rulesJND h₁ hS⟩
  · exact Or.inr ⟨hp, lvls, pins, hf, hthm.congr_cohEquiv_rulesJND h₁ hS⟩

theorem IotaRulesRunJ.congr_cohEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvCohEquiv env₁ env₂) (hS : EnvCohEquiv envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP : Nat} :
    ∀ {j : Nat} {rs out : List (RecRule md)},
      IotaRulesRunJ rulesJND env₁ envS₁ f cvName lps tyA mI rP j rs out →
      IotaRulesRunJ rulesJND env₂ envS₂ f cvName lps tyA mI rP j rs out
  | _, [], _, h => h
  | _, _ :: _, _, ⟨r', rest', hr, hrest, hout⟩ =>
    ⟨r', rest', hr.congr_cohEquiv_rulesJND h₁ hS,
      IotaRulesRunJ.congr_cohEquiv_rulesJND h₁ hS hrest, hout⟩

theorem IndRecsFoldRunJ.congr_cohEquiv_rulesJND {blockNames : List (Key md)}
    {envB₁ envB₂ envS₁ envS₂ : Env md} (hB : EnvCohEquiv envB₁ envB₂) (hS : EnvCohEquiv envS₁ envS₂) :
    ∀ {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))}
      {acc₁ out₁ acc₂ : Env md},
      IndRecsFoldRunJ rulesJND blockNames envB₁ envS₁ acc₁ checked out₁ →
      ∃ added, out₁ = ⟨added ++ acc₁.consts⟩ ∧
        IndRecsFoldRunJ rulesJND blockNames envB₂ envS₂ acc₂ checked ⟨added ++ acc₂.consts⟩
  | [], acc₁, out₁, acc₂, h => by subst h; exact ⟨[], rfl, rfl⟩
  | c :: rest, acc₁, out₁, acc₂, ⟨rules', hrules, hrest⟩ => by
    obtain ⟨added, h1, h2⟩ :=
      IndRecsFoldRunJ.congr_cohEquiv_rulesJND hB hS (acc₂ := ⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: acc₂.consts⟩) hrest
    exact ⟨added ++ [.recInfo c.1 c.2.1 c.2.2.1 rules'], by rw [h1]; simp [List.append_assoc],
      ⟨rules', hrules.congr_cohEquiv_rulesJND hB hS, by simpa [List.append_assoc] using h2⟩⟩

theorem DeclIndRunJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {block : List (ConstantInfo md)} (h : DeclIndRunJ rulesJND env₁ block env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclIndRunJ rulesJND env₂ block ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hsplit, envM₁, hmem, hrecs⟩ := h
  obtain ⟨addM, rfl, hmem₂⟩ := IndMembersRunJ.congr_cohEquiv_rulesJND heq hmem
  have heqM : EnvCohEquiv ⟨addM ++ env₁.consts⟩ ⟨addM ++ env₂.consts⟩ := heq.append_same addM
  rcases hrecs with ⟨h0, rfl⟩ | ⟨hne, heqA, envS₁, checked, hprov, hfold⟩
  · exact ⟨addM, rfl, hsplit, ⟨addM ++ env₂.consts⟩, hmem₂, Or.inl ⟨h0, rfl⟩⟩
  · obtain ⟨addP, rfl, hprov₂⟩ := ProvisionRecsRunJ.congr_cohEquiv_rulesJND heqM hprov
    have heqS : EnvCohEquiv ⟨addP ++ (addM ++ env₁.consts)⟩ ⟨addP ++ (addM ++ env₂.consts)⟩ :=
      heqM.append_same addP
    obtain ⟨addR, rfl, hfold₂⟩ :=
      IndRecsFoldRunJ.congr_cohEquiv_rulesJND heqM heqS (acc₂ := ⟨addM ++ env₂.consts⟩) hfold
    refine ⟨addR ++ addM, by simp [List.append_assoc], hsplit, ⟨addM ++ env₂.consts⟩, hmem₂,
      Or.inr ⟨hne, heqM.find?_nonThmProj_mp heqA rfl,
        ⟨addP ++ (addM ++ env₂.consts)⟩, checked, hprov₂, by simpa [List.append_assoc] using hfold₂⟩⟩

theorem SumIndRunJ.congr_cohEquiv_rulesJND {env₁ env₂ envI₁ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {p p' : InductiveShape md} {capsOf : InductiveShape md → IndCaps md} {cvTa : ConstantVal md}
    (h : SumIndRunJ rulesJND env₁ p capsOf envI₁ cvTa p') :
    ∃ ci, envI₁ = ⟨ci :: env₁.consts⟩ ∧
      SumIndRunJ rulesJND env₂ p capsOf ⟨ci :: env₂.consts⟩ cvTa p' := by
  obtain ⟨cvTa₀, s, bs, cvS, h1, h2, h3, h4, h5, rfl⟩ := h
  refine ⟨.indInfo cvS (capsOf p'), rfl, cvTa₀, s, bs, cvS,
    h1.congr_cohEquiv_rulesJND heq, ?_, h3, ?_, h5, rfl⟩
  · rcases h2 with rfl | ⟨ty, hty⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty, hty.congr_cohEquiv_rulesJND heq⟩
  · rcases h4 with h4a | ⟨h4a, h4b, h4c⟩
    · exact Or.inl h4a
    · exact Or.inr ⟨h4a, rulesJND_defeq_of_cohEquiv heq h4b, h4c⟩

theorem FieldSortsJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {isProp large : Bool} {s : Level} {nP n : Nat} {fvs idxArgs : List (Expr md)}
    {sorts : List Level} (h : FieldSortsJ rulesJND env₁ isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ rulesJND env₂ isProp large s nP fvs idxArgs n sorts := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, h1, h2, h3, h4, h5, h6⟩ := h.2 i hi
  exact ⟨fv, ty, u, h1, h2, rulesJND_infer_of_cohEquiv heq h3,
    rulesJND_sort_of_cohEquiv heq h4, h5, h6⟩

theorem SumCtorRunJ.congr_cohEquiv_rulesJND {env₀₁ env₀₂ env₁ env₂ : Env md}
    (h₀ : EnvCohEquiv env₀₁ env₀₂) (h₁ : EnvCohEquiv env₁ env₂)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal md} {nF : Nat} {cvTa cvCa : ConstantVal md}
    {sorts : List Level}
    (h : SumCtorRunJ rulesJND env₀₁ env₁ T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    SumCtorRunJ rulesJND env₀₂ env₂ T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨⟨cvCa₀, hc0, hbr⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    g1, g2, hdoms, g3, g4, g5, g6, g7⟩ := h
  refine ⟨⟨cvCa₀, hc0.congr_cohEquiv_rulesJND h₁, ?_⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    g1, g2, ?_, g3, g4,
    fun x hx => by rw [← h₀.constsResolve_eq]; exact g5 x hx,
    fun e he => by rw [← h₀.constsResolve_eq]; exact g6 e he,
    g7.congr_cohEquiv_rulesJND h₁⟩
  · rcases hbr with rfl | ⟨ty', hty'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty', hty'.congr_cohEquiv_rulesJND h₁⟩
  · rcases hdoms with hd | hd
    · exact Or.inl fun i hi => by
        obtain ⟨a, b, ha, hb, hde⟩ := hd i hi
        exact ⟨a, b, ha, hb, rulesJND_defeq_of_cohEquiv h₁ hde⟩
    · exact Or.inr fun i hi => by
        obtain ⟨a, b, a', ha, hb, he, hde, hl⟩ := hd i hi
        exact ⟨a, b, a', ha, hb, he, rulesJND_defeq_of_cohEquiv h₁ hde, hl⟩

theorem SumCtorsRunJ.congr_cohEquiv_rulesJND {env₀₁ env₀₂ env₁ env₂ : Env md}
    (h₀ : EnvCohEquiv env₀₁ env₀₂) (h₁ : EnvCohEquiv env₁ env₂)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvTa : ConstantVal md} {cs ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)}
    (h : SumCtorsRunJ rulesJND env₀₁ env₁ T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    SumCtorsRunJ rulesJND env₀₂ env₂ T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  refine ⟨h.1, h.2.1, fun j c cA hcs hcA => ?_⟩
  obtain ⟨hnf, sorts, hs, hc⟩ := h.2.2 j c cA hcs hcA
  exact ⟨hnf, sorts, hs, hc.congr_cohEquiv_rulesJND h₀ h₁⟩

private theorem consSumCtors_consts (nP : Nat) :
    ∀ (ctorsA : List (ConstantVal md × Nat)) (env : Env md),
      ∃ cs, (consSumCtors nP ctorsA env).consts = cs ++ env.consts ∧
        ∀ env' : Env md, (consSumCtors nP ctorsA env').consts = cs ++ env'.consts
  | [], _ => ⟨[], rfl, fun _ => rfl⟩
  | c :: rest, env => by
    obtain ⟨cs, h1, h2⟩ := consSumCtors_consts nP rest ⟨.ctorInfo c.1 nP c.2 :: env.consts⟩
    refine ⟨cs ++ [.ctorInfo c.1 nP c.2], ?_, fun env' => ?_⟩
    · simp only [consSumCtors, h1, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [consSumCtors, h2, List.append_assoc, List.cons_append, List.nil_append]

theorem NativeRecJ.congr_cohEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    {p : NativeParts md} {cvTa : ConstantVal md} {ctorsA : List (ConstantVal md × Nat)}
    {cvRa : ConstantVal md} {rhss : List (Expr md)}
    (h : NativeRecJ rulesJND env₁ p cvTa ctorsA cvRa rhss) :
    NativeRecJ rulesJND env₂ p cvTa ctorsA cvRa rhss := by
  obtain ⟨cvRg, rhsG, ⟨h1, h2, cvRi, recTy, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hst⟩ := h
  refine ⟨cvRg, rhsG, ⟨h1, h2, cvRi, recTy, h3.congr_cohEquiv_rulesJND heq, h4, h5,
    by rw [← heq.constsResolve_eq]; exact h6, h7, h8, rulesJND_defeq_of_cohEquiv heq h9,
    (heq.cons_same _).checkNativeRules_ok h10, h11⟩, ?_⟩
  rcases hst with hs1 | ⟨cvRi', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
  · exact Or.inl hs1
  · exact Or.inr ⟨cvRi', h1'.congr_cohEquiv_rulesJND heq, h2', h3'.of_cohEquiv heq,
      Forall₂.imp (fun _ _ hw => hw.of_cohEquiv heq) h4', h5', h6', h7', h8', h9'⟩

theorem DeclNativeRunJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {p₀ : NativeParts md}
    (h : DeclNativeRunJ rulesJND env₁ p₀ env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclNativeRunJ rulesJND env₂ p₀ ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hnd, isRec, envI₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, helim, hopen, hfs, hnf, hRec, hTbl, hFR⟩ := h
  obtain ⟨ciI, rfl, hInd₂⟩ := hInd.congr_cohEquiv_rulesJND heq
  have heqI : EnvCohEquiv ⟨ciI :: env₁.consts⟩ ⟨ciI :: env₂.consts⟩ := heq.cons_same ciI
  have heqC : EnvCohEquiv (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩)
      (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩) := heqI.consSumCtors_same
  let rs := sumRules (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩).find? cvRa.name
      p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss
  have hrs : rs = sumRules (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩).find? cvRa.name
      p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss :=
    heqC.sumRules_eq cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss
  let rci : ConstantInfo md := .recInfo cvRa p.majorIdx p.rulePrefix rs
  have heqR : EnvCohEquiv ⟨rci :: (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩).consts⟩
      ⟨rci :: (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩).consts⟩ := heqC.cons_same rci
  obtain ⟨addT, hTbl1, hTbl2⟩ := heqR.checkNativeTable_eq hTbl
  obtain ⟨csC, hcs1, hcs2⟩ := consSumCtors_consts p.nP ctorsA ⟨ciI :: env₁.consts⟩
  have hcs2' := hcs2 ⟨ciI :: env₂.consts⟩
  refine ⟨addT ++ rci :: csC ++ [ciI], ?_, hnd, isRec, ⟨ciI :: env₂.consts⟩, cvTa, p₁, p,
    ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd₂, hp, hCtors.congr_cohEquiv_rulesJND heqI heqI, hK, hcaps, helim, hopen,
    hfs.congr_cohEquiv_rulesJND heqI, by rw [← heq.nativeFieldsOk_eq]; exact hnf,
    hRec.congr_cohEquiv_rulesJND heqC, ?_, ?_⟩
  · rw [hTbl1, hcs1]; simp [List.append_assoc]
  · rw [← hrs]
    simpa [rci, hcs2', List.append_assoc] using hTbl2
  · rcases hFR with ⟨caps, hfind⟩ | hall
    · exact Or.inl ⟨caps, heqI.find?_nonThmProj_mp hfind rfl⟩
    · exact Or.inr hall

theorem DeclNativeNoRecRunJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {p₀ : NativeParts md}
    (h : DeclNativeNoRecRunJ rulesJND env₁ p₀ env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclNativeNoRecRunJ rulesJND env₂ p₀ ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hnd, isRec, envI₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, hopen, hfs, hnf, hTbl, hFR⟩ := h
  obtain ⟨ciI, rfl, hInd₂⟩ := hInd.congr_cohEquiv_rulesJND heq
  have heqI : EnvCohEquiv ⟨ciI :: env₁.consts⟩ ⟨ciI :: env₂.consts⟩ := heq.cons_same ciI
  have heqC : EnvCohEquiv (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩)
      (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩) := heqI.consSumCtors_same
  obtain ⟨addT, hTbl1, hTbl2⟩ := heqC.checkNativeTable_eq hTbl
  obtain ⟨csC, hcs1, hcs2⟩ := consSumCtors_consts p.nP ctorsA ⟨ciI :: env₁.consts⟩
  have hcs2' := hcs2 ⟨ciI :: env₂.consts⟩
  refine ⟨addT ++ csC ++ [ciI], ?_, hnd, isRec, ⟨ciI :: env₂.consts⟩, cvTa, p₁, p,
    ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd₂, hp, hCtors.congr_cohEquiv_rulesJND heqI heqI, hK, hcaps, hopen,
    hfs.congr_cohEquiv_rulesJND heqI, by rw [← heq.nativeFieldsOk_eq]; exact hnf, ?_, ?_⟩
  · rw [hTbl1, hcs1]; simp [List.append_assoc]
  · simpa [hcs2', List.append_assoc] using hTbl2
  · rcases hFR with ⟨caps, hfind⟩ | hall
    · exact Or.inl ⟨caps, heqI.find?_nonThmProj_mp hfind rfl⟩
    · exact Or.inr hall

theorem TwinRuleJ.congr_cohEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvCohEquiv env₁ env₂) (hS : EnvCohEquiv envS₁ envS₂)
    {f : Key md → Key md} {recName : Key md} {lps : List LevelParam} {cvW' : ConstantVal md}
    {mI rP : Nat} {rW rW' rC : RecRule md}
    (h : TwinRuleJ rulesJND env₁ envS₁ f recName lps cvW' mI rP rW rW' rC) :
    TwinRuleJ rulesJND env₂ envS₂ f recName lps cvW' mI rP rW rW' rC := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    rhsG, h18, h19, hbr⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, by rw [← hS.constsResolve_eq]; exact h7, h8,
    h9, h10, h11, h12, h13, h14, by rw [← h₁.recRuleEtaOf_eq]; exact h15,
    fun hp cvj cnP cnF hf => h16 hp cvj cnP cnF (h₁.find?_nonThmProj_mpr hf rfl),
    h17, rhsG, h18.of_cohEquiv h₁, h19.of_cohEquiv h₁, ?_⟩
  rcases hbr with hA | ⟨a1, a2, a3, a4, rty, hrty⟩ | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl ⟨a1, a2, by rw [← h₁.constsResolve_eq]; exact a3, a4,
      rty, rulesJND_infer_of_cohEquiv h₁ hrty⟩)
  · exact Or.inr (Or.inr (TwinRuleMatch.of_cohEquiv h₁ hC))

theorem DeclRecTwinRunJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂)
    (hModelHint : ∀ k cvm mval hint,
      env₁.find? (auxKey k .model) = some (.defnInfo cvm mval hint) →
      env₂.find? (auxKey k .model) = some (.defnInfo cvm mval hint))
    {block : List (ConstantInfo md)}
    (h : DeclRecTwinRunJ rulesJND env₁ block env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclRecTwinRunJ rulesJND env₂ block ⟨added ++ env₂.consts⟩ := by
  obtain ⟨ws, f, hne, hblk, rfl, hnd, hfr, hf, hws⟩ := h
  have heqM : EnvCohEquiv ⟨twinModels ws ++ env₁.consts⟩ ⟨twinModels ws ++ env₂.consts⟩ :=
    heq.append_same (twinModels ws)
  have heqS : EnvCohEquiv ⟨twinProv ws ++ (twinModels ws ++ env₁.consts)⟩
      ⟨twinProv ws ++ (twinModels ws ++ env₂.consts)⟩ :=
    heqM.append_same (twinProv ws)
  refine ⟨twinRecs ws ++ twinModels ws, by simp [List.append_assoc],
    ws, f, hne, hblk, by simp [List.append_assoc], hnd,
    fun ci hci => (heq.find?_eq_none_iff ci.name).mp (hfr ci hci), hf, fun w hw => ?_⟩
  obtain ⟨hc, hlf, hfind, hlps, hmod, ⟨tyG, hw1, hw2, htybr⟩, hlen, hrules⟩ := hws w hw
  refine ⟨hc.congr_cohEquiv_rulesJND heq, hlf,
    heq.find?_nonThmProj_mp hfind rfl, hlps, ?_,
    ⟨tyG, hw1.of_cohEquiv heq, hw2.of_cohEquiv heq, ?_⟩, hlen,
    Forall₂.imp (fun _ _ hr => hr.congr_cohEquiv_rulesJND heq heqS) hrules⟩
  · cases hm : w.model? with
    | some p =>
      rw [hm] at hmod
      rcases p with ⟨cvm, mval, hint⟩
      exact hModelHint w.kC cvm mval hint hmod
    | none =>
      rw [hm] at hmod
      refine ⟨fun cvm mval hint hf2 => ?_, hmod.2⟩
      have hcc := heq (auxKey w.kC .model)
      rw [hf2] at hcc
      cases hf1 : env₁.find? (auxKey w.kC .model) with
      | none => rw [hf1] at hcc; exact nomatch hcc
      | some c₁ =>
        rw [hf1] at hcc
        obtain ⟨_, h₀, rfl⟩ := ConstantInfo.canonCoherent_eq_defnInfo_iff.mp (Option.some.inj hcc)
        exact hmod.1 cvm mval h₀ hf1
  · rcases htybr with hA | ⟨a1, a2, a3, a4, sty, hsty⟩ | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inl ⟨a1, a2, by rw [← heq.constsResolve_eq]; exact a3, a4,
        sty, rulesJND_infer_of_cohEquiv heq hsty⟩)
    · exact Or.inr (Or.inr (hC.of_cohEquiv heq))

theorem IndRoutesJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂)
    (hModelHint : ∀ k cvm mval hint,
      env₁.find? (auxKey k .model) = some (.defnInfo cvm mval hint) →
      env₂.find? (auxKey k .model) = some (.defnInfo cvm mval hint))
    {block : List (ConstantInfo md)} {nP : Nat}
    (h : IndRoutesJ rulesJND env₁ block nP env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      IndRoutesJ rulesJND env₂ block nP ⟨added ++ env₂.consts⟩ := by
  rcases h with ⟨p₀, hp, hN⟩ | hM | ⟨p₀, hp, hNR⟩ | hT
  · obtain ⟨added, rfl, hN₂⟩ := hN.congr_cohEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inl ⟨p₀, hp, hN₂⟩⟩
  · obtain ⟨added, rfl, hM₂⟩ := hM.congr_cohEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inr (Or.inl hM₂)⟩
  · obtain ⟨added, rfl, hNR₂⟩ := hNR.congr_cohEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inr (Or.inr (Or.inl ⟨p₀, hp, hNR₂⟩))⟩
  · obtain ⟨added, rfl, hT₂⟩ := hT.congr_cohEquiv_rulesJND heq hModelHint
    exact ⟨added, rfl, Or.inr (Or.inr (Or.inr hT₂))⟩

/-- **Symmetric coherent congruence for all non-inductive and pinned-basis declarations**:
does not depend on any inductive route (`Ind₁`/`Ind₂`). -/
theorem DeclRunJ.congr_cohEquiv_nonInd
    {Ind₁ Ind₂ : List (ConstantInfo md) → Nat → Env md → Prop}
    {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {d : Declaration md}
    (hnonInd : ∀ block nP, d = .indDecl block nP → basisPinHit block ≠ none)
    (h : DeclRunJ rulesJND Ind₁ env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND Ind₂ env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND Ind₂ env₂ d ⟨added ++ env₂.consts⟩ := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, hnat, hdm⟩ := h
    let ci : ConstantInfo md := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint
    have heq' : EnvCohEquiv ⟨ci :: env₁.consts⟩ ⟨ci :: env₂.consts⟩ := heq.cons_same ci
    refine Or.inr ⟨[ci], rfl, type', value', hcv.congr_cohEquiv_rulesJND heq,
      hvf.congr_cohEquiv_rulesJND heq, rfl, ?_, ?_⟩
    · intro hn
      obtain ⟨g1, g2, g3⟩ := hnat hn
      exact ⟨by simp only [List.cons_append, List.nil_append]; rw [← heq'.natOpGuard_eq]; exact g1,
        by simp only [List.cons_append, List.nil_append]; rw [← list_all_congr_pc (fun n _ => heq'.natOpStoredOk_eq n)]; exact g2,
        fun eq hmem => rulesJND_defeq_of_cohEquiv heq (g3 eq hmem)⟩
    · intro hd
      obtain ⟨hg, proofs, hpg, hcs⟩ := hdm hd
      exact ⟨by simp only [List.cons_append, List.nil_append]; rw [← heq'.divModEnvGuard_eq]; exact hg, proofs,
        by rw [← heq.divModCertsGuard_eq]; exact hpg,
        hcs.congr_cohEquiv_rulesJND heq⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, ⟨stype, u, hi, hs, hz⟩, hvf, rfl⟩ := h
    refine Or.inr ⟨[.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'], rfl,
      type', value', hcv.congr_cohEquiv_rulesJND heq,
      ⟨stype, u, rulesJND_infer_of_cohEquiv heq hi, rulesJND_sort_of_cohEquiv heq hs, hz⟩,
      hvf.congr_cohEquiv_rulesJND heq, rfl⟩
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, hvf, rfl⟩ := h
    exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
      type', value', hcv.congr_cohEquiv_rulesJND heq, hvf.congr_cohEquiv_rulesJND heq, rfl⟩
  | axiomDecl cv =>
    rcases h with ⟨hqs, rfl⟩ | ⟨type', hcv, harm⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨hqs, rfl⟩⟩
    · rcases harm with ⟨hok, rfl⟩ | ⟨hok, hne1, hne2, hsr, rfl⟩
      · exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
          Or.inr ⟨type', hcv.congr_cohEquiv_rulesJND heq,
            Or.inl ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, rfl⟩⟩⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨type', hcv.congr_cohEquiv_rulesJND heq,
          Or.inr ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, hne1, hne2, hsr, rfl⟩⟩⟩
  | basisDecl kind =>
    obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq h
    exact Or.inr ⟨added, rfl, hb₂⟩
  | quotDecl k cv =>
    cases k with
    | type =>
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq h
      exact Or.inr ⟨added, rfl, hb₂⟩
    | ctor | lift | ind | sound =>
      obtain rfl : env₁' = env₁ := h
      exact Or.inl ⟨rfl, rfl⟩
  | indDecl block nP =>
    simp only [DeclRunJ] at h ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq h
      exact Or.inr ⟨added, rfl, hb₂⟩
    | none =>
      exact absurd hpin (hnonInd block nP rfl)

/-- **Symmetric theorem-value-blind congruence across all declaration kinds and legacy inductive routes**:
if `env₁` and `env₂` are coherently equivalent (and agree on `.model` definition hints for legacy twin
recursors), any `rulesJND` step from `env₁` replays identically from `env₂`. -/
theorem DeclRunJ.congr_cohEquiv_indRoutes {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂)
    (hModelHint : ∀ k cvm mval hint,
      env₁.find? (auxKey k .model) = some (.defnInfo cvm mval hint) →
      env₂.find? (auxKey k .model) = some (.defnInfo cvm mval hint))
    {d : Declaration md}
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d ⟨added ++ env₂.consts⟩ := by
  cases d with
  | indDecl block nP =>
    simp only [DeclRunJ] at h ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq h
      exact Or.inr ⟨added, rfl, hb₂⟩
    | none =>
      rw [hpin] at h
      obtain ⟨added, rfl, hind₂⟩ := IndRoutesJ.congr_cohEquiv_rulesJND heq hModelHint h
      exact Or.inr ⟨added, rfl, hind₂⟩
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact h.congr_cohEquiv_nonInd heq (fun _ _ hd => nomatch hd)

/-- Backwards-compatible `EnvThmEquiv` corollary of `DeclRunJ.congr_cohEquiv_indRoutes`. -/
theorem DeclRunJ.congr_thmEquiv_indRoutes {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {d : Declaration md}
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d ⟨added ++ env₂.consts⟩ :=
  h.congr_cohEquiv_indRoutes (EnvCohEquiv.of_thmEquiv heq) (fun _ _ _ _ hf => heq.find?_nonThm_mp hf rfl)

/-! ### `K1` + Non-`Prop` Projection-Guard Declaration Weakening (reusing `DeclWeaken.lean`) -/

theorem TwinEnvCompat.canonCoherent {env X : Env md} (hc : TwinEnvCompat env X) :
    TwinEnvCompat env.canonCoherent X.canonCoherent where
  ctorTypesResolve := fun {k} {cv} {cnP} {cnF} hf => by
    rw [Expr.constsResolve_canonCoherent]
    exact hc.ctorTypesResolve (Env.find?_canonCoherent_nonThmProj_mp hf rfl)
  recCtorsResolve := fun hf r hr => by
    rw [Env.find?_canonCoherent_isSome]
    exact hc.recCtorsResolve (Env.find?_canonCoherent_nonThmProj_mp hf rfl) r hr
  noLateModel := fun hf hno cvm mval hint hX => by
    obtain ⟨_, h₀, hX₀⟩ := Env.find?_canonCoherent_defnInfo_iff.mp hX
    exact hc.noLateModel (Env.find?_canonCoherent_nonThmProj_mp hf rfl)
      (fun c m h hf1 => hno c m .opaque (Env.find?_canonCoherent_defnInfo_iff.mpr ⟨rfl, h, hf1⟩))
      cvm mval h₀ hX₀

theorem DeclFresh.canonCoherent {X : Env md} {d : Declaration md} (h : DeclFresh X d) :
    DeclFresh X.canonCoherent d := by
  cases d with
  | defnDecl cv _ _ => exact (Env.find?_canonCoherent_eq_none_iff X cv.name).mpr h
  | thmDecl cv _ => exact (Env.find?_canonCoherent_eq_none_iff X cv.name).mpr h
  | opaqueDecl cv _ => exact (Env.find?_canonCoherent_eq_none_iff X cv.name).mpr h
  | axiomDecl cv => exact fun hpc => (Env.find?_canonCoherent_eq_none_iff X cv.name).mpr (h hpc)
  | basisDecl kind => exact fun c hc => (Env.find?_canonCoherent_eq_none_iff X c.name).mpr (h c hc)
  | quotDecl k _ =>
    cases k with
    | type => exact fun c hc => (Env.find?_canonCoherent_eq_none_iff X c.name).mpr (h c hc)
    | _ => trivial
  | indDecl block _ =>
    simp only [DeclFresh] at h ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      exact fun c hc => (Env.find?_canonCoherent_eq_none_iff X c.name).mpr (h c hc)
    | none => trivial

theorem IndBlockFresh.canonCoherent {X : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (h : IndBlockFresh X block nP) : IndBlockFresh X.canonCoherent block nP where
  members := fun ci hci => (Env.find?_canonCoherent_eq_none_iff X ci.name).mpr (h.members ci hci)
  projTables := fun ci hci hind =>
    (Env.find?_canonCoherent_eq_none_iff X (projTableName ci.name)).mpr (h.projTables ci hci hind)
  projFns := fun p₀ hp hn c hc j hj =>
    (Env.find?_canonCoherent_eq_none_iff X (projFnName p₀.cvT.name j)).mpr (h.projFns p₀ hp hn c hc j hj)
  twinModels := fun ci hci hrec =>
    (Env.find?_canonCoherent_eq_none_iff X (auxKey ci.name .model)).mpr (h.twinModels ci hci hrec)

/-- **Coherent declaration weakening for all non-inductive and pinned-basis declarations**:
weakens any `rulesJND` non-unpinned-inductive declaration run from `env` to `X` along full
hint-blind `EnvExtCoherent env X`, adding the exact same `added` constants. -/
theorem DeclRunJ.weaken_coherent_nonInd
    {Ind₁ Ind₂ : List (ConstantInfo md) → Nat → Env md → Prop}
    {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtCoherent env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hnonInd : ∀ block nP, d = .indDecl block nP → basisPinHit block ≠ none)
    (h : DeclRunJ rulesJND Ind₁ env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND Ind₂ X d ⟨added ++ X.consts⟩ := by
  have heqL := EnvCohEquiv.of_canonCoherent_right env
  have heqR := EnvCohEquiv.of_canonCoherent_left X
  rcases h.congr_cohEquiv_nonInd (Ind₂ := IndRoutesJ rulesJND env.canonCoherent) heqL hnonInd with
    ⟨rfl, -⟩ | ⟨added, rfl, hE⟩
  · exact Or.inl rfl
  · rcases DeclRunJ.weaken_indRoutes judgementsWeaken_rulesJND hx.toEnvExt_canonCoherent
      hcompat.canonCoherent hfresh.canonCoherent
      (fun b nP hd hpin => absurd hpin (hnonInd b nP hd)) hE with hnoop | ⟨added', hlen, hXE⟩
    · have hnil : added = [] := by
        have hl := congrArg (fun e : Env md => e.consts.length) hnoop
        simp only [List.length_append] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact Or.inl rfl
    · have hsame : added' = added := by
        have hconsts : added ++ env.canonCoherent.consts = added' ++ env.canonCoherent.consts :=
          congrArg Env.consts hlen
        exact (list_append_cancel_right hconsts).symm
      rw [hsame] at hXE
      rcases hXE.congr_cohEquiv_nonInd (Ind₂ := Ind₂) heqR hnonInd with ⟨hnoop', -⟩ | ⟨added'', hEq', hX⟩
      · have hnil : added = [] := by
          have hl := congrArg (fun e : Env md => e.consts.length) hnoop'
          simp only [List.length_append] at hl
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        exact Or.inl rfl
      · have hsame' : added'' = added := by
          have hconsts : added ++ X.canonCoherent.consts = added'' ++ X.canonCoherent.consts :=
            congrArg Env.consts hEq'
          exact (list_append_cancel_right hconsts).symm
        rw [hsame'] at hX
        exact Or.inr ⟨added, rfl, hX⟩

theorem TwinEnvCompat.eraseThmVals {env X : Env md} (hc : TwinEnvCompat env X) :
    TwinEnvCompat env.eraseThmVals X.eraseThmVals where
  ctorTypesResolve := fun {k} {cv} {cnP} {cnF} hf => by
    rw [Expr.constsResolve_eraseThmVals]
    exact hc.ctorTypesResolve (Env.find?_eraseThmVals_nonThm_mp hf rfl)
  recCtorsResolve := fun hf r hr => by
    rw [Env.find?_eraseThmVals_isSome]
    exact hc.recCtorsResolve (Env.find?_eraseThmVals_nonThm_mp hf rfl) r hr
  noLateModel := fun hf hno cvm mval hint hX =>
    hc.noLateModel (Env.find?_eraseThmVals_nonThm_mp hf rfl)
      (fun c m h hf1 => hno c m h (Env.find?_eraseThmVals_nonThm_mpr hf1 rfl))
      cvm mval hint (Env.find?_eraseThmVals_nonThm_mp hX rfl)

theorem DeclFresh.eraseThmVals {X : Env md} {d : Declaration md} (h : DeclFresh X d) :
    DeclFresh X.eraseThmVals d := by
  cases d with
  | defnDecl cv _ _ => exact (Env.find?_eraseThmVals_eq_none_iff X cv.name).mpr h
  | thmDecl cv _ => exact (Env.find?_eraseThmVals_eq_none_iff X cv.name).mpr h
  | opaqueDecl cv _ => exact (Env.find?_eraseThmVals_eq_none_iff X cv.name).mpr h
  | axiomDecl cv => exact fun hpc => (Env.find?_eraseThmVals_eq_none_iff X cv.name).mpr (h hpc)
  | basisDecl kind => exact fun c hc => (Env.find?_eraseThmVals_eq_none_iff X c.name).mpr (h c hc)
  | quotDecl k _ =>
    cases k with
    | type => exact fun c hc => (Env.find?_eraseThmVals_eq_none_iff X c.name).mpr (h c hc)
    | _ => trivial
  | indDecl block _ =>
    simp only [DeclFresh] at h ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      exact fun c hc => (Env.find?_eraseThmVals_eq_none_iff X c.name).mpr (h c hc)
    | none => trivial

theorem IndBlockFresh.eraseThmVals {X : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (h : IndBlockFresh X block nP) : IndBlockFresh X.eraseThmVals block nP where
  members := fun ci hci => (Env.find?_eraseThmVals_eq_none_iff X ci.name).mpr (h.members ci hci)
  projTables := fun ci hci hind =>
    (Env.find?_eraseThmVals_eq_none_iff X (projTableName ci.name)).mpr (h.projTables ci hci hind)
  projFns := fun p₀ hp hn c hc j hj =>
    (Env.find?_eraseThmVals_eq_none_iff X (projFnName p₀.cvT.name j)).mpr (h.projFns p₀ hp hn c hc j hj)
  twinModels := fun ci hci hrec =>
    (Env.find?_eraseThmVals_eq_none_iff X (auxKey ci.name .model)).mpr (h.twinModels ci hci hrec)

/-- **`K1` Theorem-value-blind declaration weakening across all declaration kinds and legacy inductive routes**. -/
theorem DeclRunJ.weaken_thmBlind_indRoutes {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtThmBlind env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND X) X d ⟨added ++ X.consts⟩ := by
  have heqL := EnvThmEquiv.of_eraseThmVals_right env
  have heqR := EnvThmEquiv.of_eraseThmVals_left X
  rcases h.congr_thmEquiv_indRoutes heqL with ⟨rfl, -⟩ | ⟨added, rfl, hE⟩
  · exact Or.inl rfl
  · rcases DeclRunJ.weaken_indRoutes judgementsWeaken_rulesJND hx.toEnvExt_eraseThmVals
      hcompat.eraseThmVals hfresh.eraseThmVals
      (fun b nP hd hpin => (hfreshInd b nP hd hpin).eraseThmVals) hE with hnoop | ⟨added', hlen, hXE⟩
    · have hnil : added = [] := by
        have hl := congrArg (fun e : Env md => e.consts.length) hnoop
        simp only [List.length_append] at hl
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact Or.inl rfl
    · have hsame : added' = added := by
        have hconsts : added ++ env.eraseThmVals.consts = added' ++ env.eraseThmVals.consts :=
          congrArg Env.consts hlen
        exact (list_append_cancel_right hconsts).symm
      rw [hsame] at hXE
      rcases hXE.congr_thmEquiv_indRoutes heqR with ⟨hnoop', -⟩ | ⟨added'', hEq', hX⟩
      · have hnil : added = [] := by
          have hl := congrArg (fun e : Env md => e.consts.length) hnoop'
          simp only [List.length_append] at hl
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        exact Or.inl rfl
      · have hsame' : added'' = added := by
          have hconsts : added ++ X.eraseThmVals.consts = added'' ++ X.eraseThmVals.consts :=
            congrArg Env.consts hEq'
          exact (list_append_cancel_right hconsts).symm
        rw [hsame'] at hX
        exact Or.inr ⟨added, rfl, hX⟩

end Semantics

/-! ### Extending `EnvExtCoherent` and `EnvExtThmBlind` across synchronized owned steps -/

theorem EnvExtCoherent.cons_same {env X : Env md} (hx : EnvExtCoherent env X)
    {c : ConstantInfo md}
    (hpt : ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none) :
    EnvExtCoherent ⟨c :: env.consts⟩ ⟨c :: X.consts⟩ := by
  apply EnvExtCoherent.of_envExt_canonCoherent
  rw [Env.canonCoherent_cons, Env.canonCoherent_cons]
  exact hx.toEnvExt_canonCoherent.cons_same fun cv caps hc => by
    have hcEq : c = .indInfo cv caps := ConstantInfo.canonCoherent_eq_nonThmProj_mp hc rfl
    exact (Env.find?_canonCoherent_eq_none_iff X (projTableName cv.name)).mpr (hpt cv caps hcEq)

theorem EnvExtCoherent.append_same {env X : Env md} (hx : EnvExtCoherent env X) :
    ∀ {added : List (ConstantInfo md)},
      (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none) →
      EnvExtCoherent ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩
  | [], _ => hx
  | c :: rest, hpt => by
    have hrest := EnvExtCoherent.append_same hx (added := rest)
      (fun x hx' => hpt x (List.mem_cons_of_mem c hx'))
    apply EnvExtCoherent.of_envExt_canonCoherent
    have h1 : (⟨(c :: rest) ++ env.consts⟩ : Env md).canonCoherent =
        ⟨c.canonCoherent :: (⟨rest ++ env.consts⟩ : Env md).canonCoherent.consts⟩ := rfl
    have h2 : (⟨(c :: rest) ++ X.consts⟩ : Env md).canonCoherent =
        ⟨c.canonCoherent :: (⟨rest ++ X.consts⟩ : Env md).canonCoherent.consts⟩ := rfl
    rw [h1, h2]
    refine
      { find := fun {k} {c₀} hf => by
          rw [Env.find?_cons] at hf ⊢
          by_cases hck : c.canonCoherent.name = k
          · rw [if_pos hck] at hf ⊢; exact hf
          · rw [if_neg hck] at hf ⊢; exact hrest.toEnvExt_canonCoherent.find hf
        tables := fun {T} {cv} {caps} hT => by
          rw [Env.find?_cons] at hT
          by_cases hcT : c.canonCoherent.name = T
          · rw [if_pos hcT] at hT
            have hcEq : c = .indInfo cv caps :=
              ConstantInfo.canonCoherent_eq_nonThmProj_mp (Option.some.inj hT) rfl
            have hTname : cv.name = T := by
              rw [ConstantInfo.canonCoherent_name, hcEq] at hcT; exact hcT
            rw [Env.find?_cons, Env.find?_cons]
            by_cases hcp : c.canonCoherent.name = projTableName T
            · rw [if_pos hcp, if_pos hcp]
            · rw [if_neg hcp, if_neg hcp]
              have hXnone : X.find? (projTableName T) = none := by
                rw [← hTname]; exact hpt c List.mem_cons_self cv caps hcEq
              have hEnone : env.find? (projTableName T) = none := hx.find?_eq_none_of hXnone
              simp only [Env.canonCoherent_append, Env.find?, List.find?_append]
              cases (rest.map ConstantInfo.canonCoherent).find? (·.name == projTableName T) with
              | some _ => rfl
              | none =>
                have h1' : env.canonCoherent.find? (projTableName T) = none :=
                  (Env.find?_canonCoherent_eq_none_iff env _).mpr hEnone
                have h2' : X.canonCoherent.find? (projTableName T) = none :=
                  (Env.find?_canonCoherent_eq_none_iff X _).mpr hXnone
                exact h2'.trans h1'.symm
          · rw [if_neg hcT] at hT
            rw [Env.find?_cons, Env.find?_cons]
            by_cases hcp : c.canonCoherent.name = projTableName T
            · rw [if_pos hcp, if_pos hcp]
            · rw [if_neg hcp, if_neg hcp]
              exact hrest.toEnvExt_canonCoherent.tables hT }

theorem EnvExtThmBlind.find?_eq_none_of {env X : Env md} (hx : EnvExtThmBlind env X)
    {k : Key md} (hX : X.find? k = none) : env.find? k = none := by
  have hXe : X.eraseThmVals.find? k = none := (Env.find?_eraseThmVals_eq_none_iff X k).mpr hX
  exact (Env.find?_eraseThmVals_eq_none_iff env k).mp (hx.toEnvExt_eraseThmVals.find?_eq_none_of hXe)

theorem EnvExtThmBlind.cons_same {env X : Env md} (hx : EnvExtThmBlind env X)
    {c : ConstantInfo md}
    (hpt : ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none) :
    EnvExtThmBlind ⟨c :: env.consts⟩ ⟨c :: X.consts⟩ := by
  apply EnvExtThmBlind.of_envExt_eraseThmVals
  rw [Env.eraseThmVals_cons, Env.eraseThmVals_cons]
  exact hx.toEnvExt_eraseThmVals.cons_same fun cv caps hc => by
    have hcEq : c = .indInfo cv caps := ConstantInfo.eraseThmVal_eq_nonThm_mp hc rfl
    exact (Env.find?_eraseThmVals_eq_none_iff X (projTableName cv.name)).mpr (hpt cv caps hcEq)

theorem EnvExtThmBlind.append_same {env X : Env md} (hx : EnvExtThmBlind env X) :
    ∀ {added : List (ConstantInfo md)},
      (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none) →
      EnvExtThmBlind ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩
  | [], _ => hx
  | c :: rest, hpt => by
    have hrest := EnvExtThmBlind.append_same hx (added := rest)
      (fun x hx' => hpt x (List.mem_cons_of_mem c hx'))
    apply EnvExtThmBlind.of_envExt_eraseThmVals
    have h1 : (⟨(c :: rest) ++ env.consts⟩ : Env md).eraseThmVals =
        ⟨c.eraseThmVal :: (⟨rest ++ env.consts⟩ : Env md).eraseThmVals.consts⟩ := rfl
    have h2 : (⟨(c :: rest) ++ X.consts⟩ : Env md).eraseThmVals =
        ⟨c.eraseThmVal :: (⟨rest ++ X.consts⟩ : Env md).eraseThmVals.consts⟩ := rfl
    rw [h1, h2]
    refine
      { find := fun {k} {c₀} hf => by
          rw [Env.find?_cons] at hf ⊢
          by_cases hck : c.eraseThmVal.name = k
          · rw [if_pos hck] at hf ⊢; exact hf
          · rw [if_neg hck] at hf ⊢; exact hrest.toEnvExt_eraseThmVals.find hf
        tables := fun {T} {cv} {caps} hT => by
          rw [Env.find?_cons] at hT
          by_cases hcT : c.eraseThmVal.name = T
          · rw [if_pos hcT] at hT
            have hcEq : c = .indInfo cv caps :=
              ConstantInfo.eraseThmVal_eq_nonThm_mp (Option.some.inj hT) rfl
            have hTname : cv.name = T := by
              rw [ConstantInfo.eraseThmVal_name, hcEq] at hcT; exact hcT
            rw [Env.find?_cons, Env.find?_cons]
            by_cases hcp : c.eraseThmVal.name = projTableName T
            · rw [if_pos hcp, if_pos hcp]
            · rw [if_neg hcp, if_neg hcp]
              have hXnone : X.find? (projTableName T) = none := by
                rw [← hTname]; exact hpt c List.mem_cons_self cv caps hcEq
              have hEnone : env.find? (projTableName T) = none := hx.find?_eq_none_of hXnone
              simp only [Env.eraseThmVals_append, Env.find?, List.find?_append]
              cases (rest.map ConstantInfo.eraseThmVal).find? (·.name == projTableName T) with
              | some _ => rfl
              | none =>
                have h1' : env.eraseThmVals.find? (projTableName T) = none :=
                  (Env.find?_eraseThmVals_eq_none_iff env _).mpr hEnone
                have h2' : X.eraseThmVals.find? (projTableName T) = none :=
                  (Env.find?_eraseThmVals_eq_none_iff X _).mpr hXnone
                exact h2'.trans h1'.symm
          · rw [if_neg hcT] at hT
            rw [Env.find?_cons, Env.find?_cons]
            by_cases hcp : c.eraseThmVal.name = projTableName T
            · rw [if_pos hcp, if_pos hcp]
            · rw [if_neg hcp, if_neg hcp]
              exact hrest.toEnvExt_eraseThmVals.tables hT }

/-! ### The uniform inductive route: relation instances, weakening, judgement lift, model step -/

/-- `EnvExtCoherent` is an extension relation for uniform blocks. -/
theorem envRelU_envExtCoherent : Semantics.EnvRelU (EnvExtCoherent (md := md)) where
  find := fun {_ _ _ c} hx hf hnt hnp hnd => hx.find_nonThmProj hf (by
    cases c with
    | thmInfo cv v => exact absurd rfl (hnt cv v)
    | defnInfo cv v h => exact absurd rfl (hnd cv v h)
    | projInfo t => exact absurd rfl (hnp t)
    | _ => rfl)
  isSome := fun hx hs => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨cX, hcX, -⟩ := hx.find hc
    rw [hcX]; rfl
  cons := fun hx hpt => hx.cons_same hpt

/-- The theorem-blind judgements transport along `EnvExtCoherent` (through the coherent
canonical forms of both sides). -/
theorem judgeRelU_rulesJND :
    Semantics.JudgeRelU (EnvExtCoherent (md := md)) rulesJND Rules.RedND where
  annot := fun _ h => h
  infer := fun {E XE _ _ _} hx h =>
    rulesJND_infer_of_cohEquiv (EnvCohEquiv.of_canonCoherent_left XE)
      (judgementsWeaken_rulesJND.infer hx.toEnvExt_canonCoherent
        (rulesJND_infer_of_cohEquiv (EnvCohEquiv.of_canonCoherent_right E) h))
  defeq := fun {E XE _ _ _} hx h =>
    rulesJND_defeq_of_cohEquiv (EnvCohEquiv.of_canonCoherent_left XE)
      (judgementsWeaken_rulesJND.defeq hx.toEnvExt_canonCoherent
        (rulesJND_defeq_of_cohEquiv (EnvCohEquiv.of_canonCoherent_right E) h))
  sort := fun {E XE _ _ _} hx h =>
    rulesJND_sort_of_cohEquiv (EnvCohEquiv.of_canonCoherent_left XE)
      (judgementsWeaken_rulesJND.sort hx.toEnvExt_canonCoherent
        (rulesJND_sort_of_cohEquiv (EnvCohEquiv.of_canonCoherent_right E) h))
  whnf := fun {E XE _ _ _} hx h =>
    redND_of_cohEquiv (EnvCohEquiv.of_canonCoherent_left XE)
      (RedND.weaken_thmBlind (EnvExtThmBlind.of_envExt hx.toEnvExt_canonCoherent)
        (redND_of_cohEquiv (EnvCohEquiv.of_canonCoherent_right E) h))

/-- `EnvCohEquiv` is an extension relation for uniform blocks. -/
theorem envRelU_envCohEquiv : Semantics.EnvRelU (EnvCohEquiv (md := md)) where
  find := fun {_ _ _ c} heq hf hnt hnp hnd => heq.find?_nonThmProj_mp hf (by
    cases c with
    | thmInfo cv v => exact absurd rfl (hnt cv v)
    | defnInfo cv v h => exact absurd rfl (hnd cv v h)
    | projInfo t => exact absurd rfl (hnp t)
    | _ => rfl)
  isSome := fun heq hs => by rw [← heq.find?_isSome]; exact hs
  cons := fun heq _ => heq.cons_same _

/-- The theorem-blind judgements transport along `EnvCohEquiv`. -/
theorem judgeRelU_rulesJND_cohEquiv :
    Semantics.JudgeRelU (EnvCohEquiv (md := md)) rulesJND Rules.RedND where
  annot := fun _ h => h
  infer := fun heq h => rulesJND_infer_of_cohEquiv heq h
  defeq := fun heq h => rulesJND_defeq_of_cohEquiv heq h
  sort := fun heq h => rulesJND_sort_of_cohEquiv heq h
  whnf := fun heq h => redND_of_cohEquiv heq h

/-- A coherent extension keeps theorems and projection tables in their kind. -/
theorem thmProjStableU_envExtCoherent {E XE : Env md} (hx : EnvExtCoherent E XE) :
    Semantics.ThmProjStableU E XE := by
  intro k c c' hf hX ht
  obtain ⟨cX, hcX, heq⟩ := hx.find hf
  obtain rfl : cX = c' := Option.some.inj (hcX.symm.trans hX)
  cases hc' : Semantics.thmProjU cX with
  | true => rfl
  | false =>
    have hnt : cX.isThmOrProj = false := by
      revert hc'; cases cX <;> simp [Semantics.thmProjU, ConstantInfo.isThmOrProj]
    rw [ConstantInfo.canonCoherent_of_nonThmProj hnt] at heq
    have hcc : c = cX := ConstantInfo.canonCoherent_eq_nonThmProj_mp heq hnt
    rw [hcc, hc'] at ht
    exact nomatch ht

/-- Coherent equivalence keeps theorems and projection tables in their kind. -/
theorem thmProjStableU_envCohEquiv {E XE : Env md} (heq : EnvCohEquiv E XE) :
    Semantics.ThmProjStableU E XE := by
  intro k c c' hf hX ht
  cases hc' : Semantics.thmProjU c' with
  | true => rfl
  | false =>
    have hnt : c'.isThmOrProj = false := by
      revert hc'; cases c' <;> simp [Semantics.thmProjU, ConstantInfo.isThmOrProj]
    have hE' := heq.find?_nonThmProj_mpr hX hnt
    rw [hE'] at hf
    cases hf
    rw [hc'] at ht
    exact nomatch ht

/-- Every accepted inductive block passed the declared-shape guard. -/
theorem checkDeclTrieFinal_indShape {ctx ctx' : FinalEnv md} {fuel : Nat} {pre : Bool}
    {ev : Evidences md} {limit limit' : Nat} {env env' : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hag : EnvAgree ctx.trie limit env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.indDecl block nP) =
      .ok (ctx', limit', env')) :
    indShapeOk env.find? block = true := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.indDecl block nP : Declaration md) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  rw [indShapeOkIdx_eq hag] at h
  by_cases hsh : indShapeOk env.find? block = true
  · exact hsh
  · simp [hsh] at h

namespace Semantics

/-- `(rulesJND, RedND)` embeds into `(rulesJ, Red)`. -/
theorem rulesJND_to_rulesJ_W :
    JudgeWHom (rulesJND (md := md)) Rules.RedND (rulesJ (md := md)) Rules.Red where
  annot := fun h => h
  infer := fun h => inferND_self h
  defeq := fun h => defEqND_self h
  sort := fun h => redND_self h
  isZero := fun h => h
  whnf := fun h => redND_self h

/-- A pinned inductive declaration's record does not read the inductive route. -/
theorem DeclRunJ.indDecl_pinned_iff {J : Judgements md}
    {Ind₁ Ind₂ : List (ConstantInfo md) → Nat → Env md → Prop} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {kind : BasisKind}
    (hpin : basisPinHit block = some kind) :
    DeclRunJ J Ind₁ env (.indDecl block nP) env₂ ↔ DeclRunJ J Ind₂ env (.indDecl block nP) env₂ := by
  simp only [DeclRunJ, hpin]

/-- Covariant transport of a uniform-route declaration step along a judgement + whnf morphism. -/
theorem DeclRunJ.mapJW_uniform {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgementsHom J₁ J₂)
    (hW : ∀ {env d e w}, W₁ env d e w → W₂ env d e w)
    {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ J₁ (DeclUniformRunJ J₁ W₁ env) env d env₂) :
    DeclRunJ J₂ (DeclUniformRunJ J₂ W₂ env) env d env₂ := by
  cases d with
  | defnDecl _ _ _ => exact h.mapJ hH
  | thmDecl _ _ => exact h.mapJ hH
  | opaqueDecl _ _ => exact h.mapJ hH
  | axiomDecl _ => exact h.mapJ hH
  | basisDecl _ => exact h
  | quotDecl k _ => cases k <;> exact h
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind => exact (DeclRunJ.indDecl_pinned_iff hpin).mp h
    | none =>
      simp only [DeclRunJ, hpin] at h ⊢
      exact h.mapJW ⟨hH.annot, hH.infer, hH.defeq, hH.sort, hH.isZero, hW⟩

/-- Covariant transport of a uniform-route declaration stream along a judgement + whnf morphism. -/
theorem DeclsRunJ.mapJW_uniform {J₁ J₂ : Judgements md}
    {W₁ W₂ : Env md → Nat → Expr md → Expr md → Prop}
    (hH : JudgementsHom J₁ J₂)
    (hW : ∀ {env d e w}, W₁ env d e w → W₂ env d e w)
    {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ J₁ (DeclUniformRunJ J₁ W₁) env ds env') :
    DeclsRunJ J₂ (DeclUniformRunJ J₂ W₂) env ds env' := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.mapJW_uniform hH hW) ih

/-- The theorem-blind uniform step lifts to `(rulesJ, Red)`. -/
theorem DeclRunJ.nd_to_rulesJ_uniform {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env d env₂) :
    DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red env) env d env₂ :=
  h.mapJW_uniform rulesJND_to_rulesJ (fun hw => redND_self hw)

/-- The theorem-blind uniform stream lifts to `(rulesJ, Red)`. -/
theorem DeclsRunJ.nd_to_rulesJ_uniform {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND) env ds env') :
    DeclsRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red) env ds env' :=
  h.mapJW_uniform rulesJND_to_rulesJ (fun hw => redND_self hw)

/-- Every uniform-route step extends the store. -/
theorem declRunJ_envExt_uniform {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop} {env env₂ : Env md} {d : Declaration md}
    (hrun : DeclRunJ J (DeclUniformRunJ J W env) env d env₂) : EnvExt env env₂ :=
  declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => hI.envExt) hrun

private theorem envCohEquiv_consBlockInds {p : BlockShape md} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal md)} {i : Nat} {E₁ E₂ : Env md},
      EnvCohEquiv E₁ E₂ →
      EnvCohEquiv (Ix.Kernel.consBlockInds p isRec cvTas i E₁)
        (Ix.Kernel.consBlockInds p isRec cvTas i E₂)
  | [], _, _, _, heq => heq
  | _ :: rest, i, _, _, heq => envCohEquiv_consBlockInds (cvTas := rest) (i := i + 1) (heq.cons_same _)

/-- **Symmetric `EnvCohEquiv` congruence for uniform inductive blocks** over `(rulesJND, RedND)`. -/
theorem DeclUniformRunJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {block : List (ConstantInfo md)} {nP : Nat}
    (hwf : EnvWF env₁) (hshape : indShapeOk env₁.find? block = true)
    (h : DeclUniformRunJ rulesJND Rules.RedND env₁ block nP env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclUniformRunJ rulesJND Rules.RedND env₂ block nP ⟨added ++ env₂.consts⟩ :=
  h.weakenU_rel envRelU_envCohEquiv judgeRelU_rulesJND_cohEquiv
    (fun h' => thmProjStableU_envCohEquiv h') heq
    (fun _ _ _ _ _ => envCohEquiv_consBlockInds heq)
    (fun _ _ _ _ h0 => (heq.find?_eq_none_iff _).mp h0)
    (fun _ _ _ _ h0 => (heq.find?_eq_none_iff _).mp h0)
    (fun _ _ _ _ h0 => (heq.find?_eq_none_iff _).mp h0)
    (fun _ _ _ _ h0 => (heq.find?_eq_none_iff _).mp h0)
    (fun _ _ _ _ _ h0 => (heq.find?_eq_none_iff _).mp h0)
    (fun hk => (hwf _ (List.mem_of_find?_eq_some hk)).2.2.1) hshape

/-- **Symmetric `EnvCohEquiv` congruence across all declaration kinds on the uniform route**. -/
theorem DeclRunJ.congr_cohEquiv_uniform {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {d : Declaration md}
    (hwf : EnvWF env₁)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env₁.find? block = true)
    (h : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env₂) env₂ d
          ⟨added ++ env₂.consts⟩ := by
  cases d with
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      exact h.congr_cohEquiv_nonInd heq (fun b n hd => by cases hd; rw [hpin]; exact Option.some_ne_none _)
    | none =>
      simp only [DeclRunJ, hpin] at h ⊢
      obtain ⟨added, rfl, h2⟩ := h.congr_cohEquiv_rulesJND heq hwf (hshape block nP rfl)
      exact Or.inr ⟨added, rfl, h2⟩
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact h.congr_cohEquiv_nonInd heq (fun _ _ hd => nomatch hd)

/-- `EnvThmEquiv` corollary of `DeclRunJ.congr_cohEquiv_uniform`. -/
theorem DeclRunJ.congr_thmEquiv_uniform {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {d : Declaration md}
    (hwf : EnvWF env₁)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env₁.find? block = true)
    (h : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env₂) env₂ d
          ⟨added ++ env₂.consts⟩ :=
  h.congr_cohEquiv_uniform (EnvCohEquiv.of_thmEquiv heq) hwf hshape

/-- **Coherent declaration weakening along the uniform inductive route** (explicit
`UniformBlockFresh` form). -/
theorem DeclRunJ.weaken_coherent_uniform_of_fresh {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtCoherent env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshU : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      UniformBlockFresh X block nP)
    (hwf : EnvWF env)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env.find? block = true)
    (h : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND X) X d ⟨added ++ X.consts⟩ := by
  cases d with
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      exact h.weaken_coherent_nonInd hx hcompat hfresh
        (fun b n hd => by cases hd; rw [hpin]; exact Option.some_ne_none _)
    | none =>
      simp only [DeclRunJ, hpin] at h ⊢
      obtain ⟨added, rfl, hX⟩ := DeclUniformRunJ.weakenU envRelU_envExtCoherent
        judgeRelU_rulesJND (fun hx' => thmProjStableU_envExtCoherent hx') hx
        (hfreshU block nP rfl hpin)
        (fun hk => (hwf _ (List.mem_of_find?_eq_some hk)).2.2.1) (hshape block nP rfl) h
      exact Or.inr ⟨added, rfl, hX⟩
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact h.weaken_coherent_nonInd hx hcompat hfresh (fun _ _ hd => nomatch hd)

/-- **Coherent declaration weakening along the uniform inductive route**: takes the
standard `IndBlockFresh` plus `NoProjFnNames X`. -/
theorem DeclRunJ.weaken_coherent_uniform {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtCoherent env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hnpf : NoProjFnNames X) (hwf : EnvWF env)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env.find? block = true)
    (h : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND X) X d ⟨added ++ X.consts⟩ :=
  h.weaken_coherent_uniform_of_fresh hx hcompat hfresh
    (fun b n hd hp => UniformBlockFresh.of_indBlockFresh (hfreshInd b n hd hp) hnpf)
    hwf hshape

/-- `K1` theorem-value-blind weakening corollary along the uniform inductive route. -/
theorem DeclRunJ.weaken_thmBlind_uniform {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtThmBlind env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hnpf : NoProjFnNames X) (hwf : EnvWF env)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env.find? block = true)
    (h : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND X) X d ⟨added ++ X.consts⟩ :=
  h.weaken_coherent_uniform (EnvExtCoherent.of_envExtThmBlind hx) hcompat hfresh hfreshInd
    hnpf hwf hshape

private theorem reservedBasis_not_projFnShape {k : Key md}
    (hk : reservedBasisNames.contains k = true) : k.isProjFnShape = false := by
  have hall : (reservedBasisNames (md := md)).all (fun n => !n.isProjFnShape) = true := by
    cases md <;> decide
  have h1 := List.all_eq_true.mp hall k (List.contains_iff_mem.mp hk)
  cases hb : k.isProjFnShape with
  | false => rfl
  | true => rw [hb] at h1; exact nomatch h1

private theorem noProjFnNames_cons {env : Env md} {c : ConstantInfo md}
    (hnpf : NoProjFnNames env) (hsh : c.name.isProjFnShape = false) :
    NoProjFnNames ⟨c :: env.consts⟩ := by
  intro T j
  rw [Env.find?_cons, if_neg]
  · exact hnpf T j
  · intro heq
    have h1 : (projFnName T j).isProjFnShape = true := rfl
    rw [heq, h1] at hsh
    exact nomatch hsh

private theorem noProjFnNames_of_basis {env env₂ : Env md} {kind : BasisKind}
    (hnpf : NoProjFnNames env) (hrun : DeclBasisRun env kind env₂) : NoProjFnNames env₂ := by
  intro T j
  cases hf : env₂.find? (projFnName T j) with
  | none => rfl
  | some c =>
    exfalso
    have hns : NewSat env env₂ (fun ci =>
        (match ci with | .projInfo _ => true | _ => reservedBasisNames.contains ci.name) = true) :=
      basis_newSat (basis_declsA_reserved kind) hrun
    rcases hns _ c hf with hold | hres
    · rw [hnpf T j] at hold; exact nomatch hold
    · have hnm : c.name = projFnName T j := Env.find?_name hf
      cases c with
      | projInfo tbl =>
        change projTableName tbl.structName = projFnName T j at hnm
        unfold projTableName projFnName at hnm
        cases hnm
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _
      | ctorInfo _ _ _ | recInfo _ _ _ _ =>
        dsimp only at hres
        rw [hnm] at hres
        have hsh := reservedBasis_not_projFnShape hres
        have h1 : (projFnName T j).isProjFnShape = true := rfl
        rw [h1] at hsh
        exact nomatch hsh

/-- Every uniform-route declaration step preserves `NoProjFnNames`. -/
theorem declRunJ_preserves_noProjFnNames_uniform {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop} {env env₂ : Env md} {d : Declaration md}
    (hnpf : NoProjFnNames env)
    (hrun : DeclRunJ J (DeclUniformRunJ J W env) env d env₂) : NoProjFnNames env₂ := by
  cases d with
  | defnDecl _ _ _ =>
    obtain ⟨_, _, hcv, -, rfl, -⟩ := hrun
    exact noProjFnNames_cons hnpf hcv.2.2.1
  | thmDecl _ _ =>
    obtain ⟨_, _, hcv, -, -, rfl⟩ := hrun
    exact noProjFnNames_cons hnpf hcv.2.2.1
  | opaqueDecl _ _ =>
    obtain ⟨_, _, hcv, -, rfl⟩ := hrun
    exact noProjFnNames_cons hnpf hcv.2.2.1
  | axiomDecl _ =>
    rcases hrun with ⟨-, rfl⟩ | ⟨_, hcv, harm⟩
    · exact hnpf
    · rcases harm with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
      · exact noProjFnNames_cons hnpf hcv.2.2.1
      · exact hnpf
  | basisDecl _ => exact noProjFnNames_of_basis hnpf hrun
  | quotDecl k _ =>
    cases k with
    | type => exact noProjFnNames_of_basis hnpf hrun
    | ctor | lift | ind | sound => subst hrun; exact hnpf
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some _ =>
      simp only [DeclRunJ, hpin] at hrun
      exact noProjFnNames_of_basis hnpf hrun
    | none =>
      simp only [DeclRunJ, hpin] at hrun
      exact hrun.preserves_noProjFnNames hnpf

end Semantics

/-- **The uniform installer's model step** (`declUniformRunJ_rulesJ`,
`Model/Inductives/Uniform/BlockSound.lean`): every `(rulesJ, Red)` uniform block run
extends a uniform model with theorem values read and keeps η-family closure. -/
def UniformStepSound {md : Mode} (V : Type w) [SetTheory V] (μ : CheckMode) : Prop :=
  ∀ {env : Env md} (u : Uniform.EnvModelU V μ env), ThmValOk u.mp → EtaFamiliesClosed env →
    ∀ {block : List (ConstantInfo md)} {nP : Nat} {env₂ : Env md},
      DeclUniformRunJ rulesJ Rules.Red env block nP env₂ →
        EtaFamiliesClosed env₂ ∧ ∃ u₂ : Uniform.EnvModelU V μ env₂, ModelExt u.mp u₂.mp

/-- Concrete `UniformStepSound` discharged by `Model.Uniform.declUniformRunJ_rulesJ`. -/
theorem uniformStepSound {md : Mode} (V : Type w) [SetTheory V] (μ : CheckMode) :
    UniformStepSound (md := md) V μ :=
  fun u hT hE _ _ _ h => Model.Uniform.declUniformRunJ_rulesJ u hT hE h

/-- Fold theorem-blind uniform-route declaration streams into `EnvModelTU V μ`. -/
theorem foldRulesUniformND_of {V : Type w} [SetTheory V] {μ : CheckMode}
    (hU : UniformStepSound (md := md) V μ) {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND) env ds env')
    (h0 : EnvModelTU V μ env) : EnvModelTU V μ env' :=
  foldRulesU (Ind := fun e => DeclUniformRunJ rulesJ Rules.Red e)
    (fun u hT hE _ _ _ hI => hU u hT hE hI) h.nd_to_rulesJ_uniform h0

/-- Unconditional fold of theorem-blind uniform-route declaration streams into `EnvModelTU V μ`. -/
theorem foldRulesUniformND {V : Type w} [SetTheory V] {μ : CheckMode}
    {env env' : Env md} {ds : List (Declaration md)}
    (h : DeclsRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND) env ds env')
    (h0 : EnvModelTU V μ env) : EnvModelTU V μ env' :=
  foldRulesUniformND_of (uniformStepSound V μ) h h0

/-- Single-step theorem-blind uniform-route preservation of `EnvModelTU V μ`. -/
theorem declStep_preservesTU_rulesJND {V : Type w} [SetTheory V] {μ : CheckMode}
    (hU : UniformStepSound (md := md) V μ) {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env d env₂)
    (h0 : EnvModelTU V μ env) : EnvModelTU V μ env₂ :=
  foldRulesUniformND_of hU (.cons h .nil) h0

/-- **Single-declaration owned step gluing**:
a leaf running `checkDeclTrieFinal` with ONLY syntactic invariants (`FinalTrieInv`, `ctx.trie.WF`,
`EnvAgree`, `NoLateAux`, `FinalCapsMatch`, `EnvWF`, `RecCtorsResolved`, `NatOpGuardInv`,
`PrimEnableValidND`) — zero model / zero `ThmValOk` on the leaf — extends the glued global
environment `X` preserving `EnvModelTU V .verified`, `NoProjFnNames`, `EnvExt X X'`, and
`EnvExtCoherent envLeaf' X'`, given the uniform installer's model step `hU`. -/
theorem partition_owned_step_envModelT_of {V : Type w} [SetTheory V]
    (hU : UniformStepSound (md := md) V .verified)
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X) (hcompat : TwinEnvCompat envLeaf X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtCoherent envLeaf' X' ∧
      EnvModelTU V .verified X' ∧
      NoProjFnNames X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with rfl | hrun
  · exact ⟨X, EnvExt.refl X, hx, hM, hnpf, Or.inl ⟨rfl, rfl⟩⟩
  · rcases hrun.weaken_coherent_uniform hx hcompat hfresh hfreshInd hnpf hwf
      (fun _ _ hd => by subst hd; exact checkDeclTrieFinal_indShape hag hcheck) with rfl | ⟨added, rfl, hXrun⟩
    · exact ⟨X, EnvExt.refl X, hx, hM, hnpf, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨added ++ X.consts⟩, declRunJ_envExt_uniform hXrun,
        hx.append_same (hfreshPt added rfl),
        declStep_preservesTU_rulesJND hU hXrun hM,
        declRunJ_preserves_noProjFnNames_uniform hnpf hXrun,
        Or.inr ⟨added, rfl, rfl⟩⟩

/-- Unconditional single-declaration owned step gluing (`UniformStepSound` discharged). -/
theorem partition_owned_step_envModelTU {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X) (hcompat : TwinEnvCompat envLeaf X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hnpf : NoProjFnNames X)
    (hM : EnvModelTU V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtCoherent envLeaf' X' ∧
      EnvModelTU V .verified X' ∧
      NoProjFnNames X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :=
  partition_owned_step_envModelT_of (uniformStepSound V .verified)
    hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hx hcompat hfresh hfreshInd hfreshPt hnpf hM

/-! ## Part 3: Explicit `K1–K5` coherence laws and `C1–C6` assumed-step preservation -/

/-- Two stored constants are **partition-coherent** iff they agree after erasing stored
theorem values AND semantically vacuous `guards` lists on non-`Prop` projection tables
(`ConstantInfo.canonCoherent`). Exact match on all non-theorem, non-non-`Prop`-proj constants
and on all `Prop`-structure projection tables. -/
def ConstCoherent (c₁ c₂ : ConstantInfo md) : Prop :=
  c₁.canonCoherent = c₂.canonCoherent

theorem ConstCoherent.refl (c : ConstantInfo md) : ConstCoherent c c := rfl

theorem ConstCoherent.symm {c₁ c₂ : ConstantInfo md} (h : ConstCoherent c₁ c₂) :
    ConstCoherent c₂ c₁ := Eq.symm h

theorem ConstCoherent.trans {c₁ c₂ c₃ : ConstantInfo md}
    (h₁ : ConstCoherent c₁ c₂) (h₂ : ConstCoherent c₂ c₃) : ConstCoherent c₁ c₃ :=
  Eq.trans h₁ h₂

theorem ConstCoherent.of_eraseThmVal_eq {c₁ c₂ : ConstantInfo md}
    (h : c₁.eraseThmVal = c₂.eraseThmVal) : ConstCoherent c₁ c₂ := by
  unfold ConstCoherent
  rw [← ConstantInfo.canonCoherent_eraseThmVal c₁, h, ConstantInfo.canonCoherent_eraseThmVal]

/-- **`K1` (Theorem placeholder coherence)**: an assumed theorem carrying any placeholder value
(in particular `.sort .zero`) is coherent with the owning leaf's real annotated proof term `jv`. -/
theorem k1_thm_placeholder_coherent (cv : ConstantVal md) (placeholder jv : Expr md) :
    ConstCoherent (.thmInfo cv placeholder) (.thmInfo cv jv) := rfl

/-- **Definition reducibility-hint coherence**: definitions agreeing on `(cv, v)` are
partition-coherent regardless of their non-semantic `ReducibilityHint`. -/
theorem k1b_defn_hint_coherent (cv : ConstantVal md) (v : Expr md) (h₁ h₂ : ReducibilityHint) :
    ConstCoherent (.defnInfo cv v h₁) (.defnInfo cv v h₂) := rfl

/-- **`K2c` (Non-`Prop` projection-table guard coherence)**: on every non-`Prop` structure
(`tbl.structSort.evalOne ≠ 0`, such as `Prod`, `Sigma`, `Subtype`, `String`, `Char`, `ByteArray`),
projection tables agreeing on all fields except `guards` (e.g. owning leaf's `structProjGuardsFO`
vs assuming leaf's `[.zero, ..., .zero]`) are partition-coherent (`ConstCoherent`). -/
theorem k2c_projInfo_nonProp_guards_coherent (tbl : ProjTable md)
    (g₁ g₂ : List Level) (hnz : tbl.structSort.evalOne ≠ 0) :
    ConstCoherent (.projInfo { tbl with guards := g₁ }) (.projInfo { tbl with guards := g₂ }) := by
  unfold ConstCoherent ConstantInfo.canonCoherent ProjTable.canonNonPropGuards
  have hbf : (tbl.structSort.evalOne == 0) = false := beq_false_of_ne hnz
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]

/-- **`K2` (Native inductive capability determination)**: `nativeCapsAt p isRec` is determined
purely by the inductive shape and recursiveness bit, and collapses to container-metadata-only
default caps for every zero-constructor or multi-constructor inductive (`p.ctors.length ≠ 1`). -/
theorem k2_nativeCaps_multiCtor_default {p : InductiveShape md} (isRec : Bool)
    (h : p.ctors.length ≠ 1) :
    nativeCapsAt p isRec =
      { all := [p.cvT.name], nparams := p.nP, ctors := p.ctors.map (·.1.name) } := by
  unfold nativeCapsAt
  cases hc : p.ctors with
  | nil => rfl
  | cons c rest =>
    cases rest with
    | nil => rw [hc] at h; exact absurd rfl h
    | cons _ _ => rfl

/-- **`K3` (Modeled inductive block capabilities and absence of projection tables)**:
every constant installed by `IndMembersRunJ` under default `{}` caps installs `.indInfo`
with default `{}` caps and installs zero `.projInfo` entries. -/
theorem k3_modeled_members_default_caps_no_table {J : Judgements md}
    {blockNames : List (Key md)} :
    ∀ {env envM : Env md} {nonrecs : List (ConstantInfo md)},
      IndMembersRunJ J blockNames {} env nonrecs envM →
      ∀ c ∈ envM.consts, c ∈ env.consts ∨
        ((∀ cv caps, c = .indInfo cv caps → caps = {}) ∧ ∀ tbl, c ≠ .projInfo tbl)
  | env, envM, [], h, c, hc => by subst h; exact Or.inl hc
  | env, envM, ci :: rest, ⟨cvA, _, hrest⟩, c, hc => by
    cases ci with
    | indInfo _ _ =>
      rcases k3_modeled_members_default_caps_no_table hrest c hc with hmem | hprop
      · rcases List.mem_cons.mp hmem with rfl | hold
        · exact Or.inr ⟨fun _ _ heq => (ConstantInfo.indInfo.inj heq).2.symm, fun _ h => nomatch h⟩
        · exact Or.inl hold
      · exact Or.inr hprop
    | ctorInfo _ nP nF =>
      rcases k3_modeled_members_default_caps_no_table hrest c hc with hmem | hprop
      · rcases List.mem_cons.mp hmem with rfl | hold
        · exact Or.inr ⟨(fun _ _ h => nomatch h), fun _ h => nomatch h⟩
        · exact Or.inl hold
      · exact Or.inr hprop
    | _ => exact nomatch hrest

/-- **`K4` (Recursor coherence is verbatim equality)**: two `.recInfo` records are
partition-coherent iff their `ConstantVal`, `majorIdx`, `rulePrefix`, and every `RecRule`
(including `fire`, `k`, `eta`, `paramsBlind`) match identically. -/
theorem k4_recInfo_coherent_iff_eq {cv₁ cv₂ : ConstantVal md} {mI₁ mI₂ rP₁ rP₂ : Nat}
    {rs₁ rs₂ : List (RecRule md)} :
    ConstCoherent (.recInfo cv₁ mI₁ rP₁ rs₁) (.recInfo cv₂ mI₂ rP₂ rs₂) ↔
      cv₁ = cv₂ ∧ mI₁ = mI₂ ∧ rP₁ = rP₂ ∧ rs₁ = rs₂ := by
  simp only [ConstCoherent, ConstantInfo.canonCoherent, ConstantInfo.recInfo.injEq]

/-- **`K5` (Annotation and `ConstantVal` coherence)**: `ConstCoherent` forces identical
`ConstantVal` (name, level parameters, annotated type), and `Rules.Annot d e e'` is
completely environment-independent. -/
theorem k5_coherent_toConstantVal_eq {c₁ c₂ : ConstantInfo md} (h : ConstCoherent c₁ c₂) :
    c₁.toConstantVal = c₂.toConstantVal := by
  rw [← ConstantInfo.canonCoherent_toConstantVal c₁, h, ConstantInfo.canonCoherent_toConstantVal]

/-- Coherence of a chronological batch of assumed constants `cis` against the glued
environment `X` (discharging `C1–C6`):
1. every assumed constant `ci ∈ cis` is already present in `X` coherently (`ConstCoherent`);
2. for every assumed `.indInfo cv caps ∈ cis` whose projection table exists in `X`,
   the projection table is also present coherently in `env` or in `cis` (so the leaf
   sees the same projection table as `X` up to `ConstantInfo.canonCoherent`);
3. installing `cis` never overwrites an existing structure's projection table in `env`. -/
structure CoherentAssumed (env X : Env md) (cis : List (ConstantInfo md)) : Prop where
  coherent : ∀ ci ∈ cis, ∃ cX, X.find? ci.name = some cX ∧ ConstCoherent ci cX
  tablesMatch : ∀ ci ∈ cis, ∀ cv caps, ci = .indInfo cv caps →
    ((installIdempSpec env cis).find? (projTableName cv.name)).map ConstantInfo.canonCoherent =
      (X.find? (projTableName cv.name)).map ConstantInfo.canonCoherent
  noBackTable : ∀ ci ∈ cis, ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
    ci.name ≠ projTableName T

private theorem installIdempSpec_find_mem {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md} {c : ConstantInfo md},
      (installIdempSpec env cis).find? k = some c →
      env.find? k = some c ∨ (c ∈ cis ∧ c.name = k)
  | [], _, _, h => Or.inl h
  | ci :: rest, k, c, h => by
    unfold installIdempSpec at h
    cases hf : env.find? ci.name with
    | some _ =>
      rw [hf] at h
      rcases installIdempSpec_find_mem h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨List.mem_cons_of_mem ci h1, h2⟩
    | none =>
      rw [hf] at h
      rcases installIdempSpec_find_mem h with h1 | ⟨h1, h2⟩
      · rw [Env.find?_cons] at h1
        by_cases hck : ci.name = k
        · rw [if_pos hck] at h1
          obtain rfl := Option.some.inj h1
          exact Or.inr ⟨List.mem_cons_self, hck⟩
        · rw [if_neg hck] at h1
          exact Or.inl h1
      · exact Or.inr ⟨List.mem_cons_of_mem ci h1, h2⟩

private theorem installIdempSpec_find_of_ne {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md},
      (∀ ci ∈ cis, ci.name ≠ k) → (installIdempSpec env cis).find? k = env.find? k
  | [], _, _ => rfl
  | ci :: rest, k, hne => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find_of_ne (fun x hx => hne x (List.mem_cons_of_mem ci hx))
    | none =>
      rw [installIdempSpec_find_of_ne (fun x hx => hne x (List.mem_cons_of_mem ci hx)),
        Env.find?_cons, if_neg (hne ci List.mem_cons_self)]

/-- **`C1–C6` Assumed-constant idempotent installation preserves `EnvExtCoherent`**:
installing any `CoherentAssumed env X cis` batch via `installIdempSpec` preserves
`EnvExtCoherent (installIdempSpec env cis) X`. -/
theorem installIdempSpec_preserves_envExtCoherent {env X : Env md} {cis : List (ConstantInfo md)}
    (hx : EnvExtCoherent env X) (hcoh : CoherentAssumed env X cis) :
    EnvExtCoherent (installIdempSpec env cis) X where
  find := fun {k} {c} hf => by
    rcases installIdempSpec_find_mem hf with hold | ⟨hmem, rfl⟩
    · exact hx.find hold
    · exact hcoh.coherent c hmem
  tables := fun {T} {cv} {caps} hT => by
    rcases installIdempSpec_find_mem hT with hold | ⟨hmem, rfl⟩
    · rw [installIdempSpec_find_of_ne (fun ci hci => hcoh.noBackTable ci hci T cv caps hold)]
      exact hx.tables hold
    · exact (hcoh.tablesMatch (.indInfo cv caps) hmem cv caps rfl).symm

/-- **`advanceAssumedListFinal` preserves `EnvExtCoherent`**:
connects the executable shard-immutable assumed-constant advance (`FinalCheck.lean`)
directly to `EnvExtCoherent` preservation against the glued environment `X`. -/
theorem advanceAssumed_preserves_envExtCoherent
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' X : Env md}
    {cis : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env'))
    (hx : EnvExtCoherent env X) (hcoh : CoherentAssumed env X cis) :
    ctx'.trie = ctx.trie ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    EnvExtCoherent env' X := by
  obtain ⟨ht, hle, hag', hcaps', hrc', henv', _⟩ :=
    advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
  refine ⟨ht, hle, hag', hcaps', hrc', ?_⟩
  rw [henv']
  exact installIdempSpec_preserves_envExtCoherent hx hcoh

/-- Backwards-compatible `EnvExtThmBlind` specialization of `advanceAssumed_preserves_envExtCoherent`
when every assumed constant matches `X` verbatim up to theorem-value erasure (no non-`Prop`
projection-table guard elision). -/
theorem advanceAssumed_preserves_envExtThmBlind
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' X : Env md}
    {cis : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env'))
    (hx : EnvExtThmBlind env X) (hcoh : CoherentAssumed env X cis)
    (hExact : ∀ ci ∈ cis, ∃ cX, X.find? ci.name = some cX ∧ ci.eraseThmVal = cX.eraseThmVal)
    (hTablesExact : ∀ ci ∈ cis, ∀ cv caps, ci = .indInfo cv caps →
      ((installIdempSpec env cis).find? (projTableName cv.name)).map ConstantInfo.eraseThmVal =
        (X.find? (projTableName cv.name)).map ConstantInfo.eraseThmVal) :
    ctx'.trie = ctx.trie ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    EnvExtThmBlind env' X := by
  obtain ⟨ht, hle, hag', hcaps', hrc', henv', _⟩ :=
    advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
  refine ⟨ht, hle, hag', hcaps', hrc', ?_⟩
  rw [henv']
  exact
    { find := fun {k} {c} hf => by
        rcases installIdempSpec_find_mem hf with hold | ⟨hmem, rfl⟩
        · exact hx.find hold
        · obtain ⟨cX, hcX, hcEq⟩ := hExact c hmem
          cases c with
          | thmInfo cv _ =>
            obtain ⟨-, vX, rfl⟩ := ConstantInfo.eraseThmVal_eq_thmInfo_iff.mp hcEq.symm
            exact ⟨vX, hcX⟩
          | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _
          | recInfo _ _ _ _ | projInfo _ =>
            rw [ConstantInfo.eraseThmVal_eq_nonThm_mp hcEq.symm rfl] at hcX
            exact hcX
      tables := fun {T} {cv} {caps} hT => by
        rcases installIdempSpec_find_mem hT with hold | ⟨hmem, rfl⟩
        · rw [installIdempSpec_find_of_ne (fun ci hci => hcoh.noBackTable ci hci T cv caps hold)]
          exact hx.tables hold
        · exact (hTablesExact (.indInfo cv caps) hmem cv caps rfl).symm }

/-! ### Non-semantic field invariance (`K2b`, `K5b`) and idempotent owned steps (`A3-F7`) -/

/-- `unfoldDefinition` is completely blind to the `ReducibilityHint` stored on `.defnInfo`
(unauthenticated prover `hintTag` differences across leaves have zero effect on `Rules.Red`). -/
theorem unfoldDefinition_hint_irrel {env₁ env₂ : Env md}
    (h : ∀ k, match env₁.find? k, env₂.find? k with
      | some (.defnInfo cv₁ v₁ _), some (.defnInfo cv₂ v₂ _) => cv₁ = cv₂ ∧ v₁ = v₂
      | o₁, o₂ => o₁ = o₂)
    (e : Expr md) : unfoldDefinition env₁ e = unfoldDefinition env₂ e := by
  unfold unfoldDefinition
  cases e.getAppFn with
  | const n _ =>
    dsimp only
    have hk := h n
    cases hf1 : env₁.find? n with
    | none =>
      cases hf2 : env₂.find? n with
      | none => rfl
      | some _ => rw [hf1, hf2] at hk; cases hk
    | some c1 =>
      cases hf2 : env₂.find? n with
      | none => rw [hf1, hf2] at hk; cases c1 <;> cases hk
      | some c2 =>
        rw [hf1, hf2] at hk
        cases c1 <;> cases c2 <;> dsimp only at hk ⊢
        all_goals first
          | rfl
          | (obtain ⟨rfl, rfl⟩ := hk; rfl)
          | (cases hk; try rfl)
  | _ => rfl

/-- Coherence of a prepended `added` constant list (produced by a re-checked / idempotent owned
declaration such as a promoted inductive block, `PUnit` basis injection, or shared dependency
checked by multiple leaves) against the already-populated glued environment `X`:
1. every constant `ci ∈ added` is already present in `X` coherently (`ConstCoherent`);
2. for every `.indInfo cv caps ∈ added`, the projection table visible in `⟨added ++ env.consts⟩`
   matches `X` up to `ConstantInfo.canonCoherent`;
3. `added` never retroactively attaches a projection table to an inductive already in `env`. -/
structure CoherentAdded (env X : Env md) (added : List (ConstantInfo md)) : Prop where
  coherent : ∀ ci ∈ added, ∃ cX, X.find? ci.name = some cX ∧ ConstCoherent ci cX
  tablesMatch : ∀ ci ∈ added, ∀ cv caps, ci = .indInfo cv caps →
    ((⟨added ++ env.consts⟩ : Env md).find? (projTableName cv.name)).map ConstantInfo.canonCoherent =
      (X.find? (projTableName cv.name)).map ConstantInfo.canonCoherent
  noBackTable : ∀ ci ∈ added, ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
    ci.name ≠ projTableName T

theorem CoherentAdded.nil (env X : Env md) : CoherentAdded env X [] where
  coherent := fun _ h => nomatch h
  tablesMatch := fun _ h => nomatch h
  noBackTable := fun _ h => nomatch h

private theorem env_find?_append_mem {env : Env md} :
    ∀ {added : List (ConstantInfo md)} {k : Key md} {c : ConstantInfo md},
      (⟨added ++ env.consts⟩ : Env md).find? k = some c →
      env.find? k = some c ∨ (c ∈ added ∧ c.name = k)
  | [], _, _, h => Or.inl h
  | a :: rest, k, c, h => by
    have hcons : (⟨a :: (rest ++ env.consts)⟩ : Env md).find? k = some c := h
    rw [Env.find?_cons] at hcons
    by_cases hak : a.name = k
    · rw [if_pos hak] at hcons
      obtain rfl := Option.some.inj hcons
      exact Or.inr ⟨List.mem_cons_self, hak⟩
    · rw [if_neg hak] at hcons
      rcases env_find?_append_mem (added := rest) hcons with hold | ⟨hmem, hnm⟩
      · exact Or.inl hold
      · exact Or.inr ⟨List.mem_cons_of_mem a hmem, hnm⟩

private theorem env_find?_append_of_ne {env : Env md} :
    ∀ {added : List (ConstantInfo md)} {k : Key md},
      (∀ ci ∈ added, ci.name ≠ k) →
      (⟨added ++ env.consts⟩ : Env md).find? k = env.find? k
  | [], _, _ => rfl
  | a :: rest, k, hne => by
    show (⟨a :: (rest ++ env.consts)⟩ : Env md).find? k = env.find? k
    rw [Env.find?_cons, if_neg (hne a List.mem_cons_self)]
    exact env_find?_append_of_ne (added := rest) (fun x hx => hne x (List.mem_cons_of_mem a hx))

/-- Prepending any `CoherentAdded env X added` batch onto `env` preserves `EnvExtCoherent`
against the unchanged glued environment `X`. -/
theorem EnvExtCoherent.append_coherent {env X : Env md} {added : List (ConstantInfo md)}
    (hx : EnvExtCoherent env X) (hcoh : CoherentAdded env X added) :
    EnvExtCoherent ⟨added ++ env.consts⟩ X where
  find := fun {k} {c} hf => by
    rcases env_find?_append_mem hf with hold | ⟨hmem, rfl⟩
    · exact hx.find hold
    · exact hcoh.coherent c hmem
  tables := fun {T} {cv} {caps} hT => by
    rcases env_find?_append_mem hT with hold | ⟨hmem, rfl⟩
    · rw [env_find?_append_of_ne (fun ci hci => hcoh.noBackTable ci hci T cv caps hold)]
      exact hx.tables hold
    · exact (hcoh.tablesMatch (.indInfo cv caps) hmem cv caps rfl).symm

/-- **Idempotent / re-checked single-declaration owned step gluing (`A3-F7`)**:
when a leaf checks an owned declaration `d` via `checkDeclTrieFinal` (e.g. a promoted block,
`PUnit` basis injection, or shared dependency checked by multiple leaves) whose newly added
constants `added` are already coherently present in the glued environment `X`, the glued
environment `X` stays unchanged — preserving `EnvModelTU V .verified X`, `EnvExtCoherent envLeaf' X`,
and all syntactic leaf invariants without requiring `DeclFresh X d` or `IndBlockFresh X`. -/
theorem partition_owned_idemp_step_envModelT {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md} {added : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X)
    (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
    (hcoh : CoherentAdded envLeaf X added)
    (hM : EnvModelTU V .verified X) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    PrimOpsPreserved ctx.prim envLeaf envLeaf' ∧
    EnvExtCoherent envLeaf' X ∧
    EnvModelTU V .verified X := by
  obtain ⟨ht, hp, hle, hag', hcaps', hrc', hpres, _⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  refine ⟨ht, hp, hle, hag', hcaps', hrc', hpres, ?_, hM⟩
  rw [hadded]
  exact hx.append_coherent hcoh

/-! ### Syntactic leaf-invariant propagation (`StoreInv`, `NatOpGuardInv`) across assumed & owned steps -/

theorem EnvModelT.storeInv {V : Type w} [SetTheory V] {μ : CheckMode} {X : Env md}
    (hM : EnvModelT V μ X) : Ix.Kernel.Open.StoreInv X :=
  let ⟨⟨mp, _⟩, _⟩ := hM
  ⟨mp.base2.wf, mp.base2.rec_ctors, mp.base2.proj_ok⟩

theorem EnvModelT.natOpGuardInv {V : Type w} [SetTheory V] {μ : CheckMode} {X : Env md}
    (hM : EnvModelT V μ X) : NatOpGuardInv X :=
  let ⟨⟨mp, _⟩, _⟩ := hM
  mp.toEnvFacts.nat_op_guard

theorem NatOpGuardInv.empty : NatOpGuardInv (md := md) Env.empty := by
  intro c _ hst
  unfold natOpStored at hst
  simp [Env.find?, Env.empty] at hst

theorem EnvExtThmBlind.find?_isSome_eq_nonThm {env X : Env md} (hx : EnvExtThmBlind env X)
    {k : Key md} {cX : ConstantInfo md}
    (hX : X.find? k = some cX) (hnt : cX.isThm = false)
    (hs : (env.find? k).isSome = true) : env.find? k = some cX := by
  cases hf : env.find? k with
  | none => rw [hf] at hs; exact nomatch hs
  | some c =>
    have hE := hx.toEnvExt_eraseThmVals.find (by rw [Env.find?_eraseThmVals, hf]; rfl)
    rw [Env.find?_eraseThmVals, hX] at hE
    have hEq := Option.some.inj hE
    have hcX : cX.eraseThmVal = cX :=
      ConstantInfo.eraseThmVal_of_nonThm (ConstantInfo.isThm_false_iff.mp hnt)
    rw [hcX] at hEq
    have hcEq : c = cX := ConstantInfo.eraseThmVal_eq_nonThm_mp hEq.symm hnt
    rw [hcEq]

/-- The `env`-local resolution clause of `ConstWF env c` (the only field of `ConstWF` that is
not already implied by `EnvWF X` and `ConstCoherent c cX`). -/
def ConstResolvesIn (env : Env md) (c : ConstantInfo md) : Prop :=
  c.toConstantVal.type.constsResolve env = true ∧
  (∀ cv v hint, c = .defnInfo cv v hint → v.constsResolve env = true) ∧
  (∀ cv mI rP rules, c = .recInfo cv mI rP rules → ∀ r ∈ rules,
    r.rhs.constsResolve env = true ∧
    ∀ lvls pins, r.fire = .nested lvls pins → ∀ pin ∈ pins, pin.constsResolve env = true) ∧
  (∀ tbl, c = .projInfo tbl → ∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
    b.constsResolve env = true)

/-- Every non-resolution clause of `ConstWF env c` is inherited from `EnvWF X` across
`ConstCoherent c cX`. -/
theorem constWF_of_constCoherent_resolves {env X : Env md} {c cX : ConstantInfo md}
    (hwfX : EnvWF X) (hX : X.find? c.name = some cX) (hcoh : ConstCoherent c cX)
    (hres : ConstResolvesIn env c) : ConstWF env c := by
  have hwfC := hwfX cX (List.mem_of_find?_eq_some hX)
  have hcvEq : c.toConstantVal = cX.toConstantVal := k5_coherent_toConstantVal_eq hcoh
  obtain ⟨ht1, ht2, _, ht4, hdX, hrX, hpX, hiX⟩ := hwfC
  obtain ⟨hrT, hrD, hrR, hrP⟩ := hres
  refine ⟨hcvEq ▸ ht1, hcvEq ▸ ht2, hrT, hcvEq ▸ ht4, ?_, ?_, ?_, ?_⟩
  · intro cv v hint hc
    subst hc
    obtain ⟨_, hintX, rfl⟩ := ConstantInfo.canonCoherent_eq_defnInfo_iff.mp hcoh.symm
    obtain ⟨g1, g2, _, g4⟩ := hdX cv v hintX rfl
    exact ⟨g1, g2, hrD cv v hint rfl, g4⟩
  · intro cv mI rP rules hc r hr
    subst hc
    have hcX : cX = .recInfo cv mI rP rules := ConstantInfo.canonCoherent_eq_nonThmProj_mp hcoh.symm rfl
    obtain ⟨g1, g2, _, g4, g5⟩ := hrX cv mI rP rules hcX r hr
    obtain ⟨rrhs, rpins⟩ := hrR cv mI rP rules rfl r hr
    refine ⟨g1, g2, rrhs, g4, fun lvls pins hfr => ?_⟩
    obtain ⟨n1, n2, n3, n4⟩ := g5 lvls pins hfr
    exact ⟨n1, n2, fun pin hpin =>
      let ⟨p1, p2, _, p4⟩ := n3 pin hpin
      ⟨p1, p2, rpins lvls pins hfr pin hpin, p4⟩, n4⟩
  · intro tbl hc
    subst hc
    obtain ⟨tblX, rfl, hcg⟩ := ConstantInfo.canonCoherent_eq_projInfo_iff.mp hcoh.symm
    obtain ⟨_, hlps, hnP, _, hnF, _, hbod, _, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
    obtain ⟨gsz, gbody⟩ := hpX tblX rfl
    refine ⟨by rw [← hbod, ← hnF]; exact gsz, fun i b hb => ?_⟩
    obtain ⟨b1, b2, _, b4⟩ := gbody i b (by rw [hbod]; exact hb)
    exact ⟨b1, by rw [← hlps]; exact b2, hrP tbl rfl i b hb, by rw [← hnP]; exact b4⟩
  · intro cv caps hc
    subst hc
    have hcX : cX = .indInfo cv caps := ConstantInfo.canonCoherent_eq_nonThmProj_mp hcoh.symm rfl
    exact hiX cv caps hcX

private theorem installIdempSpec_consts_mem {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {c : ConstantInfo md},
      c ∈ (installIdempSpec env cis).consts → c ∈ env.consts ∨ c ∈ cis
  | [], _, h => Or.inl h
  | ci :: rest, c, h => by
    unfold installIdempSpec at h
    cases hf : env.find? ci.name with
    | some _ =>
      rw [hf] at h
      rcases installIdempSpec_consts_mem h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem ci h2)
    | none =>
      rw [hf] at h
      rcases installIdempSpec_consts_mem h with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | hold
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hold
      · exact Or.inr (List.mem_cons_of_mem ci h2)

private theorem installIdempSpec_find?_isSome_mono {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md},
      (env.find? k).isSome = true → ((installIdempSpec env cis).find? k).isSome = true
  | [], _, h => h
  | ci :: rest, k, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find?_isSome_mono h
    | none =>
      apply installIdempSpec_find?_isSome_mono
      rw [Env.find?_cons_of_isSome hf h]; exact h

/-- `EnvWF` is preserved across any coherent assumed batch whose constants resolve in the
post-install leaf environment. -/
theorem envWF_installIdempSpec_of_coherent {env X : Env md} {cis : List (ConstantInfo md)}
    (hwf : EnvWF env) (hwfX : EnvWF X) (hcoh : CoherentAssumed env X cis)
    (hres : ∀ c ∈ cis, ConstResolvesIn (installIdempSpec env cis) c) :
    EnvWF (installIdempSpec env cis) := by
  intro c hc
  rcases installIdempSpec_consts_mem hc with hold | hnew
  · exact Ix.Kernel.Model.constWF_mono (fun n hn => installIdempSpec_find?_isSome_mono hn) (hwf c hold)
  · obtain ⟨cX, hcX, hcEq⟩ := hcoh.coherent c hnew
    exact constWF_of_constCoherent_resolves hwfX hcX hcEq (hres c hnew)

/-- `RecCtorsStored` transfers from `X` to any leaf `env` satisfying `EnvExtCoherent env X`,
`EnvWF env`, and `RecCtorsResolved env`. -/
theorem recCtorsStored_of_envExtCoherent {env X : Env md}
    (hX : RecCtorsStored X) (hx : EnvExtCoherent env X)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) : RecCtorsStored env := by
  intro n cv mI rP rules hf r hr
  have hfX : X.find? n = some (.recInfo cv mI rP rules) := hx.find_nonThmProj hf rfl
  obtain ⟨hruleX, hKX, hEtaX⟩ := hX n cv mI rP rules hfX r hr
  obtain ⟨cvj, hctorX, hpl, hnest, hne, htele⟩ := hruleX
  have hctorIsSome : (env.find? r.ctor).isSome = true := hrc.of_find hf r hr
  have hctorE : env.find? r.ctor = some (.ctorInfo cvj r.ctorParams r.nfields) :=
    hx.find?_isSome_eq_nonThmProj hctorX rfl hctorIsSome
  have hTmatch : ∀ {T : Key md} {us : List Level} {cvT : ConstantVal md} {caps : IndCaps md},
      (cvj.type.piResult).getAppFn = .const T us →
      X.find? T = some (.indInfo cvT caps) →
      env.find? T = some (.indInfo cvT caps) := by
    intro T us cvT caps hhead hTX
    have htyRes : cvj.type.constsResolve env = true :=
      (hwf _ (List.mem_of_find?_eq_some hctorE)).2.2.1
    have hfnRes : (cvj.type.piResult).getAppFn.constsResolve env = true :=
      constsResolve_getAppFn (constsResolve_piResult cvj.type htyRes)
    rw [hhead] at hfnRes
    exact hx.find?_isSome_eq_nonThmProj hTX rfl hfnRes
  refine ⟨⟨cvj, hctorE, hpl, hnest, hne, htele⟩, ?_, ?_⟩
  · intro hk
    have hkx := hKX hk
    unfold recRuleKOf at hkx ⊢
    rw [hctorX] at hkx; rw [hctorE]; dsimp only at hkx ⊢
    cases hhd : (cvj.type.piResult).getAppFn with
    | const T us =>
      rw [hhd] at hkx; dsimp only at hkx ⊢
      cases hTX : X.find? T with
      | none => rw [hTX] at hkx; exact nomatch hkx
      | some ciT =>
        rw [hTX] at hkx
        cases ciT with
        | indInfo cvT caps =>
          rw [hTmatch hhd hTX]; exact hkx
        | _ => exact nomatch hkx
    | _ => rw [hhd] at hkx; exact nomatch hkx
  · intro heta
    have hex := hEtaX heta
    unfold recRuleEtaOf at hex ⊢
    rw [hctorX] at hex; rw [hctorE]; dsimp only at hex ⊢
    cases hhd : (cvj.type.piResult).getAppFn with
    | const T us =>
      rw [hhd] at hex; dsimp only at hex ⊢
      cases hTX : X.find? T with
      | none => rw [hTX] at hex; exact nomatch hex
      | some ciT =>
        rw [hTX] at hex
        cases ciT with
        | indInfo cvT caps =>
          rw [hTmatch hhd hTX]; exact hex
        | _ => exact nomatch hex
    | _ => rw [hhd] at hex; exact nomatch hex

/-- Backwards-compatible `EnvExtThmBlind` corollary of `recCtorsStored_of_envExtCoherent`. -/
theorem recCtorsStored_of_envExtThmBlind {env X : Env md}
    (hX : RecCtorsStored X) (hx : EnvExtThmBlind env X)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) : RecCtorsStored env :=
  recCtorsStored_of_envExtCoherent hX (EnvExtCoherent.of_envExtThmBlind hx) hwf hrc

/-- Head-presence condition for every stored projection table in `env`: the structure's
inductive former, its single constructor, and (if `tbl.off ≥ 2`) its chain axioms are present. -/
def ProjHeadsPresent (env : Env md) : Prop :=
  ∀ n tbl, env.find? n = some (.projInfo tbl) →
    (env.find? tbl.structName).isSome = true ∧
    (env.find? tbl.ctor).isSome = true ∧
    (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields → (env.find? (projChainKey tbl.structName i)).isSome = true)

/-- `ProjOkT` transfers from `X` to any leaf `env` satisfying `EnvExtCoherent env X` and
`ProjHeadsPresent env`. -/
theorem projOkT_of_envExtCoherent {env X : Env md}
    (hX : ProjOkT X) (hx : EnvExtCoherent env X) (hph : ProjHeadsPresent env) : ProjOkT env := by
  intro n tbl hf i hi
  obtain ⟨tblX, hfX, hcg⟩ := hx.find_proj_coh hf
  obtain ⟨hsn, hlps, hnP, hct, hnF, hss, _, hoff, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
  obtain ⟨h1, h2, h3, ⟨cvT, caps, hTX, hTlps, hTsp⟩, ⟨cvC, hCX, hClps, hCsp⟩, hch⟩ :=
    hX n tblX hfX i (hnF ▸ hi)
  obtain ⟨hsT, hsC, hsCh⟩ := hph n tbl hf
  dsimp only [ProjTable.entry] at h1 h2 h3 hTX hTlps hTsp hCX hClps hCsp hch ⊢
  rw [← hsn] at h1 hTX hCsp hch
  rw [← hct] at h2 hCX
  rw [← hnF] at h3 hCX hCsp
  rw [← hlps] at hTlps hClps hCsp
  rw [← hnP] at hTsp hCX hCsp
  rw [← hss] at hTsp
  rw [← hoff] at hch
  refine ⟨h1, h2, h3,
    ⟨cvT, caps, hx.find?_isSome_eq_nonThmProj hTX rfl hsT, hTlps, hTsp⟩,
    ⟨cvC, hx.find?_isSome_eq_nonThmProj hCX rfl hsC, hClps, hCsp⟩, ?_⟩
  rcases hch with hle | ⟨cv, hchX⟩
  · exact Or.inl hle
  · rcases hsCh with hle | hall
    · exact Or.inl hle
    · exact Or.inr ⟨cv, hx.find?_isSome_eq_nonThmProj hchX rfl (hall i hi)⟩

/-- Backwards-compatible `EnvExtThmBlind` corollary of `projOkT_of_envExtCoherent`. -/
theorem projOkT_of_envExtThmBlind {env X : Env md}
    (hX : ProjOkT X) (hx : EnvExtThmBlind env X) (hph : ProjHeadsPresent env) : ProjOkT env :=
  projOkT_of_envExtCoherent hX (EnvExtCoherent.of_envExtThmBlind hx) hph

theorem installIdempSpec_find_old {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md} {c : ConstantInfo md},
      env.find? k = some c → (installIdempSpec env cis).find? k = some c
  | [], _, _, h => h
  | ci :: rest, k, c, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find_old h
    | none =>
      apply installIdempSpec_find_old
      exact Env.find?_cons_of_fresh hf h

/-- Combined `StoreInv` preservation across a coherent assumed batch installed via
`installIdempSpec`. -/
theorem storeInv_installIdempSpec_of_coherent {env X : Env md} {cis : List (ConstantInfo md)}
    (hS : Ix.Kernel.Open.StoreInv env) (hSX : Ix.Kernel.Open.StoreInv X)
    (hx : EnvExtCoherent env X) (hcoh : CoherentAssumed env X cis)
    (hrc' : RecCtorsResolved (installIdempSpec env cis))
    (hres : ∀ c ∈ cis, ConstResolvesIn (installIdempSpec env cis) c)
    (hph : ∀ c ∈ cis, ∀ tbl, c = .projInfo tbl →
      ((installIdempSpec env cis).find? tbl.structName).isSome = true ∧
      ((installIdempSpec env cis).find? tbl.ctor).isSome = true ∧
      (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields →
        ((installIdempSpec env cis).find? (projChainKey tbl.structName i)).isSome = true)) :
    Ix.Kernel.Open.StoreInv (installIdempSpec env cis) := by
  have hx' : EnvExtCoherent (installIdempSpec env cis) X :=
    installIdempSpec_preserves_envExtCoherent hx hcoh
  have hwf' : EnvWF (installIdempSpec env cis) :=
    envWF_installIdempSpec_of_coherent hS.wf hSX.wf hcoh hres
  have hrcS' : RecCtorsStored (installIdempSpec env cis) :=
    recCtorsStored_of_envExtCoherent hSX.rec_ctors hx' hwf' hrc'
  have hproj' : ProjOkT (installIdempSpec env cis) := by
    intro n tbl hf i hi
    rcases installIdempSpec_find_mem hf with hold | ⟨hmem, _⟩
    · exact TowerHead.mono (fun _ _ _ hf0 => installIdempSpec_find_old hf0)
        (hS.proj_ok n tbl hold i hi)
    · obtain ⟨tblX, hfX, hcg⟩ := hx'.find_proj_coh hf
      obtain ⟨hsn, hlps, hnP, hct, hnF, hss, _, hoff, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
      obtain ⟨h1, h2, h3, ⟨cvT, caps, hTX, hTlps, hTsp⟩, ⟨cvC, hCX, hClps, hCsp⟩, hch⟩ :=
        hSX.proj_ok n tblX hfX i (hnF ▸ hi)
      obtain ⟨hsT, hsC, hsCh⟩ := hph _ hmem tbl rfl
      dsimp only [ProjTable.entry] at h1 h2 h3 hTX hTlps hTsp hCX hClps hCsp hch ⊢
      rw [← hsn] at h1 hTX hCsp hch
      rw [← hct] at h2 hCX
      rw [← hnF] at h3 hCX hCsp
      rw [← hlps] at hTlps hClps hCsp
      rw [← hnP] at hTsp hCX hCsp
      rw [← hss] at hTsp
      rw [← hoff] at hch
      refine ⟨h1, h2, h3,
        ⟨cvT, caps, hx'.find?_isSome_eq_nonThmProj hTX rfl hsT, hTlps, hTsp⟩,
        ⟨cvC, hx'.find?_isSome_eq_nonThmProj hCX rfl hsC, hClps, hCsp⟩, ?_⟩
      rcases hch with hle | ⟨cv, hchX⟩
      · exact Or.inl hle
      · rcases hsCh with hle | hall
        · exact Or.inl hle
        · exact Or.inr ⟨cv, hx'.find?_isSome_eq_nonThmProj hchX rfl (hall i hi)⟩
  exact ⟨hwf', hrcS', hproj'⟩

/-- `NatOpGuardInv` preservation across `installIdempSpec` given `natOpGuard` on any newly
installed `Nat` op. -/
theorem natOpGuardInv_installIdempSpec {env : Env md} {cis : List (ConstantInfo md)}
    (hnop : NatOpGuardInv env)
    (hnew : ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
      natOpStored (installIdempSpec env cis) c.name = true →
      natOpGuard (installIdempSpec env cis) c.name = true) :
    NatOpGuardInv (installIdempSpec env cis) := by
  intro c hc hst
  unfold natOpStored at hst
  cases hf : (installIdempSpec env cis).find? c with
  | none => rw [hf] at hst; exact nomatch hst
  | some ci =>
    rw [hf] at hst
    cases ci with
    | defnInfo cv v hint =>
      rcases installIdempSpec_find_mem hf with hold | ⟨hmem, hnm⟩
      · have hg0 : natOpGuard env c = true := hnop c hc (by unfold natOpStored; rw [hold])
        have hextFind : ∀ {k : Key md} {x : ConstantInfo md},
            env.find? k = some x → (installIdempSpec env cis).find? k = some x :=
          fun h0 => installIdempSpec_find_old h0
        unfold natOpGuard at hg0 ⊢
        simp only [Bool.and_eq_true] at hg0 ⊢
        obtain ⟨⟨hlit, hdeps⟩, hbool⟩ := hg0
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · unfold natLitSupported at hlit ⊢
          simp only [Bool.and_eq_true] at hlit ⊢
          obtain ⟨⟨h1, h2⟩, h3⟩ := hlit
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · cases hfn : env.find? natName with
            | none => rw [hfn] at h1; exact nomatch h1
            | some x => rw [hextFind hfn]; rw [hfn] at h1; exact h1
          · cases hfz : env.find? natZeroName with
            | none => rw [hfz] at h2; exact nomatch h2
            | some x => rw [hextFind hfz]; rw [hfz] at h2; exact h2
          · cases hfs : env.find? natSuccName with
            | none => rw [hfs] at h3; exact nomatch h3
            | some x => rw [hextFind hfs]; rw [hfs] at h3; exact h3
        · rw [List.all_eq_true] at hdeps ⊢
          intro n hn
          have hdn := hdeps n hn
          cases hfn : env.find? n with
          | none => rw [hfn] at hdn; exact nomatch hdn
          | some _ => rw [hextFind hfn]; rw [hfn] at hdn; exact hdn
        · split
          · next hcond =>
            rw [if_pos hcond] at hbool
            simp only [Bool.and_eq_true] at hbool ⊢
            refine ⟨?_, ?_⟩
            · cases hft : env.find? boolTrueName with
              | none => rw [hft] at hbool; exact nomatch hbool.1
              | some _ => rw [hextFind hft]; rw [hft] at hbool; exact hbool.1
            · cases hff : env.find? boolFalseName with
              | none => rw [hff] at hbool; exact nomatch hbool.2
              | some _ => rw [hextFind hff]; rw [hff] at hbool; exact hbool.2
          · rfl
      · rw [← hnm] at hc hf ⊢
        exact hnew (.defnInfo cv v hint) hmem hc (by unfold natOpStored; rw [hf])
    | _ => exact nomatch hst

/-- Every `rulesJND` declaration step preserves `StoreInv` (`EnvWF ∧ RecCtorsStored ∧ ProjOkT`)
with zero model on the leaf. -/
theorem declRunJ_preserves_storeInv_rulesJND {env env₂ : Env md} {d : Declaration md}
    (hS : Ix.Kernel.Open.StoreInv env)
    (hrun : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    Ix.Kernel.Open.StoreInv env₂ :=
  storeFoldRoutes (.cons hrun.nd_to_rulesJ_indRoutes .nil) hS

private theorem natOp_not_reserved {c : Key md} (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    reservedBasisNames.contains c = false := by
  have hall1 : (natOpNames (md := md)).all (fun k => !reservedBasisNames.contains k) = true := by
    cases md <;> decide
  have hall2 : (natDivModNames (md := md)).all (fun k => !reservedBasisNames.contains k) = true := by
    cases md <;> decide
  rcases hc with h | h
  · have h1 := List.all_eq_true.mp hall1 c h
    cases hb : reservedBasisNames.contains c with
    | false => rfl
    | true => rw [hb] at h1; exact nomatch h1
  · have h2 := List.all_eq_true.mp hall2 c h
    cases hb : reservedBasisNames.contains c with
    | false => rfl
    | true => rw [hb] at h2; exact nomatch h2

private theorem natOp_is_role {c : Key md} (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    keyIsRole c = true := by
  have hall1 : (natOpNames (md := md)).all keyIsRole = true := by cases md <;> decide
  have hall2 : (natDivModNames (md := md)).all keyIsRole = true := by cases md <;> decide
  rcases hc with h | h
  · exact List.all_eq_true.mp hall1 c h
  · exact List.all_eq_true.mp hall2 c h

private theorem natOpGuardInv_of_noNewNatOpDefn {env env₂ : Env md}
    (hnop : NatOpGuardInv env) (hext : EnvExt env env₂)
    (hno : ∀ c, (c ∈ natOpNames ∨ c ∈ natDivModNames) →
      ∀ cv v hint, env₂.find? c = some (.defnInfo cv v hint) →
        env.find? c = some (.defnInfo cv v hint)) :
    NatOpGuardInv env₂ := by
  intro c hc hst
  unfold natOpStored at hst
  cases hf : env₂.find? c with
  | none => rw [hf] at hst; exact nomatch hst
  | some ci =>
    rw [hf] at hst
    cases ci with
    | defnInfo cv v hint =>
      have hold := hno c hc cv v hint hf
      exact natOpGuard_ext hext (hnop c hc (by unfold natOpStored; rw [hold]))
    | _ => exact nomatch hst

private theorem natOpGuardInv_of_basis {env env₂ : Env md} {kind : BasisKind}
    (hnop : NatOpGuardInv env) (hrun : DeclBasisRun env kind env₂) :
    NatOpGuardInv env₂ := by
  refine natOpGuardInv_of_noNewNatOpDefn hnop (basisRun_envExt hrun) ?_
  intro c hc cv v hint hf
  have hns : NewSat env env₂ (fun ci =>
      (match ci with | .projInfo _ => true | _ => reservedBasisNames.contains ci.name) = true) :=
    basis_newSat (basis_declsA_reserved kind) hrun
  rcases hns c (.defnInfo cv v hint) hf with hold | hres
  · exact hold
  · have hnm : cv.name = c := Ix.Kernel.Semantics.Env.find?_name hf
    dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hres
    rw [hnm, natOp_not_reserved hc] at hres
    exact nomatch hres

/-- Every `rulesJND` declaration step preserves `NatOpGuardInv` with zero model on the leaf. -/
theorem declRunJ_preserves_natOpGuardInv {env env₂ : Env md} {d : Declaration md}
    (hnop : NatOpGuardInv env)
    (hrun : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    NatOpGuardInv env₂ := by
  have hext : EnvExt env env₂ := declRunJ_envExt_routes hrun
  cases d with
  | defnDecl cv _ hint =>
    obtain ⟨type', value', _, _, rfl, hnat, hdm⟩ := hrun
    intro c hc hst
    by_cases hceq : cv.name = c
    · subst hceq
      rcases hc with hn | hd
      · exact (hnat (List.contains_iff_mem.mpr hn)).1
      · have hdiv := (hdm (List.contains_iff_mem.mpr hd)).1
        unfold divModEnvGuard at hdiv
        simp only [Bool.and_eq_true] at hdiv
        exact hdiv.1.1.1.1
    · have hst0 : natOpStored env c = true := by
        unfold natOpStored at hst ⊢
        have hfEq : Env.find? ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint :: env.consts⟩ c =
            env.find? c := by
          rw [Env.find?_cons]
          split
          · next heq => exact absurd heq hceq
          · rfl
        rw [hfEq] at hst
        exact hst
      exact natOpGuard_ext hext (hnop c hc hst0)
  | thmDecl _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hrun
    refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | opaqueDecl _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := hrun
    refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun _ _ _ _ _ hf => ?_
    rw [Env.find?_cons] at hf
    split at hf
    · exact nomatch hf
    · exact hf
  | axiomDecl _ =>
    rcases hrun with ⟨_, rfl⟩ | ⟨_, _, hbr⟩
    · exact hnop
    · rcases hbr with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun _ _ _ _ _ hf => ?_
        rw [Env.find?_cons] at hf
        split at hf
        · exact nomatch hf
        · exact hf
      · exact hnop
  | basisDecl _ => exact natOpGuardInv_of_basis hnop hrun
  | quotDecl k _ =>
    cases k with
    | type => exact natOpGuardInv_of_basis hnop hrun
    | ctor | lift | ind | sound => subst hrun; exact hnop
  | indDecl block _ =>
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some _ => rw [hpin] at hrun; exact natOpGuardInv_of_basis hnop hrun
    | none =>
      rw [hpin] at hrun
      refine natOpGuardInv_of_noNewNatOpDefn hnop hext fun c hc cv v hint hf => ?_
      rcases hrun with ⟨_, _, hN⟩ | hM | ⟨_, _, hN⟩ | hT
      · have hns := native_newSat (Q := fun ci => ∀ cv v h, ci ≠ .defnInfo cv v h)
          (fun _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ _ _ hh => nomatch hh)
          (fun _ _ _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ hh => nomatch hh) hN
        rcases hns c (.defnInfo cv v hint) hf with hold | hno
        · exact hold
        · exact absurd rfl (hno cv v hint)
      · have hns := modeled_newSat (Q := fun ci => ∀ cv v h, ci ≠ .defnInfo cv v h)
          (fun _ _ _ _ hh => nomatch hh) (fun _ _ _ _ _ _ hh => nomatch hh)
          (fun _ _ _ _ _ _ _ hh => nomatch hh) hM
        rcases hns c (.defnInfo cv v hint) hf with hold | hno
        · exact hold
        · exact absurd rfl (hno cv v hint)
      · have hns := nativeNoRec_newSat (Q := fun ci => ∀ cv v h, ci ≠ .defnInfo cv v h)
          (fun _ _ _ _ _ hh => nomatch hh) (fun _ _ _ _ _ _ hh => nomatch hh)
          (fun _ _ _ _ hh => nomatch hh) hN
        rcases hns c (.defnInfo cv v hint) hf with hold | hno
        · exact hold
        · exact absurd rfl (hno cv v hint)
      · obtain ⟨ws, _, _, _, rfl, _⟩ := hT
        have hf' : (⟨(twinRecs ws ++ twinModels ws) ++ env.consts⟩ : Env md).find? c =
            some (.defnInfo cv v hint) := by
          simpa [List.append_assoc] using hf
        rcases env_find?_append_mem hf' with hold | ⟨hmem, hnm⟩
        · exact hold
        · rcases List.mem_append.mp hmem with hrec | hmod
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp hrec
            exact nomatch heq
          · obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hmod
            unfold TwinRecPart.modelInfo? at hw
            obtain ⟨⟨_, _, _⟩, _, heq⟩ := Option.map_eq_some_iff.mp hw
            have hnmEq : (ConstantInfo.defnInfo cv v hint).name = auxKey w.cvW.name .model := by
              rw [← heq]; rfl
            have hcEq : c = auxKey w.cvW.name .model := hnm.symm.trans hnmEq
            have hr := natOp_is_role hc
            rw [hcEq] at hr
            simp [keyIsRole, auxKey] at hr

/-- Every theorem-blind uniform-route declaration step preserves `NatOpGuardInv` with zero
model on the leaf. -/
theorem declRunJ_preserves_natOpGuardInv_uniform {env env₂ : Env md} {d : Declaration md}
    (hnop : NatOpGuardInv env)
    (hrun : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env d env₂) :
    NatOpGuardInv env₂ := by
  cases d with
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      exact declRunJ_preserves_natOpGuardInv hnop
        ((DeclRunJ.indDecl_pinned_iff (Ind₂ := IndRoutesJ rulesJND env) hpin).mp hrun)
    | none =>
      simp only [DeclRunJ, hpin] at hrun
      refine natOpGuardInv_of_noNewNatOpDefn hnop hrun.envExt fun c _ cv v hint hf => ?_
      obtain ⟨added, rfl, hno⟩ := hrun.added_noDefn
      rcases find?_append_cases hf with ⟨hmem, -⟩ | ⟨-, hE⟩
      · exact absurd rfl (hno _ hmem cv v hint)
      · exact hE
  | defnDecl cv v h => exact declRunJ_preserves_natOpGuardInv (d := .defnDecl cv v h) hnop hrun
  | thmDecl cv v => exact declRunJ_preserves_natOpGuardInv (d := .thmDecl cv v) hnop hrun
  | opaqueDecl cv v => exact declRunJ_preserves_natOpGuardInv (d := .opaqueDecl cv v) hnop hrun
  | axiomDecl cv => exact declRunJ_preserves_natOpGuardInv (d := .axiomDecl cv) hnop hrun
  | basisDecl kind => exact declRunJ_preserves_natOpGuardInv (d := .basisDecl kind) hnop hrun
  | quotDecl k cv =>
    cases k with
    | type => exact declRunJ_preserves_natOpGuardInv (d := .quotDecl .type cv) hnop hrun
    | ctor => exact declRunJ_preserves_natOpGuardInv (d := .quotDecl .ctor cv) hnop hrun
    | lift => exact declRunJ_preserves_natOpGuardInv (d := .quotDecl .lift cv) hnop hrun
    | ind => exact declRunJ_preserves_natOpGuardInv (d := .quotDecl .ind cv) hnop hrun
    | sound => exact declRunJ_preserves_natOpGuardInv (d := .quotDecl .sound cv) hnop hrun

/-! ## Part 4: `Rename`/`Frame` cross-leaf isolation and leaf-local `.model` keys -/

/-- Every `EnvFrame P env X` (`Rename/Frame.lean`) on a `P`-good environment `env`
is an `EnvExtThmBlind env X`. -/
theorem EnvExtThmBlind.of_envFrame {P : KeyScope md} {env X : Env md}
    (hfr : EnvFrame P env X)
    (hdom : ∀ k c, env.find? k = some c → k.Good P)
    (hpt : ∀ T cv caps, env.find? T = some (.indInfo cv caps) → (projTableName T).Good P) :
    EnvExtThmBlind env X where
  find := fun {k} {c} hf => by
    have hEq := hfr.find_eq (hdom k c hf)
    rw [hf] at hEq
    cases c with
    | thmInfo _ v => exact ⟨v, hEq⟩
    | _ => exact hEq
  tables := fun hT => congrArg (Option.map ConstantInfo.eraseThmVal) (hfr.find_eq (hpt _ _ _ hT))

/-- A leaf-local `.model` key `auxKey k .model` is distinct from every user `.id` or `.role` key. -/
theorem auxKey_model_ne_id (k : Key md) (a : md.Id) : auxKey k .model ≠ .id a :=
  fun h => nomatch h

theorem auxKey_model_ne_role (k : Key md) (r : Role) : auxKey k .model ≠ .role r :=
  fun h => nomatch h

/-- Leaf-local `.model` isolation condition: no recursor already present on the leaf
without a `.model` definition acquires one retroactively in `X`. -/
def NoLateModel (env X : Env md) : Prop :=
  ∀ {k : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)},
    env.find? k = some (.recInfo cv mI rP rules) →
    (∀ cvm mval hint, env.find? (auxKey k .model) ≠ some (.defnInfo cvm mval hint)) →
    ∀ cvm mval hint, X.find? (auxKey k .model) ≠ some (.defnInfo cvm mval hint)

/-- Construct `TwinEnvCompat env X` directly from syntactic leaf invariants (`EnvWF`,
`RecCtorsResolved`) and `NoLateModel env X`. -/
theorem twinEnvCompat_of_leaf_invariants {env X : Env md}
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnlm : NoLateModel env X) :
    TwinEnvCompat env X where
  ctorTypesResolve := ctorTypesResolve_of_envWF hwf
  recCtorsResolve := fun hf => hrc.of_find hf
  noLateModel := hnlm

/-! ## Part 5: Multi-leaf DAG gluing capstone -/

/-- One atomic step in a topological multi-leaf partition schedule over `n` leaves,
advancing either an assuming leaf (leaving the glued environment `X` unchanged) or
an owning leaf (checking one declaration via `checkDeclTrieFinal` using only syntactic
leaf invariants and advancing both the leaf and the glued environment `X`). -/
inductive PartitionStep (n : Nat) :
    (Fin n → Env md) → Env md → (Fin n → Env md) → Env md → Prop where
  /-- Leaf `k` advances a coherent batch of assumed constants via `advanceAssumedListFinal`. -/
  | assumed (k : Fin n) {leafEnvs : Fin n → Env md} {X : Env md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat} {envLeaf' : Env md}
      {cis : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie)
      (hag : EnvAgree ctx.trie limit (leafEnvs k))
      (hcaps : FinalCapsMatch ctx (leafEnvs k))
      (hrc : RecCtorsResolved (leafEnvs k))
      (hadv : advanceAssumedListFinal (ctx, limit, leafEnvs k) cis = some (ctx', limit', envLeaf'))
      (hcoh : CoherentAssumed (leafEnvs k) X cis) :
      PartitionStep n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X
  /-- Leaf `k` checks an owned declaration `d` via `checkDeclTrieFinal` under syntactic
  leaf invariants only, adding the exact same `added` constants to both `leafEnvs k`
  and the glued environment `X`. -/
  | owned (k : Fin n) {leafEnvs : Fin n → Env md} {X X' : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat} {envLeaf' : Env md}
      {d : Declaration md}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit (leafEnvs k))
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx (leafEnvs k))
      (hwf : EnvWF (leafEnvs k))
      (hrc : RecCtorsResolved (leafEnvs k))
      (hnop : NatOpGuardInv (leafEnvs k))
      (hprim : PrimEnableValidND ctx.prim (leafEnvs k))
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, leafEnvs k) d = .ok (ctx', limit', envLeaf'))
      (hnlm : NoLateModel (leafEnvs k) X)
      (hfresh : DeclFresh X d)
      (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        IndBlockFresh X block nP)
      (hfreshPt : ∀ added, envLeaf' = ⟨added ++ (leafEnvs k).consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hXeq : (envLeaf' = leafEnvs k ∧ X' = X) ∨
        ∃ added, envLeaf' = ⟨added ++ (leafEnvs k).consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :
      PartitionStep n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X'
  /-- **Idempotent / re-checked owned declaration step (`A3-F7`)**: leaf `k` checks an
  owned declaration `d` via `checkDeclTrieFinal` (e.g. a promoted inductive block, `PUnit`
  basis injection, or shared dependency checked by multiple leaves) whose added constants
  `added` are already coherently present in the glued environment `X` (`CoherentAdded`).
  Leaves `X` unchanged without requiring `DeclFresh X d` or `IndBlockFresh X`. -/
  | ownedIdemp (k : Fin n) {leafEnvs : Fin n → Env md} {X : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat} {envLeaf' : Env md}
      {d : Declaration md} {added : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit (leafEnvs k))
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx (leafEnvs k))
      (hwf : EnvWF (leafEnvs k))
      (hrc : RecCtorsResolved (leafEnvs k))
      (hnop : NatOpGuardInv (leafEnvs k))
      (hprim : PrimEnableValidND ctx.prim (leafEnvs k))
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, leafEnvs k) d = .ok (ctx', limit', envLeaf'))
      (hadded : envLeaf' = ⟨added ++ (leafEnvs k).consts⟩)
      (hcoh : CoherentAdded (leafEnvs k) X added) :
      PartitionStep n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X

/-- A complete multi-leaf partition schedule starting from empty leaf environments and
the empty glued environment. -/
inductive PartitionSchedule (n : Nat) : (Fin n → Env md) → Env md → Prop where
  | empty : PartitionSchedule n (fun _ => Env.empty) Env.empty
  | step {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md} :
      PartitionSchedule n leafEnvs X →
      PartitionStep n leafEnvs X leafEnvs' X' →
      PartitionSchedule n leafEnvs' X'

/-- **Single-step preservation of the multi-leaf gluing invariant**:
`EnvModelTU V .verified X ∧ NoProjFnNames X ∧ ∀ j, EnvExtCoherent (leafEnvs j) X`,
given the uniform installer's model step `hU`. -/
theorem partition_step_envModelTU_of {V : Type w} [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md}
    (hstep : PartitionStep n leafEnvs X leafEnvs' X')
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X)
    (hExt : ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) :
    EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧
      ∀ j : Fin n, EnvExtCoherent (leafEnvs' j) X' := by
  cases hstep with
  | assumed k hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv (hExt k) hcoh
    refine ⟨hM, hnpf, fun j => ?_⟩
    dsimp only
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx'
    · rw [if_neg hjk]; exact hExt j
  | owned k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
    have hcompat : TwinEnvCompat (leafEnvs k) X :=
      twinEnvCompat_of_leaf_invariants hwf hrc hnlm
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hnpf₁, hrel₁⟩ :=
      partition_owned_step_envModelT_of hU hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
        (hExt k) hcompat hfresh hfreshInd hfreshPt hnpf hM
    have hEqX : X' = X₁ := by
      rcases hXeq with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
      · rcases hrel₁ with ⟨_, rfl⟩ | ⟨a2, h2, rfl⟩
        · rfl
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h2)
          simp only [List.length_append] at hl
          have hnil : a2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
      · rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h1)
          simp only [List.length_append] at hl
          have hnil : a1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
        · have hc : a1 ++ (leafEnvs k).consts = a2 ++ (leafEnvs k).consts :=
            congrArg Env.consts (h1.symm.trans h2)
          have ha : a1 = a2 := list_append_cancel_right hc
          subst ha; rfl
    subst hEqX
    refine ⟨hM₁, hnpf₁, fun j => ?_⟩
    dsimp only
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx₁
    · rw [if_neg hjk]; exact (hExt j).trans (EnvExtCoherent.of_envExt hXX₁)
  | ownedIdemp k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
    obtain ⟨_, _, _, _, _, _, _, hx', hM'⟩ :=
      partition_owned_idemp_step_envModelT hinv hwfT hag hnla hcaps hwf hrc hnop hprim
        hcheck (hExt k) hadded hcoh hM
    refine ⟨hM', hnpf, fun j => ?_⟩
    dsimp only
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx'
    · rw [if_neg hjk]; exact hExt j

/-- **Multi-leaf DAG gluing theorem (`EnvModelTU`)**:
every completed `PartitionSchedule` yields a full verified uniform model
`EnvModelTU V .verified X` (with `ThmValOk` and `EtaFamiliesClosed`), `NoProjFnNames X`,
and `EnvExtCoherent (leafEnvs j) X` for every leaf, parameterized by `hU`. -/
theorem partition_fold_envModelTU_of (V : Type w) [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    EnvModelTU V .verified X ∧ NoProjFnNames X ∧
      ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
  induction hsched with
  | empty => exact ⟨EnvModelTU.empty, NoProjFnNames.empty, fun _ => EnvExtCoherent.refl Env.empty⟩
  | step _ hstep ih => exact partition_step_envModelTU_of hU hstep ih.1 ih.2.1 ih.2.2

/-- The kernel's invariant `EnvModelT` on the glued union (parameterized by `hU`). -/
theorem partition_fold_envModelT_of (V : Type w) [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    EnvModelT V .verified X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X :=
  let h := partition_fold_envModelTU_of V hU hsched
  ⟨h.1.toT, h.2.2⟩

/-- **Public `Ix.Kernel.Model` soundness for a glued multi-leaf partition**
(parameterized by `hU`). -/
theorem partition_glued_model_sound_of (V : Type w) [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    Nonempty (Ix.Kernel.Model V X) := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT_of V hU hsched
  exact ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩

/-- **Consistency (`False`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `False` (parameterized by `hU`). -/
theorem partition_no_proof_of_False_of (V : Type w) [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT_of V hU hsched
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- **Consistency (`Empty`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `Empty` (parameterized by `hU`). -/
theorem partition_no_proof_of_Empty_of (V : Type w) [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT_of V hU hsched
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-- **Per-leaf consistency (`False`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `False` (parameterized by `hU`). -/
theorem partition_leaf_no_proof_of_False_of (V : Type w) [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const falseName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, hExt⟩ := partition_fold_envModelT_of V hU hsched
  obtain ⟨cX, hcX, hcc⟩ := (hExt k).find hf
  have hcv : cX.toConstantVal = c.toConstantVal := (k5_coherent_toConstantVal_eq hcc).symm
  exact no_constant_of_False mp cX (List.mem_of_find?_eq_some hcX) (by rw [hcv, hty])

/-- **Per-leaf consistency (`Empty`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `Empty` (parameterized by `hU`). -/
theorem partition_leaf_no_proof_of_Empty_of (V : Type w) [SetTheory V] {n : Nat}
    (hU : UniformStepSound (md := md) V .verified)
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const emptyName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, hExt⟩ := partition_fold_envModelT_of V hU hsched
  obtain ⟨cX, hcX, hcc⟩ := (hExt k).find hf
  have hcv : cX.toConstantVal = c.toConstantVal := (k5_coherent_toConstantVal_eq hcc).symm
  exact no_constant_of_Empty mp cX (List.mem_of_find?_eq_some hcX) (by rw [hcv, hty])

/-- **Multi-leaf DAG gluing theorem (`EnvModelTU`)** with `UniformStepSound` discharged. -/
theorem partition_step_envModelTU {V : Type w} [SetTheory V] {n : Nat}
    {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md}
    (hstep : PartitionStep n leafEnvs X leafEnvs' X')
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X)
    (hExt : ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) :
    EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧
      ∀ j : Fin n, EnvExtCoherent (leafEnvs' j) X' :=
  partition_step_envModelTU_of (uniformStepSound V .verified) hstep hM hnpf hExt

/-- **Multi-leaf DAG gluing theorem (`EnvModelTU`)** with `UniformStepSound` discharged. -/
theorem partition_fold_envModelTU (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    EnvModelTU V .verified X ∧ NoProjFnNames X ∧
      ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X :=
  partition_fold_envModelTU_of V (uniformStepSound V .verified) hsched

/-- The kernel's invariant `EnvModelT` on the glued union of a multi-leaf partition. -/
theorem partition_fold_envModelT (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    EnvModelT V .verified X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X :=
  partition_fold_envModelT_of V (uniformStepSound V .verified) hsched

/-- **Public `Ix.Kernel.Model` soundness for a glued multi-leaf partition**. -/
theorem partition_glued_model_sound (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    Nonempty (Ix.Kernel.Model V X) :=
  partition_glued_model_sound_of V (uniformStepSound V .verified) hsched

/-- **Consistency (`False`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `False`. -/
theorem partition_no_proof_of_False (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const falseName [] → False :=
  partition_no_proof_of_False_of V (uniformStepSound V .verified) hsched

/-- **Consistency (`Empty`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `Empty`. -/
theorem partition_no_proof_of_Empty (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False :=
  partition_no_proof_of_Empty_of V (uniformStepSound V .verified) hsched

/-- **Per-leaf consistency (`False`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `False`. -/
theorem partition_leaf_no_proof_of_False (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const falseName []) : False :=
  partition_leaf_no_proof_of_False_of V (uniformStepSound V .verified) hsched k hf hty

/-- **Per-leaf consistency (`Empty`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `Empty`. -/
theorem partition_leaf_no_proof_of_Empty (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const emptyName []) : False :=
  partition_leaf_no_proof_of_Empty_of V (uniformStepSound V .verified) hsched k hf hty

/-! ## Part 6: Single-leaf schedules (`LeafStep`, `LeafScheduleFrom`) and multi-leaf lifting -/

/-- One atomic step of a single leaf against an evolving glued environment `X`
(supporting assumed-constant advancement, fresh owned declarations, and idempotent /
re-checked owned declarations). -/
inductive LeafStep : Env md → Env md → Env md → Env md → Prop where
  | assumed {envLeaf envLeaf' X : Env md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {cis : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx', limit', envLeaf'))
      (hcoh : CoherentAssumed envLeaf X cis) :
      LeafStep envLeaf X envLeaf' X
  | owned {envLeaf envLeaf' X X' : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {d : Declaration md}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : NatOpGuardInv envLeaf)
      (hprim : PrimEnableValidND ctx.prim envLeaf)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hnlm : NoLateModel envLeaf X)
      (hfresh : DeclFresh X d)
      (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
        IndBlockFresh X block nP)
      (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hXeq : (envLeaf' = envLeaf ∧ X' = X) ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :
      LeafStep envLeaf X envLeaf' X'
  | ownedIdemp {envLeaf envLeaf' X : Env md}
      {fuel : Nat} {pre : Bool} {ev : Evidences md}
      {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {d : Declaration md} {added : List (ConstantInfo md)}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : NatOpGuardInv envLeaf)
      (hprim : PrimEnableValidND ctx.prim envLeaf)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
      (hcoh : CoherentAdded envLeaf X added) :
      LeafStep envLeaf X envLeaf' X

/-- A multi-step execution trace of a single leaf starting from `(envLeaf₀, X₀)` and ending at
`(envLeaf', X')`. -/
inductive LeafScheduleFrom (envLeaf₀ X₀ : Env md) : Env md → Env md → Prop where
  | refl : LeafScheduleFrom envLeaf₀ X₀ envLeaf₀ X₀
  | step {env₁ X₁ env₂ X₂ : Env md} :
      LeafScheduleFrom envLeaf₀ X₀ env₁ X₁ →
      LeafStep env₁ X₁ env₂ X₂ →
      LeafScheduleFrom envLeaf₀ X₀ env₂ X₂

theorem LeafScheduleFrom.trans {e0 X0 e1 X1 e2 X2 : Env md}
    (h1 : LeafScheduleFrom e0 X0 e1 X1) (h2 : LeafScheduleFrom e1 X1 e2 X2) :
    LeafScheduleFrom e0 X0 e2 X2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact .step ih hs

/-- Single-leaf step preserves `EnvExt X X'`, `EnvModelTU V .verified X'`,
`NoProjFnNames X'`, and `EnvExtCoherent envLeaf' X'` (parameterized by `hU`). -/
theorem leafStep_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepSound (md := md) V .verified)
    {envLeaf envLeaf' X X' : Env md}
    (hstep : LeafStep envLeaf X envLeaf' X')
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X)
    (hx : EnvExtCoherent envLeaf X) :
    EnvExt X X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent envLeaf' X' := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv hx hcoh
    exact ⟨EnvExt.refl X, hM, hnpf, hx'⟩
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
    have hcompat : TwinEnvCompat envLeaf X :=
      twinEnvCompat_of_leaf_invariants hwf hrc hnlm
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hnpf₁, hrel₁⟩ :=
      partition_owned_step_envModelT_of hU hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
        hx hcompat hfresh hfreshInd hfreshPt hnpf hM
    have hEqX : X' = X₁ := by
      rcases hXeq with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
      · rcases hrel₁ with ⟨_, rfl⟩ | ⟨a2, h2, rfl⟩
        · rfl
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h2)
          simp only [List.length_append] at hl
          have hnil : a2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
      · rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
        · have hl := congrArg (fun e : Env md => e.consts.length) (heL.symm.trans h1)
          simp only [List.length_append] at hl
          have hnil : a1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
        · have hc : a1 ++ envLeaf.consts = a2 ++ envLeaf.consts :=
            congrArg Env.consts (h1.symm.trans h2)
          have ha : a1 = a2 := list_append_cancel_right hc
          subst ha; rfl
    subst hEqX
    exact ⟨hXX₁, hM₁, hnpf₁, hx₁⟩
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
    obtain ⟨_, _, _, _, _, _, _, hx', hM'⟩ :=
      partition_owned_idemp_step_envModelT hinv hwfT hag hnla hcaps hwf hrc hnop hprim
        hcheck hx hadded hcoh hM
    exact ⟨EnvExt.refl X, hM', hnpf, hx'⟩

/-- Multi-step single-leaf schedule preserves `EnvExt X₀ X'`, `EnvModelTU V .verified X'`,
`NoProjFnNames X'`, and `EnvExtCoherent envLeaf' X'` (parameterized by `hU`). -/
theorem leafScheduleFrom_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepSound (md := md) V .verified)
    {envLeaf₀ envLeaf' X₀ X' : Env md}
    (hsched : LeafScheduleFrom envLeaf₀ X₀ envLeaf' X')
    (hM : EnvModelTU V .verified X₀) (hnpf : NoProjFnNames X₀)
    (hx : EnvExtCoherent envLeaf₀ X₀) :
    EnvExt X₀ X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent envLeaf' X' := by
  induction hsched with
  | refl => exact ⟨EnvExt.refl X₀, hM, hnpf, hx⟩
  | step _ hstep ih =>
    obtain ⟨hExt1, hM1, hnpf1, hx1⟩ := ih
    obtain ⟨hExt2, hM2, hnpf2, hx2⟩ := leafStep_envModelTU_of hU hstep hM1 hnpf1 hx1
    exact ⟨hExt1.trans hExt2, hM2, hnpf2, hx2⟩

/-- Single-leaf step preserves `EnvExt X X'`, `EnvModelTU V .verified X'`,
`NoProjFnNames X'`, and `EnvExtCoherent envLeaf' X'`. -/
theorem leafStep_envModelTU {V : Type w} [SetTheory V]
    {envLeaf envLeaf' X X' : Env md}
    (hstep : LeafStep envLeaf X envLeaf' X')
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X)
    (hx : EnvExtCoherent envLeaf X) :
    EnvExt X X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent envLeaf' X' :=
  leafStep_envModelTU_of (uniformStepSound V .verified) hstep hM hnpf hx

/-- Multi-step single-leaf schedule preserves `EnvExt X₀ X'`, `EnvModelTU V .verified X'`,
`NoProjFnNames X'`, and `EnvExtCoherent envLeaf' X'`. -/
theorem leafScheduleFrom_envModelTU {V : Type w} [SetTheory V]
    {envLeaf₀ envLeaf' X₀ X' : Env md}
    (hsched : LeafScheduleFrom envLeaf₀ X₀ envLeaf' X')
    (hM : EnvModelTU V .verified X₀) (hnpf : NoProjFnNames X₀)
    (hx : EnvExtCoherent envLeaf₀ X₀) :
    EnvExt X₀ X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent envLeaf' X' :=
  leafScheduleFrom_envModelTU_of (uniformStepSound V .verified) hsched hM hnpf hx

/-- Embed a single-leaf step at slot `k : Fin n` into a multi-leaf `PartitionStep n`. -/
theorem LeafStep.toPartitionStep {n : Nat} (k : Fin n)
    {leafEnvs : Fin n → Env md} {envLeaf' X X' : Env md}
    (hstep : LeafStep (leafEnvs k) X envLeaf' X') :
    PartitionStep n leafEnvs X (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv hcoh =>
    exact .assumed k hinv hag hcaps hrc hadv hcoh
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
    exact .owned k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
    exact .ownedIdemp k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh

/-- Lift any single-leaf schedule `LeafScheduleFrom (leafEnvs k) X envLeaf' X'` at slot `k`
directly onto an existing `PartitionSchedule n leafEnvs X`, updating only slot `k` and
advancing `X` to `X'`. -/
theorem LeafScheduleFrom.liftToPartition {n : Nat} (k : Fin n)
    {leafEnvs : Fin n → Env md} {X envLeaf' X' : Env md}
    (hpart : PartitionSchedule n leafEnvs X)
    (hleaf : LeafScheduleFrom (leafEnvs k) X envLeaf' X') :
    PartitionSchedule n (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  induction hleaf with
  | refl =>
    have hfun : (fun j => if j = k then leafEnvs k else leafEnvs j) = leafEnvs := by
      funext j
      by_cases hjk : j = k
      · rw [if_pos hjk, hjk]
      · rw [if_neg hjk]
    rw [hfun]
    exact hpart
  | @step e1 X1 e2 X2 _ hstep ih =>
    have hstepAt : LeafStep ((fun j => if j = k then e1 else leafEnvs j) k) X1 e2 X2 := by
      simpa only [↓reduceIte] using hstep
    have hnext := PartitionSchedule.step ih (hstepAt.toPartitionStep k)
    have hfun : (fun j => if j = k then e2 else if j = k then e1 else leafEnvs j) =
        (fun j => if j = k then e2 else leafEnvs j) := by
      funext j
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    rw [hfun] at hnext
    exact hnext

/-! ## Part 7: Declaration Kept-In Extraction & Leaf-Schedule Monotonicity -/

/-- Annotation preserves bare `.const n us` expressions identically. -/
theorem annot_const_eq {d : Nat} {n : Key md} {us : List Level} {e' : Expr md}
    (h : Rules.Annot d (.const n us) e') : e' = .const n us := by
  cases h
  rfl

/-- Every lookup in `env` transfers across `EnvExtCoherent env X` to a coherent entry `cX`
in `X` with identical `toConstantVal` (name, level parameters, and annotated type). -/
theorem EnvExtCoherent.find?_coherent {env X : Env md} (hx : EnvExtCoherent env X)
    {k : Key md} {c : ConstantInfo md} (hf : env.find? k = some c) :
    ∃ cX, X.find? k = some cX ∧ ConstCoherent c cX ∧ cX.toConstantVal = c.toConstantVal := by
  obtain ⟨cX, hcX, hcc⟩ := hx.find hf
  exact ⟨cX, hcX, hcc, (k5_coherent_toConstantVal_eq hcc).symm⟩

/-- Every lookup in `env` transfers across `EnvExtThmBlind env X` to a coherent entry `cX`
in `X` with identical `toConstantVal` (name, level parameters, and annotated type). -/
theorem EnvExtThmBlind.find?_coherent {env X : Env md} (hx : EnvExtThmBlind env X)
    {k : Key md} {c : ConstantInfo md} (hf : env.find? k = some c) :
    ∃ cX, X.find? k = some cX ∧ ConstCoherent c cX ∧ cX.toConstantVal = c.toConstantVal :=
  (EnvExtCoherent.of_envExtThmBlind hx).find?_coherent hf

/-- Every `LeafStep` is lookup-monotone on the leaf environment (`envLeaf → envLeaf'`). -/
theorem LeafStep.find?_mono {envLeaf envLeaf' X X' : Env md}
    (hstep : LeafStep envLeaf X envLeaf' X') {k : Key md} {c : ConstantInfo md}
    (hf : envLeaf.find? k = some c) : envLeaf'.find? k = some c := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv _ =>
    obtain ⟨_, _, _, _, _, henv', _⟩ := advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
    rw [henv']
    exact installIdempSpec_find_old hf
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hres⟩ :=
      checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
    rcases hres with rfl | hrun
    · exact hf
    · exact (declRunJ_envExt_uniform hrun).find hf
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hres⟩ :=
      checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
    rcases hres with rfl | hrun
    · exact hf
    · exact (declRunJ_envExt_uniform hrun).find hf

/-- Multi-step `LeafScheduleFrom` is lookup-monotone on the leaf environment. -/
theorem LeafScheduleFrom.find?_mono {envLeaf₀ envLeaf' X₀ X' : Env md}
    (hsched : LeafScheduleFrom envLeaf₀ X₀ envLeaf' X') {k : Key md} {c : ConstantInfo md}
    (hf : envLeaf₀.find? k = some c) : envLeaf'.find? k = some c := by
  induction hsched with
  | refl => exact hf
  | step _ hstep ih => exact hstep.find?_mono ih

private theorem env_cons_ne_self {env : Env md} (ci : ConstantInfo md) :
    (⟨ci :: env.consts⟩ : Env md) ≠ env := by
  intro h
  have hl := congrArg (fun e : Env md => e.consts.length) h
  simp only [List.length_cons] at hl
  omega

private theorem checkConstantValFinal_name_lps {fuel : Nat} {pre : Bool}
    {ctx : FinalEnv md} {limit : Nat} {cv cv' : ConstantVal md}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams := by
  unfold checkConstantValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 cv.type with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok type' =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 type' with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok stype =>
      simp only [hi] at h
      cases hs : ensureSortFinal fuel ctx 0 stype with
      | error _ => simp only [hs] at h; exact nomatch h
      | ok _ =>
        simp only [hs] at h
        obtain rfl := SilentM.ok.inj h
        exact ⟨rfl, rfl⟩

private theorem checkDefnValFinal_env_cons {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value jv : Expr md} {hint : ReducibilityHint}
    (h : checkDefnValFinal fuel pre ctx limit env cv value hint = .ok (ctx', limit', env', jv)) :
    env' = ⟨.defnInfo cv jv hint :: env.consts⟩ := by
  unfold checkDefnValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 value with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok jv0 =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok vtype =>
      simp only [hi] at h
      cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok ok =>
        simp only [hd] at h
        cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.defnInfo cv jv0 hint) with
          | none => simp only [hsl] at h; exact nomatch h
          | some lim' =>
            simp only [hsl] at h
            have ht := SilentM.ok.inj h
            have he := congrArg (fun p => p.2.2.1) ht
            have hj := congrArg (fun p => p.2.2.2) ht
            subst hj
            exact he.symm

private theorem checkThmValFinal_env_cons {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
    (h : checkThmValFinal fuel pre ctx limit env cv value = .ok (ctx', limit', env')) :
    ∃ jv, env' = ⟨.thmInfo cv jv :: env.consts⟩ := by
  unfold checkThmValFinal at h
  cases hi1 : inferFinal fuel ctx 0 cv.type with
  | error _ => simp only [hi1] at h; exact nomatch h
  | ok stype =>
    simp only [hi1] at h
    cases hs : ensureSortFinal fuel ctx 0 stype with
    | error _ => simp only [hs] at h; exact nomatch h
    | ok u =>
      simp only [hs] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases ha : annotateFinal fuel ctx pre 0 value with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok jv0 =>
        simp only [ha] at h
        split at h; · exact nomatch h
        cases hi2 : inferFinal fuel ctx 0 jv0 with
        | error _ => simp only [hi2] at h; exact nomatch h
        | ok vtype =>
          simp only [hi2] at h
          cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
          | error _ => simp only [hd] at h; exact nomatch h
          | ok ok =>
            simp only [hd] at h
            cases ok with
            | false => exact nomatch h
            | true =>
              dsimp only at h
              cases hsl : slotAdvance? ctx.trie limit (.thmInfo cv jv0) with
              | none => simp only [hsl] at h; exact nomatch h
              | some lim' =>
                simp only [hsl] at h
                have ht := SilentM.ok.inj h
                have he := congrArg (fun p => p.2.2) ht
                exact ⟨jv0, he.symm⟩

private theorem checkOpaqueValFinal_env_cons {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
    (h : checkOpaqueValFinal fuel pre ctx limit env cv value = .ok (ctx', limit', env')) :
    env' = ⟨.axiomInfo cv :: env.consts⟩ := by
  unfold checkOpaqueValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 value with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok jv0 =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok vtype =>
      simp only [hi] at h
      cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok ok =>
        simp only [hd] at h
        cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cv) with
          | none => simp only [hsl] at h; exact nomatch h
          | some lim' =>
            simp only [hsl] at h
            have ht := SilentM.ok.inj h
            have he := congrArg (fun p => p.2.2) ht
            exact he.symm

private theorem checkDeclTrieFinal_ne_env_of_defn {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.defnDecl cv value hint) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.defnDecl cv value hint) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · rw [if_pos hct] at h; exact nomatch h
  · rw [if_neg hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      cases hdv : checkDefnValFinal fuel pre ctx limit env cv' value hint with
      | error _ => simp only [hdv] at h; exact nomatch h
      | ok res2 =>
        obtain ⟨ctx2, limit2, env2, val2⟩ := res2
        simp only [hdv] at h
        have hcons := checkDefnValFinal_env_cons hdv
        have htail : ∀ (natOk : SilentM md Unit),
            ((match natOk with
              | SilentM.error _ => SilentM.error ()
              | SilentM.ok _ =>
                if keyListContainsFO natDivModNames cv'.name then
                  match checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
                  | SilentM.ok _ => SilentM.ok (ctx2, limit2, env2)
                  | SilentM.error _ => SilentM.error ()
                else SilentM.ok (ctx2, limit2, env2)) : SilentM md (FinalEnv md × Nat × Env md)) =
              SilentM.ok (ctx', limit', env') →
            env' = env2 := by
          intro natOk hno
          cases natOk with
          | error _ => exact nomatch hno
          | ok _ =>
            dsimp only at hno
            by_cases hdm : keyListContainsFO natDivModNames cv'.name = true
            · rw [if_pos hdm] at hno
              cases hdmc : checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
              | error _ => simp only [hdmc] at hno; exact nomatch hno
              | ok _ =>
                simp only [hdmc] at hno
                exact (congrArg (fun p => p.2.2) (SilentM.ok.inj hno)).symm
            · rw [if_neg hdm] at hno
              exact (congrArg (fun p => p.2.2) (SilentM.ok.inj hno)).symm
        have heq := htail _ h
        rw [heq, hcons]
        exact env_cons_ne_self _

private theorem checkDeclTrieFinal_ne_env_of_thm {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.thmDecl cv value) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.thmDecl cv value) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · rw [if_pos hct] at h; exact nomatch h
  · rw [if_neg hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      obtain ⟨jv, hcons⟩ := checkThmValFinal_env_cons h
      rw [hcons]
      exact env_cons_ne_self _

private theorem checkDeclTrieFinal_ne_env_of_opaque {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md} {value : Expr md}
    (hnotTrust : keyIsCompilerTrustOpaqueFO cv.name = false)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.opaqueDecl cv value) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.opaqueDecl cv value) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustAxiomFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · rw [if_pos hct] at h; exact nomatch h
  · rw [if_neg hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      have hcons := checkOpaqueValFinal_env_cons h
      rw [hcons]
      exact env_cons_ne_self _

private theorem checkDeclTrieFinal_ne_env_of_axiom {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' : Env md}
    {cv : ConstantVal md}
    (hnotTrust : keyIsCompilerTrustAxiomFO cv.name = false)
    (hnotQuot : cv.name ≠ quotSoundName)
    (hnotSorry : cv.name ≠ sorryAxName)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.axiomDecl cv) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  by_cases hanc : declAnchorOkFO (.axiomDecl cv) = true
  case neg => simp [hanc] at h
  simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hqF : keyEqFO cv.name quotSoundName = false := by
    rw [keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotQuot
  simp only [hqF, hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hco : keyIsCompilerTrustOpaqueFO cv.name = true
  · rw [if_pos hco] at h; exact nomatch h
  · rw [if_neg hco] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cvA =>
      simp only [hcv] at h
      have hnm : cvA.name = cv.name := (checkConstantValFinal_name_lps hcv).1
      by_cases hstd : stdAxiomOkIdx ctx.trie limit cvA = true
      · rw [if_pos hstd] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have he := congrArg (fun p => p.2.2) ht
          dsimp only at he
          rw [← he]
          exact env_cons_ne_self _
      · rw [if_neg hstd] at h
        by_cases hpc : (keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName) = true
        · rw [if_pos hpc] at h; exact nomatch h
        · rw [if_neg hpc] at h
          have hsF : keyEqFO cvA.name sorryAxName = false := by
            rw [hnm, keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotSorry
          simp only [hsF, Bool.false_eq_true, ↓reduceIte] at h
          exact nomatch h

/-- **Declaration kept-in extraction for `.defnDecl`**: an accepted `checkDeclTrieFinal` step
on `.defnDecl cv value hint` always installs `.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint`
at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_defn
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.defnDecl cv value hint) =
      .ok (ctx', limit', env')) :
    ∃ type' value',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint :: env.consts⟩ ∧
      env'.find? cv.name = some (.defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_defn hcheck)
  · obtain ⟨type', value', hcv, _, henv', _, _⟩ := hrun
    refine ⟨type', value', hcv.2.2.2.2.2.2.1, henv', ?_⟩
    rw [henv', Env.find?_cons]
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]

/-- **Declaration kept-in extraction for `.thmDecl`**: an accepted `checkDeclTrieFinal` step
on `.thmDecl cv value` always installs `.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'`
at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_thm
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md} {value : Expr md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.thmDecl cv value) =
      .ok (ctx', limit', env')) :
    ∃ type' value',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value' :: env.consts⟩ ∧
      env'.find? cv.name = some (.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value') := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_thm hcheck)
  · obtain ⟨type', value', hcv, _, _, henv'⟩ := hrun
    refine ⟨type', rulesJND.thmValue value value', hcv.2.2.2.2.2.2.1, henv', ?_⟩
    rw [henv', Env.find?_cons]
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]

/-- **Declaration kept-in extraction for non-compiler-trust `.opaqueDecl`**: installs
`.axiomInfo ⟨cv.name, cv.levelParams, type'⟩` at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_opaque
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md} {value : Expr md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (hnotTrust : keyIsCompilerTrustOpaqueFO cv.name = false)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.opaqueDecl cv value) =
      .ok (ctx', limit', env')) :
    ∃ type',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩ ∧
      env'.find? cv.name = some (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_opaque hnotTrust hcheck)
  · obtain ⟨type', _, hcv, _, henv'⟩ := hrun
    refine ⟨type', hcv.2.2.2.2.2.2.1, henv', ?_⟩
    rw [henv', Env.find?_cons]
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]

/-- **Declaration kept-in extraction for non-special `.axiomDecl`**: installs
`.axiomInfo ⟨cv.name, cv.levelParams, type'⟩` at `cv.name` with `Rules.Annot 0 cv.type type'`. -/
theorem checkDeclTrieFinal_stores_axiom
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env env' : Env md} {cv : ConstantVal md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValidND ctx.prim env)
    (hnotTrust : keyIsCompilerTrustAxiomFO cv.name = false)
    (hnotQuot : cv.name ≠ quotSoundName)
    (hnotSorry : cv.name ≠ sorryAxName)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.axiomDecl cv) =
      .ok (ctx', limit', env')) :
    ∃ type',
      Rules.Annot 0 cv.type type' ∧
      env' = ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩ ∧
      env'.find? cv.name = some (.axiomInfo ⟨cv.name, cv.levelParams, type'⟩) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with heq | hrun
  · exact absurd heq (checkDeclTrieFinal_ne_env_of_axiom hnotTrust hnotQuot hnotSorry hcheck)
  · rcases hrun with ⟨hq, _⟩ | ⟨type', hcv, hbr⟩
    · exact absurd hq hnotQuot
    · rcases hbr with ⟨_, henv'⟩ | ⟨_, _, _, hsor, _⟩
      · refine ⟨type', hcv.2.2.2.2.2.2.1, henv', ?_⟩
        rw [henv', Env.find?_cons]
        simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]
      · exact absurd hsor hnotSorry

/-! ## Part 8: Finding 44 Non-`Prop` Projection-Guard Coherence Witnesses & Controls -/

section Finding44Controls

def f44ProdKey : Key .source := .id (.str .anonymous "Prod")
def f44ProdMkKey : Key .source := .id (.str (.str .anonymous "Prod") "mk")

/-- `Prod.{u, v}`-shaped non-`Prop` structure projection table as installed by the owning leaf
(`NativeFast.checkNativeTableFast` / `structProjGuardsFO`, carrying `[.succ (.param 0), .succ (.param 1)]`). -/
def f44ProdTblOwned : ProjTable .source :=
  { structName := f44ProdKey
    levelParams := [0, 1]
    numParams := 2
    ctor := f44ProdMkKey
    numFields := 2
    structSort := .succ (.max (.param 0) (.param 1))
    bodies := #[.bvar 2, .bvar 1]
    guards := [.succ (.param 0), .succ (.param 1)]
    off := 1 }

/-- Same `Prod.{u, v}` projection table as constructed by an assuming leaf (`ClaimVerify.lean`),
carrying elided `[.zero, .zero]` guards because `structSort.evalOne = 2 ≠ 0`. -/
def f44ProdTblAssumed : ProjTable .source :=
  { f44ProdTblOwned with guards := [.zero, .zero] }

/-- `Prod.{u, v}` inductive header constant. -/
def f44ProdIndCi : ConstantInfo .source :=
  .indInfo ⟨f44ProdKey, [0, 1],
    .forallE (.sort (.succ (.param 0)))
      (.forallE (.sort (.succ (.param 1)))
        (.sort (.succ (.max (.param 0) (.param 1)))) .leanNever)
      .leanNever⟩ {}

/-- **Positive witness (Finding 44 Gap 1)**: a non-`Prop` `Prod`-shaped structure with elided
`[.zero, .zero]` assumed guards is `ConstCoherent` with the owning leaf's full-guard table. -/
theorem posControl_prod_nonProp_constCoherent :
    ConstCoherent (.projInfo f44ProdTblAssumed) (.projInfo f44ProdTblOwned) := by
  exact k2c_projInfo_nonProp_guards_coherent f44ProdTblOwned
    [.zero, .zero] [.succ (.param 0), .succ (.param 1)] (by decide)

/-- **Positive witness (Finding 44 Gap 1)**: `CoherentAssumed` holds for a batch containing the
`Prod`-shaped `.indInfo` + `.projInfo` with `[.zero, .zero]` guards against an owning `X`
carrying `[.succ (.param 0), .succ (.param 1)]` guards. -/
theorem posControl_prod_nonProp_coherentAssumed :
    CoherentAssumed Env.empty
      (⟨[.projInfo f44ProdTblOwned, f44ProdIndCi]⟩ : Env .source)
      [f44ProdIndCi, .projInfo f44ProdTblAssumed] := by
  refine ⟨?_, ?_, fun _ _ _ _ _ h => nomatch h⟩
  · intro ci hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · refine ⟨f44ProdIndCi, ?_, ConstCoherent.refl _⟩
      rfl
    · refine ⟨.projInfo f44ProdTblOwned, ?_, posControl_prod_nonProp_constCoherent⟩
      rfl
  · intro ci hmem cv caps hci
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · dsimp only [f44ProdIndCi] at hci
      cases hci
      have hfindL : (installIdempSpec Env.empty [f44ProdIndCi, .projInfo f44ProdTblAssumed]).find?
          (projTableName f44ProdKey) = some (.projInfo f44ProdTblAssumed) := rfl
      have hfind2 : (⟨[.projInfo f44ProdTblOwned, f44ProdIndCi]⟩ : Env .source).find?
          (projTableName f44ProdKey) = some (.projInfo f44ProdTblOwned) := rfl
      rw [hfindL, hfind2]
      exact congrArg some posControl_prod_nonProp_constCoherent
    · exact nomatch hci

/-- **Negative control (Finding 44 Gap 1 soundness)**: on a `Prop` structure (`structSort = .zero`),
`ConstCoherent` STILL requires verbatim `guards` equality — elided `[.zero, .zero]` guards are
NOT coherent with non-zero field-sort guards `[.succ .zero, .zero]`. -/
def f44PropTblOwned : ProjTable .source :=
  { f44ProdTblOwned with
    structSort := .zero
    guards := [.succ .zero, .zero] }

def f44PropTblForged : ProjTable .source :=
  { f44PropTblOwned with guards := [.zero, .zero] }

theorem negControl_prop_guards_not_constCoherent :
    ¬ ConstCoherent (.projInfo f44PropTblForged) (.projInfo f44PropTblOwned) := by
  intro h
  unfold ConstCoherent ConstantInfo.canonCoherent ProjTable.canonNonPropGuards at h
  have hg := congrArg (fun ci => match ci with | .projInfo t => t.guards | _ => []) h
  exact nomatch hg

theorem posControl_f44_prod_evalOne_nonzero :
    f44ProdTblAssumed.structSort.evalOne ≠ 0 := by decide

theorem posControl_f44_prod_canonGuards_eq :
    f44ProdTblAssumed.canonNonPropGuards.guards = f44ProdTblOwned.canonNonPropGuards.guards := rfl

theorem negControl_f44_prop_canonGuards_ne :
    f44PropTblForged.canonNonPropGuards.guards ≠ f44PropTblOwned.canonNonPropGuards.guards := by decide

end Finding44Controls

end Ix.Kernel

/-- info: 'Ix.Kernel.posControl_prod_nonProp_constCoherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.posControl_prod_nonProp_constCoherent

/-- info: 'Ix.Kernel.posControl_prod_nonProp_coherentAssumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.posControl_prod_nonProp_coherentAssumed

/-- info: 'Ix.Kernel.negControl_prop_guards_not_constCoherent' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.negControl_prop_guards_not_constCoherent
