module

public import IxCK.Kernel.Verify.CoreFastThmBlind
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Model.StoreCompanions
public import IxCK.Kernel.Model.Capstone
public import IxCK.Kernel.Model.Iota
public import IxCK.Kernel.Verify.Rename.Frame
public import IxCK.Kernel.Verify.Rename.Model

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
    .cons hg (hH.annot ha) (hH.infer hi) (hH.defeq hd) (rest.mapJ)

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
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨hH.defeq h1, h2.mapJ⟩

theorem TypedListJ.mapJ {env : Env md} {d : Nat} :
    ∀ {as bs : List (Expr md)}, TypedListJ J₁ env d as bs → TypedListJ J₂ env d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨ty, hi, hd⟩, h2⟩ => ⟨⟨ty, hH.infer hi, hH.defeq hd⟩, h2.mapJ⟩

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

/-! ## Part 2: Symmetric `EnvThmEquiv` congruence and `K1` theorem-value-blind weakening -/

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

theorem EnvThmEquiv.natLitSupported_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂) :
    natLitSupported env₁ = natLitSupported env₂ := by
  rw [← natLitSupported_eraseThmVals env₁, ← natLitSupported_eraseThmVals env₂]
  unfold natLitSupported
  rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, Env.find?_eraseThmVals,
    Env.find?_eraseThmVals, Env.find?_eraseThmVals, Env.find?_eraseThmVals,
    heq natName, heq natZeroName, heq natSuccName]

theorem EnvThmEquiv.natOpGuard_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂) (c : Key md) :
    natOpGuard env₁ c = natOpGuard env₂ c := by
  rw [← natOpGuard_eraseThmVals env₁, ← natOpGuard_eraseThmVals env₂]
  unfold natOpGuard
  have hnl : natLitSupported env₁.eraseThmVals = natLitSupported env₂.eraseThmVals := by
    rw [natLitSupported_eraseThmVals, natLitSupported_eraseThmVals, heq.natLitSupported_eq]
  rw [hnl]
  have hall : (natOpDeps c).all (fun n => match env₁.eraseThmVals.find? n with
        | some (.defnInfo cv _ _) => cv.levelParams.isEmpty | _ => false) =
      (natOpDeps c).all (fun n => match env₂.eraseThmVals.find? n with
        | some (.defnInfo cv _ _) => cv.levelParams.isEmpty | _ => false) := by
    apply list_all_congr_pc
    intro n _
    rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, heq n]
  rw [hall, Env.find?_eraseThmVals, Env.find?_eraseThmVals,
    Env.find?_eraseThmVals, Env.find?_eraseThmVals, heq boolTrueName, heq boolFalseName]

theorem EnvThmEquiv.natOpCod_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (c : Key md) (e : Expr md) : natOpCod env₁ c e = natOpCod env₂ c e := by
  unfold natOpCod
  have hb : (match env₁.find? boolName with
      | some ci => ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == .sort (.succ .zero)
      | none => false) =
    (match env₂.find? boolName with
      | some ci => ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == .sort (.succ .zero)
      | none => false) := by
    have hk := heq boolName
    cases h1 : env₁.find? boolName with
    | none =>
      rw [h1] at hk
      cases h2 : env₂.find? boolName with
      | none => rfl
      | some _ => rw [h2] at hk; exact nomatch hk
    | some c₁ =>
      rw [h1] at hk
      cases h2 : env₂.find? boolName with
      | none => rw [h2] at hk; exact nomatch hk
      | some c₂ =>
        rw [h2] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        have hcv : c₁.toConstantVal = c₂.toConstantVal := by
          rw [← ConstantInfo.eraseThmVal_toConstantVal c₁, hk, ConstantInfo.eraseThmVal_toConstantVal]
        rw [hcv]
  rw [hb]

theorem EnvThmEquiv.natOpTyPinned_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (c : Key md) (ty : Expr md) : natOpTyPinned env₁ c ty = natOpTyPinned env₂ c ty := by
  unfold natOpTyPinned
  split
  · cases ty with
    | forallE _ body _ => rw [heq.natOpCod_eq]
    | _ => rfl
  · cases ty with
    | forallE _ inner _ =>
      cases inner with
      | forallE _ body _ => rw [heq.natOpCod_eq]
      | _ => rfl
    | _ => rfl

theorem EnvThmEquiv.natOpStoredOk_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (n : Key md) : natOpStoredOk env₁ n = natOpStoredOk env₂ n := by
  unfold natOpStoredOk
  have hk := heq n
  cases h1 : env₁.find? n with
  | none =>
    rw [h1] at hk
    cases h2 : env₂.find? n with
    | none => rfl
    | some _ => rw [h2] at hk; exact nomatch hk
  | some c₁ =>
    rw [h1] at hk
    cases h2 : env₂.find? n with
    | none => rw [h2] at hk; exact nomatch hk
    | some c₂ =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rcases ConstantInfo.eraseThmVal_eq_iff.mp hk with ⟨_, _, _, rfl, rfl⟩ | rfl
      · rfl
      · cases c₁ with
        | defnInfo cv _ _ => rw [heq.natOpTyPinned_eq]
        | _ => rfl

theorem EnvThmEquiv.divModEnvGuard_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (c : Key md) : divModEnvGuard env₁ c = divModEnvGuard env₂ c := by
  unfold divModEnvGuard
  rw [heq.natOpGuard_eq c]
  have hall : (natOpDeps c).all (natOpStoredOk env₁) = (natOpDeps c).all (natOpStoredOk env₂) :=
    list_all_congr_pc fun n _ => heq.natOpStoredOk_eq n
  have heqA : (env₁.find? eqName == some eqA) = (env₂.find? eqName == some eqA) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact heq.find?_nonThm_iff (fun _ _ e => nomatch e)
  have hbt : ∀ k, (match env₁.find? k with
        | some ci => ci.toConstantVal.type == .const boolName [] | none => false) =
      (match env₂.find? k with
        | some ci => ci.toConstantVal.type == .const boolName [] | none => false) := by
    intro k
    have hk := heq k
    cases h1 : env₁.find? k with
    | none =>
      rw [h1] at hk
      cases h2 : env₂.find? k with
      | none => rfl
      | some _ => rw [h2] at hk; exact nomatch hk
    | some c₁ =>
      rw [h1] at hk
      cases h2 : env₂.find? k with
      | none => rw [h2] at hk; exact nomatch hk
      | some c₂ =>
        rw [h2] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        have hcv : c₁.toConstantVal = c₂.toConstantVal := by
          rw [← ConstantInfo.eraseThmVal_toConstantVal c₁, hk, ConstantInfo.eraseThmVal_toConstantVal]
        rw [hcv]
  rw [hall, heqA, hbt boolTrueName, hbt boolFalseName]

theorem EnvThmEquiv.divModCertGuard_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (c : Key md) (annVal : Expr md) (hyps : List (Expr md)) (eqE proof : Expr md) :
    divModCertGuard env₁ c annVal hyps eqE proof = divModCertGuard env₂ c annVal hyps eqE proof := by
  unfold divModCertGuard
  have hall : (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env₁) =
      (hyps.map (Expr.substConst0 c annVal)).all (·.constsResolve env₂) :=
    list_all_congr_pc fun e _ => heq.constsResolve_eq e
  rw [heq.constsResolve_eq, hall, heq.constsResolve_eq]

theorem EnvThmEquiv.divModCertsGuard_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (proofs : List (Expr md)) (c : Key md) (annVal : Expr md) :
    divModCertsGuard proofs env₁ c annVal = divModCertsGuard proofs env₂ c annVal := by
  unfold divModCertsGuard
  exact list_all_congr_pc fun p _ => heq.divModCertGuard_eq c annVal p.1.1 p.1.2 p.2

theorem EnvThmEquiv.stdAxiomOk_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (cvA : ConstantVal md) : stdAxiomOk env₁ cvA = stdAxiomOk env₂ cvA := by
  have hpred : ∀ (k : Key md) {α : Type} (p : Option (ConstantInfo md) → α),
      (∀ cv v₁ v₂, p (some (.thmInfo cv v₁)) = p (some (.thmInfo cv v₂))) →
      p (env₁.find? k) = p (env₂.find? k) := by
    intro k α p hp
    have hk := heq k
    cases h1 : env₁.find? k with
    | none =>
      rw [h1] at hk
      cases h2 : env₂.find? k with
      | none => rfl
      | some _ => rw [h2] at hk; exact nomatch hk
    | some c₁ =>
      rw [h1] at hk
      cases h2 : env₂.find? k with
      | none => rw [h2] at hk; exact nomatch hk
      | some c₂ =>
        rw [h2] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        rcases ConstantInfo.eraseThmVal_eq_iff.mp hk with ⟨cv, v₁, v₂, rfl, rfl⟩ | rfl
        · exact hp cv v₁ v₂
        · rfl
  unfold stdAxiomOk
  have hEq : decide (env₁.find? eqName = some eqA) = decide (env₂.find? eqName = some eqA) :=
    hpred eqName (fun o => decide (o = some eqA)) (fun _ _ _ => rfl)
  have hIff : (match env₁.find? iffName with
      | some (.indInfo cvI _) => ConstantVal.matchesPin cvI iffA.toConstantVal | _ => false) =
    (match env₂.find? iffName with
      | some (.indInfo cvI _) => ConstantVal.matchesPin cvI iffA.toConstantVal | _ => false) :=
    hpred iffName _ (fun _ _ _ => rfl)
  have hIffI : (match env₁.find? iffIntroName with
      | some (.ctorInfo cvIi 2 2) => ConstantVal.matchesPin cvIi iffIntroA.toConstantVal | _ => false) =
    (match env₂.find? iffIntroName with
      | some (.ctorInfo cvIi 2 2) => ConstantVal.matchesPin cvIi iffIntroA.toConstantVal | _ => false) :=
    hpred iffIntroName _ (fun _ _ _ => rfl)
  have hIffR : (match env₁.find? iffRecName with
      | some (.recInfo cvIr 4 4 _) => ConstantVal.matchesPin cvIr iffRecA.toConstantVal | _ => false) =
    (match env₂.find? iffRecName with
      | some (.recInfo cvIr 4 4 _) => ConstantVal.matchesPin cvIr iffRecA.toConstantVal | _ => false) :=
    hpred iffRecName _ (fun _ _ _ => rfl)
  have hNe : (match env₁.find? nonemptyName with
      | some (.indInfo cvN _) => ConstantVal.matchesPin cvN nonemptyA.toConstantVal | _ => false) =
    (match env₂.find? nonemptyName with
      | some (.indInfo cvN _) => ConstantVal.matchesPin cvN nonemptyA.toConstantVal | _ => false) :=
    hpred nonemptyName _ (fun _ _ _ => rfl)
  have hNeI : (match env₁.find? nonemptyIntroName with
      | some (.ctorInfo cvNi 1 1) => ConstantVal.matchesPin cvNi nonemptyIntroA.toConstantVal | _ => false) =
    (match env₂.find? nonemptyIntroName with
      | some (.ctorInfo cvNi 1 1) => ConstantVal.matchesPin cvNi nonemptyIntroA.toConstantVal | _ => false) :=
    hpred nonemptyIntroName _ (fun _ _ _ => rfl)
  have hNeR : (match env₁.find? nonemptyRecName with
      | some (.recInfo cvNr 3 3 _) => ConstantVal.matchesPin cvNr nonemptyRecA.toConstantVal | _ => false) =
    (match env₂.find? nonemptyRecName with
      | some (.recInfo cvNr 3 3 _) => ConstantVal.matchesPin cvNr nonemptyRecA.toConstantVal | _ => false) :=
    hpred nonemptyRecName _ (fun _ _ _ => rfl)
  rw [hEq, hIff, hIffI, hIffR, hNe, hNeI, hNeR]

theorem EnvThmEquiv.nestedRuleShape_eq {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmEquiv env₁ env₂) (hS : EnvThmEquiv envS₁ envS₂)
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
      cases pr.2 with
      | forallE dom _ _ =>
        cases dom.getAppFn with
        | const _ _ => dsimp only; rw [hall]
        | _ => rfl
      | _ => rfl
  · rfl

theorem EnvThmEquiv.recRuleKOf_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (ctor : Key md) : recRuleKOf env₁.find? ctor = recRuleKOf env₂.find? ctor := by
  unfold recRuleKOf
  have hk := heq ctor
  cases h1 : env₁.find? ctor with
  | none =>
    rw [h1] at hk
    cases h2 : env₂.find? ctor with
    | none => rfl
    | some _ => rw [h2] at hk; exact nomatch hk
  | some c₁ =>
    rw [h1] at hk
    cases h2 : env₂.find? ctor with
    | none => rw [h2] at hk; exact nomatch hk
    | some c₂ =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rcases ConstantInfo.eraseThmVal_eq_iff.mp hk with ⟨_, _, _, rfl, rfl⟩ | rfl
      · rfl
      · cases c₁ with
        | ctorInfo cvj _ cnF =>
          cases (cvj.type.piResult).getAppFn with
          | const T _ =>
            have hT := heq T
            cases ht1 : env₁.find? T with
            | none =>
              rw [ht1] at hT
              cases ht2 : env₂.find? T with
              | none => rfl
              | some _ => rw [ht2] at hT; exact nomatch hT
            | some ci₁ =>
              rw [ht1] at hT
              cases ht2 : env₂.find? T with
              | none => rw [ht2] at hT; exact nomatch hT
              | some ci₂ =>
                rw [ht2] at hT
                simp only [Option.map_some, Option.some.injEq] at hT
                rcases ConstantInfo.eraseThmVal_eq_iff.mp hT with ⟨_, _, _, rfl, rfl⟩ | rfl <;> rfl
          | _ => rfl
        | _ => rfl

theorem EnvThmEquiv.recRuleEtaOf_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (recName ctor : Key md) :
    recRuleEtaOf env₁.find? recName ctor = recRuleEtaOf env₂.find? recName ctor := by
  unfold recRuleEtaOf
  have hk := heq ctor
  cases h1 : env₁.find? ctor with
  | none =>
    rw [h1] at hk
    cases h2 : env₂.find? ctor with
    | none => rfl
    | some _ => rw [h2] at hk; exact nomatch hk
  | some c₁ =>
    rw [h1] at hk
    cases h2 : env₂.find? ctor with
    | none => rw [h2] at hk; exact nomatch hk
    | some c₂ =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rcases ConstantInfo.eraseThmVal_eq_iff.mp hk with ⟨_, _, _, rfl, rfl⟩ | rfl
      · rfl
      · cases c₁ with
        | ctorInfo cvj _ _ =>
          cases (cvj.type.piResult).getAppFn with
          | const T _ =>
            have hT := heq T
            cases ht1 : env₁.find? T with
            | none =>
              rw [ht1] at hT
              cases ht2 : env₂.find? T with
              | none => rfl
              | some _ => rw [ht2] at hT; exact nomatch hT
            | some ci₁ =>
              rw [ht1] at hT
              cases ht2 : env₂.find? T with
              | none => rw [ht2] at hT; exact nomatch hT
              | some ci₂ =>
                rw [ht2] at hT
                simp only [Option.map_some, Option.some.injEq] at hT
                rcases ConstantInfo.eraseThmVal_eq_iff.mp hT with ⟨_, _, _, rfl, rfl⟩ | rfl <;> rfl
          | _ => rfl
        | _ => rfl

theorem EnvThmEquiv.recRuleBits_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (recName : Key md) (rl : RecRule md) :
    recRuleBits env₁.find? recName rl = recRuleBits env₂.find? recName rl := by
  unfold recRuleBits
  rw [heq.recRuleKOf_eq, heq.recRuleEtaOf_eq]

theorem EnvThmEquiv.sumRules_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      sumRules env₁.find? recName nP mI rP recTy cs rhss =
        sumRules env₂.find? recName nP mI rP recTy cs rhss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, rhs :: rhss => by
    unfold sumRules
    rw [heq.recRuleBits_eq, heq.sumRules_eq recName nP mI rP recTy cs rhss]

theorem EnvThmEquiv.nativeOpenedOk_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (cty : Expr md) (nF : Nat)
    (ks : List RecFieldKind) :
    nativeOpenedOk env₁ T lps nP nIdx cty nF ks =
      nativeOpenedOk env₂ T lps nP nIdx cty nF ks := by
  have hsh : ∀ e : Expr md, e.constsResolveShallow env₁ = e.constsResolveShallow env₂ :=
    fun e => heq.constsResolve_eq (eraseFvarTypes e)
  unfold nativeOpenedOk
  cases openPisAtFvars nP cty 0 with
  | none => rfl
  | some p1 =>
    cases openPisAtFvars nF p1.2 nP with
    | none => rfl
    | some p2 =>
      have h1 : (p2.2.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₁) =
          (p2.2.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₂) :=
        list_all_congr_pc fun e _ => hsh e
      have h2 : (List.range nF).all (fun i =>
            match p2.1[i]?, ks.getD i .ordinary with
            | some x, .ordinary => x.fvarTypeD.constsResolveShallow env₁
            | some x, .recursive =>
              x.fvarTypeD.getAppFn == Expr.const T (lps.map .param) &&
              x.fvarTypeD.getAppArgs.take nP == p1.1 &&
              x.fvarTypeD.getAppArgs.length == nP + nIdx &&
              (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₁) &&
              !(p2.1.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
              !p2.2.mentionsFvar (nP + i)
            | some x, .reflexive =>
              match openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
              | some (afvs, body) =>
                afvs.length != 0 &&
                afvs.all (fun a => a.fvarTypeD.constsResolveShallow env₁) &&
                body.getAppFn == Expr.const T (lps.map .param) &&
                body.getAppArgs.take nP == p1.1 &&
                body.getAppArgs.length == nP + nIdx &&
                (body.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₁) &&
                !(p2.1.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
                !p2.2.mentionsFvar (nP + i)
              | none => false
            | _, _ => false) =
          (List.range nF).all (fun i =>
            match p2.1[i]?, ks.getD i .ordinary with
            | some x, .ordinary => x.fvarTypeD.constsResolveShallow env₂
            | some x, .recursive =>
              x.fvarTypeD.getAppFn == Expr.const T (lps.map .param) &&
              x.fvarTypeD.getAppArgs.take nP == p1.1 &&
              x.fvarTypeD.getAppArgs.length == nP + nIdx &&
              (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₂) &&
              !(p2.1.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
              !p2.2.mentionsFvar (nP + i)
            | some x, .reflexive =>
              match openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
              | some (afvs, body) =>
                afvs.length != 0 &&
                afvs.all (fun a => a.fvarTypeD.constsResolveShallow env₂) &&
                body.getAppFn == Expr.const T (lps.map .param) &&
                body.getAppArgs.take nP == p1.1 &&
                body.getAppArgs.length == nP + nIdx &&
                (body.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₂) &&
                !(p2.1.drop (i + 1)).any (fun y => y.fvarTypeD.mentionsFvar (nP + i)) &&
                !p2.2.mentionsFvar (nP + i)
              | none => false
            | _, _ => false) := by
        apply list_all_congr_pc
        intro i _
        cases p2.1[i]? with
        | none => rfl
        | some x =>
          cases ks.getD i .ordinary with
          | ordinary => exact hsh _
          | recursive =>
            have hr : (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₁) =
                (x.fvarTypeD.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₂) :=
              list_all_congr_pc fun e _ => hsh e
            rw [hr]
          | reflexive =>
            cases openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
            | none => rfl
            | some q =>
              have ha : q.1.all (fun a => a.fvarTypeD.constsResolveShallow env₁) =
                  q.1.all (fun a => a.fvarTypeD.constsResolveShallow env₂) :=
                list_all_congr_pc fun a _ => hsh _
              have hb : (q.2.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₁) =
                  (q.2.getAppArgs.drop nP).all (fun e => e.constsResolveShallow env₂) :=
                list_all_congr_pc fun e _ => hsh e
              rw [ha, hb]
      rw [h1, h2]

theorem EnvThmEquiv.nativeFieldsOk_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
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
    | some ks => rw [heq.nativeOpenedOk_eq]

theorem EnvThmEquiv.checkNativeRules_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (rlps : List LevelParam) (T : Key md) (lps : List LevelParam)
    (elim : LevelParam) (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat)) (recC : Key md) (rlvls : List Level) :
    ∀ k j,
      checkNativeRules (m := CheckM md) env₁ rlps T lps elim large nP nIdx tty ctors recC rlvls k j =
      checkNativeRules (m := CheckM md) env₂ rlps T lps elim large nP nIdx tty ctors recC rlvls k j
  | 0, _ => rfl
  | k + 1, j => by
    unfold checkNativeRules
    cases structRecRhsR T lps elim large nP nIdx tty ctors recC rlvls j with
    | none => rfl
    | some rhs =>
      simp only [unwrapOr, pure, Bind.bind, Except.bind, heq.constsResolve_eq rhs,
        heq.checkNativeRules_eq rlps T lps elim large nP nIdx tty ctors recC rlvls k (j + 1)]

theorem EnvThmEquiv.consSumCtors_same {nP : Nat} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {env₁ env₂ : Env md},
      EnvThmEquiv env₁ env₂ →
      EnvThmEquiv (consSumCtors nP ctorsA env₁) (consSumCtors nP ctorsA env₂)
  | [], _, _, h => h
  | c :: _, _, _, h => by
    simp only [consSumCtors]
    exact EnvThmEquiv.consSumCtors_same (h.cons_same (.ctorInfo c.1 nP c.2))

theorem EnvThmEquiv.checkStructProjTable_eq {env₁ env₂ env₁' : Env md}
    (heq : EnvThmEquiv env₁ env₂)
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

theorem EnvThmEquiv.checkNativeTable_eq {env₁ env₂ env₁' : Env md}
    (heq : EnvThmEquiv env₁ env₂)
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
          by_cases h0 : (p.nIdx == 0) = true
          · rw [if_pos h0] at h ⊢
            obtain ⟨tbl, rfl, h2⟩ := heq.checkStructProjTable_eq h
            exact ⟨[.projInfo tbl], rfl, h2⟩
          · rw [if_neg h0] at h ⊢
            obtain rfl := Except.ok.inj h
            exact ⟨[], rfl, rfl⟩

theorem EnvThmEquiv.wrapperArity_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (w : Key md) : wrapperArity env₁.find? w = wrapperArity env₂.find? w := by
  unfold wrapperArity
  have hk := heq w
  cases h1 : env₁.find? w with
  | none =>
    rw [h1] at hk
    cases h2 : env₂.find? w with
    | none => rfl
    | some _ => rw [h2] at hk; exact nomatch hk
  | some c₁ =>
    rw [h1] at hk
    cases h2 : env₂.find? w with
    | none => rw [h2] at hk; exact nomatch hk
    | some c₂ =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rcases ConstantInfo.eraseThmVal_eq_iff.mp hk with ⟨_, _, _, rfl, rfl⟩ | rfl <;> rfl

theorem EnvThmEquiv.consumeWrapper_eq {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (t : Expr md) : consumeWrapper env₁.find? t = consumeWrapper env₂.find? t := by
  unfold consumeWrapper
  cases t.getAppFn with
  | const w _ =>
    cases t.getAppArgs with
    | nil => rfl
    | cons _ _ => simp only [heq.wrapperArity_eq]
  | _ => rfl

mutual

theorem WrapRel.of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂) :
    ∀ {g d : Expr md}, WrapRel env₁.find? g d → WrapRel env₂.find? g d
  | _, _, .bvar i => .bvar i
  | _, _, .fvar h => .fvar (WrapRel.of_thmEquiv heq h)
  | _, _, .sort h => .sort h
  | _, _, .const h => .const h
  | _, _, .lit l => .lit l
  | _, _, .app hf ha => .app (WrapRel.of_thmEquiv heq hf) (WrapRel.of_thmEquiv heq ha)
  | _, _, .lam hpw ht hb => .lam hpw (WrapDom.of_thmEquiv heq ht) (WrapRel.of_thmEquiv heq hb)
  | _, _, .forallE hpw ht hb => .forallE hpw (WrapDom.of_thmEquiv heq ht) (WrapRel.of_thmEquiv heq hb)
  | _, _, .letE ht hv hb =>
    .letE (WrapRel.of_thmEquiv heq ht) (WrapRel.of_thmEquiv heq hv) (WrapRel.of_thmEquiv heq hb)
  | _, _, .proj h => .proj (WrapRel.of_thmEquiv heq h)
  | _, _, .zeta h => .zeta (WrapRel.of_thmEquiv heq h)

theorem WrapDom.of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂) :
    ∀ {t t' : Expr md}, WrapDom env₁.find? t t' → WrapDom env₂.find? t t'
  | _, _, .keep h => .keep (WrapRel.of_thmEquiv heq h)
  | _, _, .consume hc hr =>
    .consume (by rw [← heq.consumeWrapper_eq]; exact hc) (WrapDom.of_thmEquiv heq hr)

end

theorem ConsumeStar.of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {t c : Expr md} (h : ConsumeStar env₁.find? t c) : ConsumeStar env₂.find? t c := by
  induction h with
  | refl t => exact .refl t
  | step hc _ ih => exact .step (by rw [← heq.consumeWrapper_eq]; exact hc) ih

theorem SymWrapT.of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {a b : Expr md} (h : SymWrapT env₁.find? a b) : SymWrapT env₂.find? a b := by
  induction h with
  | bvar i => exact .bvar i
  | fvar i t t' => exact .fvar i t t'
  | sort h => exact .sort h
  | const h => exact .const h
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lamL hpw hc _ _ ih1 ih2 => exact .lamL hpw (hc.of_thmEquiv heq) ih1 ih2
  | lamR hpw hc _ _ ih1 ih2 => exact .lamR hpw (hc.of_thmEquiv heq) ih1 ih2
  | forallEL hpw hc _ _ ih1 ih2 => exact .forallEL hpw (hc.of_thmEquiv heq) ih1 ih2
  | forallER hpw hc _ _ ih1 ih2 => exact .forallER hpw (hc.of_thmEquiv heq) ih1 ih2
  | proj _ ih => exact .proj ih

theorem TwinRuleMatch.of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {f : Key md → Key md} {tyW' rhsC rhsW' : Expr md}
    (h : TwinRuleMatch env₁.find? f tyW' rhsC rhsW') :
    TwinRuleMatch env₂.find? f tyW' rhsC rhsW' :=
  ⟨h.1.of_thmEquiv heq, h.2⟩

end ThmEquivGuards

namespace Semantics

/-! ### Symmetric `EnvThmEquiv` congruence for every `rulesJND` declaration record -/

theorem rulesJND_infer_of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {d : Nat} {e t : Expr md} (h : rulesJND.infer env₁ d e t) : rulesJND.infer env₂ d e t :=
  Infer.weaken heq.toEnvExt_eraseThmVals h

theorem rulesJND_defeq_of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {d : Nat} {a b : Expr md} (h : rulesJND.defeq env₁ d a b) : rulesJND.defeq env₂ d a b :=
  DefEq.weaken heq.toEnvExt_eraseThmVals h

theorem rulesJND_sort_of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {d : Nat} {t : Expr md} {u : Level} (h : rulesJND.sort env₁ d t u) :
    rulesJND.sort env₂ d t u :=
  Red.weaken heq.toEnvExt_eraseThmVals h

theorem ConstantValRunJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {cv : ConstantVal md} {type' : Expr md}
    (h : ConstantValRunJ rulesJND env₁ cv type') : ConstantValRunJ rulesJND env₂ cv type' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, stype, u, h10, h11⟩ := h
  exact ⟨by rw [← heq.find?_isNone]; exact h1, h2, h3, h4, h5, h6, h7, h8,
    by rw [← heq.constsResolve_eq]; exact h9, stype, u,
    rulesJND_infer_of_thmEquiv heq h10, rulesJND_sort_of_thmEquiv heq h11⟩

theorem ConstantValCheckJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {cv cv' : ConstantVal md} (h : ConstantValCheckJ rulesJND env₁ cv cv') :
    ConstantValCheckJ rulesJND env₂ cv cv' := by
  obtain ⟨type', hcv, hq⟩ := h
  exact ⟨type', hcv.congr_thmEquiv_rulesJND heq, hq⟩

theorem ValueFrontRunJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {cv : ConstantVal md} {value type' value' : Expr md}
    (h : ValueFrontRunJ rulesJND env₁ cv value type' value') :
    ValueFrontRunJ rulesJND env₂ cv value type' value' := by
  obtain ⟨h1, h2, h3, h4, h5, vtype, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, by rw [← heq.constsResolve_eq]; exact h5, vtype,
    rulesJND_infer_of_thmEquiv heq h6, rulesJND_defeq_of_thmEquiv heq h7⟩

theorem DivModCertsJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {c : Key md} {annVal : Expr md} :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      DivModCertsJ rulesJND env₁ c annVal stmts proofs →
      DivModCertsJ rulesJND env₂ c annVal stmts proofs
  | _, _, .nil => .nil
  | _, _, .cons hg ha hi hd rest =>
    .cons (by rw [← heq.divModCertGuard_eq]; exact hg) ha
      (rulesJND_infer_of_thmEquiv heq hi) (rulesJND_defeq_of_thmEquiv heq hd)
      (DivModCertsJ.congr_thmEquiv_rulesJND heq rest)

theorem BasisInstallRun.congr_thmEquiv :
    ∀ {cis : List (ConstantInfo md)} {env₁ env₁' env₂ : Env md},
      EnvThmEquiv env₁ env₂ →
      BasisInstallRun env₁ cis env₁' →
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧ BasisInstallRun env₂ cis ⟨added ++ env₂.consts⟩
  | [], env₁, env₁', env₂, _, h => by
    subst h; exact ⟨[], rfl, rfl⟩
  | ci :: rest, env₁, env₁', env₂, heq, ⟨hnone, hrest⟩ => by
    obtain ⟨added, h1, h2⟩ := BasisInstallRun.congr_thmEquiv (heq.cons_same ci) hrest
    refine ⟨added ++ [ci], by rw [h1]; simp [List.append_assoc], ?_⟩
    refine ⟨by rw [← heq.find?_isNone]; exact hnone, ?_⟩
    simpa [List.append_assoc] using h2

theorem DeclBasisRun.congr_thmEquiv {env₁ env₁' env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {kind : BasisKind} (h : DeclBasisRun env₁ kind env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧ DeclBasisRun env₂ kind ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hEq, hinst⟩ := h
  obtain ⟨added, rfl, hinst₂⟩ := BasisInstallRun.congr_thmEquiv heq hinst
  exact ⟨added, rfl,
    fun hk => (heq.find?_nonThm_iff (fun _ _ e => nomatch e)).mp (hEq hk), hinst₂⟩

theorem DefEqListJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {d : Nat} : ∀ {as bs : List (Expr md)},
      DefEqListJ rulesJND env₁ d as bs → DefEqListJ rulesJND env₂ d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ =>
    ⟨rulesJND_defeq_of_thmEquiv heq h1, DefEqListJ.congr_thmEquiv_rulesJND heq h2⟩

theorem TypedListJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {d : Nat} : ∀ {as bs : List (Expr md)},
      TypedListJ rulesJND env₁ d as bs → TypedListJ rulesJND env₂ d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨ty, hi, hd⟩, h2⟩ =>
    ⟨⟨ty, rulesJND_infer_of_thmEquiv heq hi, rulesJND_defeq_of_thmEquiv heq hd⟩,
     TypedListJ.congr_thmEquiv_rulesJND heq h2⟩

theorem IotaRunsJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {depth : Nat} {idxL idxR domL domR preL preR lamL lamR : List (Expr md)}
    {rhsS rhsApplied alphaS lhsS : Expr md}
    (h : IotaRunsJ rulesJND env₁ depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS) :
    IotaRunsJ rulesJND env₂ depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨tl, h6a, h6b⟩, ⟨tr, h7a, h7b⟩⟩ := h
  exact ⟨h1.congr_thmEquiv_rulesJND heq, h2.congr_thmEquiv_rulesJND heq,
    h3.congr_thmEquiv_rulesJND heq, h4.congr_thmEquiv_rulesJND heq,
    rulesJND_defeq_of_thmEquiv heq h5,
    ⟨tl, rulesJND_infer_of_thmEquiv heq h6a, rulesJND_defeq_of_thmEquiv heq h6b⟩,
    ⟨tr, rulesJND_infer_of_thmEquiv heq h7a, rulesJND_defeq_of_thmEquiv heq h7b⟩⟩

theorem MemberValRunJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {blockNames : List (Key md)} {cv cvA : ConstantVal md}
    (h : MemberValRunJ rulesJND env₁ blockNames cv cvA) :
    MemberValRunJ rulesJND env₂ blockNames cv cvA := by
  obtain ⟨type', hcv, heqA, hsuf, cvm, mval, hint, hfm, hlps, hty⟩ := h
  exact ⟨type', hcv.congr_thmEquiv_rulesJND heq, heqA, hsuf, cvm, mval, hint,
    (heq.find?_nonThm_iff (fun _ _ e => nomatch e)).mp hfm, hlps, hty⟩

theorem IndMembersRunJ.congr_thmEquiv_rulesJND {blockNames : List (Key md)} {caps : IndCaps md} :
    ∀ {cs : List (ConstantInfo md)} {env₁ env₁' env₂ : Env md},
      EnvThmEquiv env₁ env₂ →
      IndMembersRunJ rulesJND blockNames caps env₁ cs env₁' →
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        IndMembersRunJ rulesJND blockNames caps env₂ cs ⟨added ++ env₂.consts⟩
  | [], env₁, env₁', env₂, _, h => by subst h; exact ⟨[], rfl, rfl⟩
  | ci :: rest, env₁, env₁', env₂, heq, ⟨cvA, hmv, hrest⟩ => by
    cases ci with
    | indInfo _ _ =>
      obtain ⟨added, h1, h2⟩ :=
        IndMembersRunJ.congr_thmEquiv_rulesJND (heq.cons_same (.indInfo cvA caps)) hrest
      exact ⟨added ++ [.indInfo cvA caps], by rw [h1]; simp [List.append_assoc],
        ⟨cvA, hmv.congr_thmEquiv_rulesJND heq, by simpa [List.append_assoc] using h2⟩⟩
    | ctorInfo _ nP nF =>
      obtain ⟨added, h1, h2⟩ :=
        IndMembersRunJ.congr_thmEquiv_rulesJND (heq.cons_same (.ctorInfo cvA nP nF)) hrest
      exact ⟨added ++ [.ctorInfo cvA nP nF], by rw [h1]; simp [List.append_assoc],
        ⟨cvA, hmv.congr_thmEquiv_rulesJND heq, by simpa [List.append_assoc] using h2⟩⟩
    | _ => exact nomatch hrest

theorem ProvisionRecsRunJ.congr_thmEquiv_rulesJND {blockNames : List (Key md)} :
    ∀ {recs : List (ConstantInfo md)} {env₁ envS₁ env₂ : Env md}
      {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      EnvThmEquiv env₁ env₂ →
      ProvisionRecsRunJ rulesJND blockNames env₁ recs envS₁ checked →
      ∃ added, envS₁ = ⟨added ++ env₁.consts⟩ ∧
        ProvisionRecsRunJ rulesJND blockNames env₂ recs ⟨added ++ env₂.consts⟩ checked
  | [], env₁, envS₁, env₂, checked, _, ⟨h1, h2⟩ => by
    subst h1; exact ⟨[], rfl, rfl, h2⟩
  | ci :: rest, env₁, envS₁, env₂, checked, heq, ⟨cvA, mI, rP, rules, rest', hci, hmv, hrest, hchk⟩ => by
    obtain ⟨added, h1, h2⟩ :=
      ProvisionRecsRunJ.congr_thmEquiv_rulesJND (heq.cons_same (.recInfo cvA mI rP [])) hrest
    exact ⟨added ++ [.recInfo cvA mI rP []], by rw [h1]; simp [List.append_assoc],
      ⟨cvA, mI, rP, rules, rest', hci, hmv.congr_thmEquiv_rulesJND heq,
        by simpa [List.append_assoc] using h2, hchk⟩⟩

theorem IotaThmRunJ.congr_thmEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmEquiv env₁ env₂) (hS : EnvThmEquiv envS₁ envS₂)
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
    k2.congr_thmEquiv_rulesJND hS, k3.congr_thmEquiv_rulesJND hS⟩

theorem IotaThmNRunJ.congr_thmEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmEquiv env₁ env₂) (hS : EnvThmEquiv envS₁ envS₂)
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
    k2.congr_thmEquiv_rulesJND hS, k3.congr_thmEquiv_rulesJND hS⟩

theorem IotaRuleRunJ.congr_thmEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmEquiv env₁ env₂) (hS : EnvThmEquiv envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r r' : RecRule md}
    (h : IotaRuleRunJ rulesJND env₁ envS₁ f cvName lps tyA mI rP j r r') :
    IotaRuleRunJ rulesJND env₂ envS₂ f cvName lps tyA mI rP j r r' := by
  obtain ⟨cvj, cnP, cnF, rhsA, hfc, h2, h3, h4, h5, h6, h7, h8, ⟨t', h9⟩, fire, h10, hbr⟩ := h
  refine ⟨cvj, cnP, cnF, rhsA, (h₁.find?_nonThm_iff (fun _ _ e => nomatch e)).mp hfc,
    h2, h3, h4, h5, h6, by rw [← hS.constsResolve_eq]; exact h7, h8,
    ⟨t', rulesJND_infer_of_thmEquiv hS h9⟩, fire, by rw [← h₁.recRuleBits_eq]; exact h10, ?_⟩
  rcases hbr with ⟨hp, hf, hthm⟩ | ⟨hp, lvls, pins, hf, hthm⟩
  · exact Or.inl ⟨hp, hf, hthm.congr_thmEquiv_rulesJND h₁ hS⟩
  · exact Or.inr ⟨hp, lvls, pins, hf, hthm.congr_thmEquiv_rulesJND h₁ hS⟩

theorem IotaRulesRunJ.congr_thmEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmEquiv env₁ env₂) (hS : EnvThmEquiv envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP : Nat} :
    ∀ {j : Nat} {rs out : List (RecRule md)},
      IotaRulesRunJ rulesJND env₁ envS₁ f cvName lps tyA mI rP j rs out →
      IotaRulesRunJ rulesJND env₂ envS₂ f cvName lps tyA mI rP j rs out
  | _, [], _, h => h
  | _, _ :: _, _, ⟨r', rest', hr, hrest, hout⟩ =>
    ⟨r', rest', hr.congr_thmEquiv_rulesJND h₁ hS,
      IotaRulesRunJ.congr_thmEquiv_rulesJND h₁ hS hrest, hout⟩

theorem IndRecsFoldRunJ.congr_thmEquiv_rulesJND {blockNames : List (Key md)}
    {envB₁ envB₂ envS₁ envS₂ : Env md} (hB : EnvThmEquiv envB₁ envB₂) (hS : EnvThmEquiv envS₁ envS₂) :
    ∀ {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))}
      {acc₁ out₁ acc₂ : Env md},
      IndRecsFoldRunJ rulesJND blockNames envB₁ envS₁ acc₁ checked out₁ →
      ∃ added, out₁ = ⟨added ++ acc₁.consts⟩ ∧
        IndRecsFoldRunJ rulesJND blockNames envB₂ envS₂ acc₂ checked ⟨added ++ acc₂.consts⟩
  | [], acc₁, out₁, acc₂, h => by subst h; exact ⟨[], rfl, rfl⟩
  | c :: rest, acc₁, out₁, acc₂, ⟨rules', hrules, hrest⟩ => by
    obtain ⟨added, h1, h2⟩ :=
      IndRecsFoldRunJ.congr_thmEquiv_rulesJND hB hS (acc₂ := ⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: acc₂.consts⟩) hrest
    exact ⟨added ++ [.recInfo c.1 c.2.1 c.2.2.1 rules'], by rw [h1]; simp [List.append_assoc],
      ⟨rules', hrules.congr_thmEquiv_rulesJND hB hS, by simpa [List.append_assoc] using h2⟩⟩

theorem DeclIndRunJ.congr_thmEquiv_rulesJND {env₁ env₁' env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {block : List (ConstantInfo md)} (h : DeclIndRunJ rulesJND env₁ block env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclIndRunJ rulesJND env₂ block ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hsplit, envM₁, hmem, hrecs⟩ := h
  obtain ⟨addM, rfl, hmem₂⟩ := IndMembersRunJ.congr_thmEquiv_rulesJND heq hmem
  have heqM : EnvThmEquiv ⟨addM ++ env₁.consts⟩ ⟨addM ++ env₂.consts⟩ := heq.append_same addM
  rcases hrecs with ⟨h0, rfl⟩ | ⟨hne, heqA, envS₁, checked, hprov, hfold⟩
  · exact ⟨addM, rfl, hsplit, ⟨addM ++ env₂.consts⟩, hmem₂, Or.inl ⟨h0, rfl⟩⟩
  · obtain ⟨addP, rfl, hprov₂⟩ := ProvisionRecsRunJ.congr_thmEquiv_rulesJND heqM hprov
    have heqS : EnvThmEquiv ⟨addP ++ (addM ++ env₁.consts)⟩ ⟨addP ++ (addM ++ env₂.consts)⟩ :=
      heqM.append_same addP
    obtain ⟨addR, rfl, hfold₂⟩ :=
      IndRecsFoldRunJ.congr_thmEquiv_rulesJND heqM heqS (acc₂ := ⟨addM ++ env₂.consts⟩) hfold
    refine ⟨addR ++ addM, by simp [List.append_assoc], hsplit, ⟨addM ++ env₂.consts⟩, hmem₂,
      Or.inr ⟨hne, (heqM.find?_nonThm_iff (fun _ _ e => nomatch e)).mp heqA,
        ⟨addP ++ (addM ++ env₂.consts)⟩, checked, hprov₂, by simpa [List.append_assoc] using hfold₂⟩⟩

theorem SumIndRunJ.congr_thmEquiv_rulesJND {env₁ env₂ envI₁ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {p p' : InductiveShape md} {capsOf : InductiveShape md → IndCaps md} {cvTa : ConstantVal md}
    (h : SumIndRunJ rulesJND env₁ p capsOf envI₁ cvTa p') :
    ∃ ci, envI₁ = ⟨ci :: env₁.consts⟩ ∧
      SumIndRunJ rulesJND env₂ p capsOf ⟨ci :: env₂.consts⟩ cvTa p' := by
  obtain ⟨cvTa₀, s, bs, cvS, h1, h2, h3, h4, h5, rfl⟩ := h
  refine ⟨.indInfo cvS (capsOf p'), rfl, cvTa₀, s, bs, cvS,
    h1.congr_thmEquiv_rulesJND heq, ?_, h3, ?_, h5, rfl⟩
  · rcases h2 with rfl | ⟨ty, hty⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty, hty.congr_thmEquiv_rulesJND heq⟩
  · rcases h4 with h4a | ⟨h4a, h4b, h4c⟩
    · exact Or.inl h4a
    · exact Or.inr ⟨h4a, rulesJND_defeq_of_thmEquiv heq h4b, h4c⟩

theorem FieldSortsJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {isProp large : Bool} {s : Level} {nP n : Nat} {fvs idxArgs : List (Expr md)}
    {sorts : List Level} (h : FieldSortsJ rulesJND env₁ isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ rulesJND env₂ isProp large s nP fvs idxArgs n sorts := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, h1, h2, h3, h4, h5, h6⟩ := h.2 i hi
  exact ⟨fv, ty, u, h1, h2, rulesJND_infer_of_thmEquiv heq h3,
    rulesJND_sort_of_thmEquiv heq h4, h5, h6⟩

theorem SumCtorRunJ.congr_thmEquiv_rulesJND {env₀₁ env₀₂ env₁ env₂ : Env md}
    (h₀ : EnvThmEquiv env₀₁ env₀₂) (h₁ : EnvThmEquiv env₁ env₂)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal md} {nF : Nat} {cvTa cvCa : ConstantVal md}
    {sorts : List Level}
    (h : SumCtorRunJ rulesJND env₀₁ env₁ T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    SumCtorRunJ rulesJND env₀₂ env₂ T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨⟨cvCa₀, hc0, hbr⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    g1, g2, hdoms, g3, g4, g5, g6, g7⟩ := h
  refine ⟨⟨cvCa₀, hc0.congr_thmEquiv_rulesJND h₁, ?_⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    g1, g2, ?_, g3, g4,
    fun x hx => by rw [← h₀.constsResolve_eq]; exact g5 x hx,
    fun e he => by rw [← h₀.constsResolve_eq]; exact g6 e he,
    g7.congr_thmEquiv_rulesJND h₁⟩
  · rcases hbr with rfl | ⟨ty', hty'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty', hty'.congr_thmEquiv_rulesJND h₁⟩
  · rcases hdoms with hd | hd
    · exact Or.inl fun i hi => by
        obtain ⟨a, b, ha, hb, hde⟩ := hd i hi
        exact ⟨a, b, ha, hb, rulesJND_defeq_of_thmEquiv h₁ hde⟩
    · exact Or.inr fun i hi => by
        obtain ⟨a, b, a', ha, hb, he, hde, hl⟩ := hd i hi
        exact ⟨a, b, a', ha, hb, he, rulesJND_defeq_of_thmEquiv h₁ hde, hl⟩

theorem SumCtorsRunJ.congr_thmEquiv_rulesJND {env₀₁ env₀₂ env₁ env₂ : Env md}
    (h₀ : EnvThmEquiv env₀₁ env₀₂) (h₁ : EnvThmEquiv env₁ env₂)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvTa : ConstantVal md} {cs ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)}
    (h : SumCtorsRunJ rulesJND env₀₁ env₁ T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    SumCtorsRunJ rulesJND env₀₂ env₂ T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  refine ⟨h.1, h.2.1, fun j c cA hcs hcA => ?_⟩
  obtain ⟨hnf, sorts, hs, hc⟩ := h.2.2 j c cA hcs hcA
  exact ⟨hnf, sorts, hs, hc.congr_thmEquiv_rulesJND h₀ h₁⟩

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

theorem NativeRecJ.congr_thmEquiv_rulesJND {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    {p : NativeParts md} {cvTa : ConstantVal md} {ctorsA : List (ConstantVal md × Nat)}
    {cvRa : ConstantVal md} {rhss : List (Expr md)}
    (h : NativeRecJ rulesJND env₁ p cvTa ctorsA cvRa rhss) :
    NativeRecJ rulesJND env₂ p cvTa ctorsA cvRa rhss := by
  obtain ⟨cvRg, rhsG, ⟨h1, h2, cvRi, recTy, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hst⟩ := h
  refine ⟨cvRg, rhsG, ⟨h1, h2, cvRi, recTy, h3.congr_thmEquiv_rulesJND heq, h4, h5,
    by rw [← heq.constsResolve_eq]; exact h6, h7, h8, rulesJND_defeq_of_thmEquiv heq h9,
    by rw [← (heq.cons_same _).checkNativeRules_eq]; exact h10, h11⟩, ?_⟩
  rcases hst with hs1 | ⟨cvRi', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
  · exact Or.inl hs1
  · exact Or.inr ⟨cvRi', h1'.congr_thmEquiv_rulesJND heq, h2', h3'.of_thmEquiv heq,
      Forall₂.imp (fun _ _ hw => hw.of_thmEquiv heq) h4', h5', h6', h7', h8', h9'⟩

theorem DeclNativeRunJ.congr_thmEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {p₀ : NativeParts md}
    (h : DeclNativeRunJ rulesJND env₁ p₀ env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclNativeRunJ rulesJND env₂ p₀ ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hnd, isRec, envI₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, helim, hopen, hfs, hnf, hRec, hTbl, hFR⟩ := h
  obtain ⟨ciI, rfl, hInd₂⟩ := hInd.congr_thmEquiv_rulesJND heq
  have heqI : EnvThmEquiv ⟨ciI :: env₁.consts⟩ ⟨ciI :: env₂.consts⟩ := heq.cons_same ciI
  have heqC : EnvThmEquiv (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩)
      (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩) := heqI.consSumCtors_same
  let rs := sumRules (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩).find? cvRa.name
      p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss
  have hrs : rs = sumRules (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩).find? cvRa.name
      p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss :=
    heqC.sumRules_eq cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss
  let rci : ConstantInfo md := .recInfo cvRa p.majorIdx p.rulePrefix rs
  have heqR : EnvThmEquiv ⟨rci :: (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩).consts⟩
      ⟨rci :: (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩).consts⟩ := heqC.cons_same rci
  obtain ⟨addT, hTbl1, hTbl2⟩ := heqR.checkNativeTable_eq hTbl
  obtain ⟨csC, hcs1, hcs2⟩ := consSumCtors_consts p.nP ctorsA ⟨ciI :: env₁.consts⟩
  have hcs2' := hcs2 ⟨ciI :: env₂.consts⟩
  refine ⟨addT ++ rci :: csC ++ [ciI], ?_, hnd, isRec, ⟨ciI :: env₂.consts⟩, cvTa, p₁, p,
    ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd₂, hp, hCtors.congr_thmEquiv_rulesJND heqI heqI, hK, hcaps, helim, hopen,
    hfs.congr_thmEquiv_rulesJND heqI, by rw [← heq.nativeFieldsOk_eq]; exact hnf,
    hRec.congr_thmEquiv_rulesJND heqC, ?_, ?_⟩
  · rw [hTbl1, hcs1]; simp [List.append_assoc]
  · rw [← hrs]
    simpa [rci, hcs2', List.append_assoc] using hTbl2
  · rcases hFR with ⟨caps, hfind⟩ | hall
    · exact Or.inl ⟨caps, (heqI.find?_nonThm_iff (fun _ _ e => nomatch e)).mp hfind⟩
    · exact Or.inr hall

theorem DeclNativeNoRecRunJ.congr_thmEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {p₀ : NativeParts md}
    (h : DeclNativeNoRecRunJ rulesJND env₁ p₀ env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclNativeNoRecRunJ rulesJND env₂ p₀ ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hnd, isRec, envI₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, hopen, hfs, hnf, hTbl, hFR⟩ := h
  obtain ⟨ciI, rfl, hInd₂⟩ := hInd.congr_thmEquiv_rulesJND heq
  have heqI : EnvThmEquiv ⟨ciI :: env₁.consts⟩ ⟨ciI :: env₂.consts⟩ := heq.cons_same ciI
  have heqC : EnvThmEquiv (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩)
      (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩) := heqI.consSumCtors_same
  obtain ⟨addT, hTbl1, hTbl2⟩ := heqC.checkNativeTable_eq hTbl
  obtain ⟨csC, hcs1, hcs2⟩ := consSumCtors_consts p.nP ctorsA ⟨ciI :: env₁.consts⟩
  have hcs2' := hcs2 ⟨ciI :: env₂.consts⟩
  refine ⟨addT ++ csC ++ [ciI], ?_, hnd, isRec, ⟨ciI :: env₂.consts⟩, cvTa, p₁, p,
    ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd₂, hp, hCtors.congr_thmEquiv_rulesJND heqI heqI, hK, hcaps, hopen,
    hfs.congr_thmEquiv_rulesJND heqI, by rw [← heq.nativeFieldsOk_eq]; exact hnf, ?_, ?_⟩
  · rw [hTbl1, hcs1]; simp [List.append_assoc]
  · simpa [hcs2', List.append_assoc] using hTbl2
  · rcases hFR with ⟨caps, hfind⟩ | hall
    · exact Or.inl ⟨caps, (heqI.find?_nonThm_iff (fun _ _ e => nomatch e)).mp hfind⟩
    · exact Or.inr hall

theorem TwinRuleJ.congr_thmEquiv_rulesJND {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmEquiv env₁ env₂) (hS : EnvThmEquiv envS₁ envS₂)
    {f : Key md → Key md} {recName : Key md} {lps : List LevelParam} {cvW' : ConstantVal md}
    {mI rP : Nat} {rW rW' rC : RecRule md}
    (h : TwinRuleJ rulesJND env₁ envS₁ f recName lps cvW' mI rP rW rW' rC) :
    TwinRuleJ rulesJND env₂ envS₂ f recName lps cvW' mI rP rW rW' rC := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    rhsG, h18, h19, hbr⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, by rw [← hS.constsResolve_eq]; exact h7, h8,
    h9, h10, h11, h12, h13, h14, by rw [← h₁.recRuleEtaOf_eq]; exact h15,
    fun hp cvj cnP cnF hf => h16 hp cvj cnP cnF ((h₁.find?_nonThm_iff (fun _ _ e => nomatch e)).mpr hf),
    h17, rhsG, h18.of_thmEquiv h₁, h19.of_thmEquiv h₁, ?_⟩
  rcases hbr with hA | ⟨a1, a2, a3, a4, rty, hrty⟩ | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl ⟨a1, a2, by rw [← h₁.constsResolve_eq]; exact a3, a4,
      rty, rulesJND_infer_of_thmEquiv h₁ hrty⟩)
  · exact Or.inr (Or.inr (hC.of_thmEquiv h₁))

theorem DeclRecTwinRunJ.congr_thmEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {block : List (ConstantInfo md)}
    (h : DeclRecTwinRunJ rulesJND env₁ block env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclRecTwinRunJ rulesJND env₂ block ⟨added ++ env₂.consts⟩ := by
  obtain ⟨ws, f, hne, hblk, rfl, hnd, hfr, hf, hws⟩ := h
  have heqM : EnvThmEquiv ⟨twinModels ws ++ env₁.consts⟩ ⟨twinModels ws ++ env₂.consts⟩ :=
    heq.append_same (twinModels ws)
  have heqS : EnvThmEquiv ⟨twinProv ws ++ (twinModels ws ++ env₁.consts)⟩
      ⟨twinProv ws ++ (twinModels ws ++ env₂.consts)⟩ :=
    heqM.append_same (twinProv ws)
  refine ⟨twinRecs ws ++ twinModels ws, by simp [List.append_assoc],
    ws, f, hne, hblk, by simp [List.append_assoc], hnd,
    fun ci hci => (heq.find?_eq_none_iff ci.name).mp (hfr ci hci), hf, fun w hw => ?_⟩
  obtain ⟨hc, hlf, hfind, hlps, hmod, ⟨tyG, hw1, hw2, htybr⟩, hlen, hrules⟩ := hws w hw
  refine ⟨hc.congr_thmEquiv_rulesJND heq, hlf,
    (heq.find?_nonThm_iff (fun _ _ e => nomatch e)).mp hfind, hlps, ?_,
    ⟨tyG, hw1.of_thmEquiv heq, hw2.of_thmEquiv heq, ?_⟩, hlen,
    Forall₂.imp (fun _ _ hr => hr.congr_thmEquiv_rulesJND heq heqS) hrules⟩
  · cases hm : w.model? with
    | some p =>
      rw [hm] at hmod
      exact (heq.find?_nonThm_iff (fun _ _ e => nomatch e)).mp hmod
    | none =>
      rw [hm] at hmod
      exact ⟨fun cvm mval hint hf2 =>
        hmod.1 cvm mval hint ((heq.find?_nonThm_iff (fun _ _ e => nomatch e)).mpr hf2), hmod.2⟩
  · rcases htybr with hA | ⟨a1, a2, a3, a4, sty, hsty⟩ | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inl ⟨a1, a2, by rw [← heq.constsResolve_eq]; exact a3, a4,
        sty, rulesJND_infer_of_thmEquiv heq hsty⟩)
    · exact Or.inr (Or.inr (hC.of_thmEquiv heq))

theorem IndRoutesJ.congr_thmEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {block : List (ConstantInfo md)} {nP : Nat}
    (h : IndRoutesJ rulesJND env₁ block nP env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      IndRoutesJ rulesJND env₂ block nP ⟨added ++ env₂.consts⟩ := by
  rcases h with ⟨p₀, hp, hN⟩ | hM | ⟨p₀, hp, hNR⟩ | hT
  · obtain ⟨added, rfl, hN₂⟩ := hN.congr_thmEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inl ⟨p₀, hp, hN₂⟩⟩
  · obtain ⟨added, rfl, hM₂⟩ := hM.congr_thmEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inr (Or.inl hM₂)⟩
  · obtain ⟨added, rfl, hNR₂⟩ := hNR.congr_thmEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inr (Or.inr (Or.inl ⟨p₀, hp, hNR₂⟩))⟩
  · obtain ⟨added, rfl, hT₂⟩ := hT.congr_thmEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inr (Or.inr (Or.inr hT₂))⟩

/-- **Symmetric theorem-value-blind congruence across all declaration kinds and inductive routes**:
if `env₁` and `env₂` agree up to stored theorem values, any `rulesJND` step from `env₁`
replays identically from `env₂` installing the exact same `added` constants (including real
annotated theorem proof terms). -/
theorem DeclRunJ.congr_thmEquiv_indRoutes {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {d : Declaration md}
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d ⟨added ++ env₂.consts⟩ := by
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, hnat, hdm⟩ := h
    let ci : ConstantInfo md := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint
    have heq' : EnvThmEquiv ⟨ci :: env₁.consts⟩ ⟨ci :: env₂.consts⟩ := heq.cons_same ci
    refine Or.inr ⟨[ci], rfl, type', value', hcv.congr_thmEquiv_rulesJND heq,
      hvf.congr_thmEquiv_rulesJND heq, rfl, ?_, ?_⟩
    · intro hn
      obtain ⟨g1, g2, g3⟩ := hnat hn
      exact ⟨by rw [← heq'.natOpGuard_eq]; exact g1,
        by rw [← list_all_congr_pc (fun n _ => heq'.natOpStoredOk_eq n)]; exact g2,
        fun eq hmem => rulesJND_defeq_of_thmEquiv heq (g3 eq hmem)⟩
    · intro hd
      obtain ⟨hg, proofs, hpg, hcs⟩ := hdm hd
      exact ⟨by rw [← heq'.divModEnvGuard_eq]; exact hg, proofs,
        by rw [← heq.divModCertsGuard_eq]; exact hpg,
        hcs.congr_thmEquiv_rulesJND heq⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, ⟨stype, u, hi, hs, hz⟩, hvf, rfl⟩ := h
    refine Or.inr ⟨[.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'], rfl,
      type', value', hcv.congr_thmEquiv_rulesJND heq,
      ⟨stype, u, rulesJND_infer_of_thmEquiv heq hi, rulesJND_sort_of_thmEquiv heq hs, hz⟩,
      hvf.congr_thmEquiv_rulesJND heq, rfl⟩
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, hvf, rfl⟩ := h
    exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
      type', value', hcv.congr_thmEquiv_rulesJND heq, hvf.congr_thmEquiv_rulesJND heq, rfl⟩
  | axiomDecl cv =>
    rcases h with ⟨hqs, rfl⟩ | ⟨type', hcv, harm⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨hqs, rfl⟩⟩
    · rcases harm with ⟨hok, rfl⟩ | ⟨hok, hne1, hne2, hsr, rfl⟩
      · exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
          Or.inr ⟨type', hcv.congr_thmEquiv_rulesJND heq,
            Or.inl ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, rfl⟩⟩⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨type', hcv.congr_thmEquiv_rulesJND heq,
          Or.inr ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, hne1, hne2, hsr, rfl⟩⟩⟩
  | basisDecl kind =>
    obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_thmEquiv heq h
    exact Or.inr ⟨added, rfl, hb₂⟩
  | quotDecl k cv =>
    cases k with
    | type =>
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_thmEquiv heq h
      exact Or.inr ⟨added, rfl, hb₂⟩
    | ctor | lift | ind | sound =>
      obtain rfl : env₁' = env₁ := h
      exact Or.inl ⟨rfl, rfl⟩
  | indDecl block nP =>
    simp only [DeclRunJ] at h ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_thmEquiv heq h
      exact Or.inr ⟨added, rfl, hb₂⟩
    | none =>
      rw [hpin] at h
      obtain ⟨added, rfl, hind₂⟩ := IndRoutesJ.congr_thmEquiv_rulesJND heq h
      exact Or.inr ⟨added, rfl, hind₂⟩

/-! ### `K1` Theorem-Value-Blind Declaration Weakening (reusing `DeclWeaken.lean`) -/

theorem TwinEnvCompat.eraseThmVals {env X : Env md} (hc : TwinEnvCompat env X) :
    TwinEnvCompat env.eraseThmVals X.eraseThmVals where
  ctorTypesResolve := fun {k} {cv} {cnP} {cnF} hf => by
    rw [Expr.constsResolve_eraseThmVals]
    exact hc.ctorTypesResolve ((Env.find?_eraseThmVals_nonThm_iff (fun _ _ e => nomatch e)).mp hf)
  recCtorsResolve := fun hf r hr => by
    rw [Env.find?_eraseThmVals_isSome]
    exact hc.recCtorsResolve ((Env.find?_eraseThmVals_nonThm_iff (fun _ _ e => nomatch e)).mp hf) r hr
  noLateModel := fun hf hno cvm mval hint hX =>
    hc.noLateModel ((Env.find?_eraseThmVals_nonThm_iff (fun _ _ e => nomatch e)).mp hf)
      (fun c m h hf1 => hno c m h ((Env.find?_eraseThmVals_nonThm_iff (fun _ _ e => nomatch e)).mpr hf1))
      cvm mval hint ((Env.find?_eraseThmVals_nonThm_iff (fun _ _ e => nomatch e)).mp hX)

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

/-- **`K1` Theorem-value-blind declaration weakening across all declaration kinds and inductive routes**:
weakens any `rulesJND` declaration run from a leaf environment `env` (whose assumed theorems
may carry placeholders such as `.sort .zero`) to any glued environment `X` satisfying
`EnvExtThmBlind env X` (carrying real theorem proofs), adding the exact same `added` constants
(preserving the newly checked declaration's real annotated proof term). -/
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
      subst hsame
      rcases hXE.congr_thmEquiv_indRoutes heqR with ⟨hnoop', hX⟩ | ⟨added'', hEq', hX⟩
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
        subst hsame'
        exact Or.inr ⟨added, rfl, hX⟩

end Semantics

/-! ### Extending `EnvExtThmBlind` across synchronized owned steps -/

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
    have hcEq : c = .indInfo cv caps :=
      (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp hc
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
              (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp (Option.some.inj hT)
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

/-- **Single-declaration owned step gluing**:
a leaf running `checkDeclTrieFinal` with ONLY syntactic invariants (`FinalTrieInv`, `ctx.trie.WF`,
`EnvAgree`, `NoLateAux`, `FinalCapsMatch`, `EnvWF`, `RecCtorsResolved`, `NatOpGuardInv`,
`PrimEnableValidND`) — zero `EnvModelT` / zero `ThmValOk` on the leaf — extends the glued global
environment `X` preserving full `EnvModelT V .verified`, `EnvExt X X'`, and `EnvExtThmBlind envLeaf' X'`. -/
theorem partition_owned_step_envModelT {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {envLeaf envLeaf' X : Env md} {d : Declaration md}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtThmBlind envLeaf X) (hcompat : TwinEnvCompat envLeaf X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hM : EnvModelT V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtThmBlind envLeaf' X' ∧
      EnvModelT V .verified X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
  rcases hstep with rfl | hrun
  · exact ⟨X, EnvExt.refl X, hx, hM, Or.inl ⟨rfl, rfl⟩⟩
  · rcases hrun.weaken_thmBlind_indRoutes hx hcompat hfresh hfreshInd with rfl | ⟨added, rfl, hXrun⟩
    · exact ⟨X, EnvExt.refl X, hx, hM, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨added ++ X.consts⟩, declRunJ_envExt_routes hXrun,
        hx.append_same (hfreshPt added rfl),
        declStep_preservesT_rulesJND hXrun hM,
        Or.inr ⟨added, rfl, rfl⟩⟩

/-! ## Part 3: Explicit `K1–K5` coherence laws and `C1–C6` assumed-step preservation -/

/-- Two stored constants are **partition-coherent** iff they agree after erasing stored
theorem values (exact match for every non-theorem; exact `ConstantVal` match for theorems). -/
def ConstCoherent (c₁ c₂ : ConstantInfo md) : Prop :=
  c₁.eraseThmVal = c₂.eraseThmVal

theorem ConstCoherent.refl (c : ConstantInfo md) : ConstCoherent c c := rfl

theorem ConstCoherent.symm {c₁ c₂ : ConstantInfo md} (h : ConstCoherent c₁ c₂) :
    ConstCoherent c₂ c₁ := h.symm

theorem ConstCoherent.trans {c₁ c₂ c₃ : ConstantInfo md}
    (h₁ : ConstCoherent c₁ c₂) (h₂ : ConstCoherent c₂ c₃) : ConstCoherent c₁ c₃ :=
  h₁.trans h₂

/-- **`K1` (Theorem placeholder coherence)**: an assumed theorem carrying any placeholder value
(in particular `.sort .zero`) is coherent with the owning leaf's real annotated proof term `jv`. -/
theorem k1_thm_placeholder_coherent (cv : ConstantVal md) (placeholder jv : Expr md) :
    ConstCoherent (.thmInfo cv placeholder) (.thmInfo cv jv) := rfl

/-- **`K2` (Native inductive capability determination)**: `nativeCapsAt p isRec` is determined
purely by the inductive shape and recursiveness bit, and collapses to default `{}` for every
zero-constructor or multi-constructor inductive (`p.ctors.length ≠ 1`). -/
theorem k2_nativeCaps_multiCtor_default {p : InductiveShape md} (isRec : Bool)
    (h : p.ctors.length ≠ 1) : nativeCapsAt p isRec = {} := by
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
        · exact Or.inr ⟨fun _ _ h => nomatch h, fun _ h => nomatch h⟩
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
  unfold ConstCoherent ConstantInfo.eraseThmVal
  simp only [ConstantInfo.recInfo.injEq]

/-- **`K5` (Annotation and `ConstantVal` coherence)**: `ConstCoherent` forces identical
`ConstantVal` (name, level parameters, annotated type), and `Rules.Annot d e e'` is
completely environment-independent. -/
theorem k5_coherent_toConstantVal_eq {c₁ c₂ : ConstantInfo md} (h : ConstCoherent c₁ c₂) :
    c₁.toConstantVal = c₂.toConstantVal := by
  rw [← ConstantInfo.eraseThmVal_toConstantVal c₁, h, ConstantInfo.eraseThmVal_toConstantVal]

/-- Coherence of a chronological batch of assumed constants `cis` against the glued
environment `X` (discharging `C1–C6`):
1. every assumed constant `ci ∈ cis` is already present in `X` coherently (`ConstCoherent`);
2. for every assumed `.indInfo cv caps ∈ cis` whose projection table exists in `X`,
   the projection table is also present coherently in `env` or in `cis` (so the leaf
   sees the same projection table as `X` after installing `cis`);
3. installing `cis` never overwrites an existing structure's projection table in `env`. -/
structure CoherentAssumed (env X : Env md) (cis : List (ConstantInfo md)) : Prop where
  coherent : ∀ ci ∈ cis, ∃ cX, X.find? ci.name = some cX ∧ ConstCoherent ci cX
  tablesMatch : ∀ ci ∈ cis, ∀ cv caps, ci = .indInfo cv caps →
    ((installIdempSpec env cis).find? (projTableName cv.name)).map ConstantInfo.eraseThmVal =
      (X.find? (projTableName cv.name)).map ConstantInfo.eraseThmVal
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

private theorem installIdempSpec_find_of_old {env : Env md} :
    ∀ {cis : List (ConstantInfo md)} {k : Key md} {c : ConstantInfo md},
      env.find? k = some c → (installIdempSpec env cis).find? k = some c
  | [], _, _, h => h
  | ci :: rest, k, c, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find_of_old h
    | none =>
      exact installIdempSpec_find_of_old (Env.find?_cons_of_fresh hf h)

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

/-- **`C1–C6` Assumed-constant idempotent installation preserves `EnvExtThmBlind`**:
installing any `CoherentAssumed env X cis` batch via `installIdempSpec` preserves
`EnvExtThmBlind (installIdempSpec env cis) X`. -/
theorem installIdempSpec_preserves_envExtThmBlind {env X : Env md} {cis : List (ConstantInfo md)}
    (hx : EnvExtThmBlind env X) (hcoh : CoherentAssumed env X cis) :
    EnvExtThmBlind (installIdempSpec env cis) X where
  find := fun {k} {c} hf => by
    rcases installIdempSpec_find_mem hf with hold | ⟨hmem, rfl⟩
    · exact hx.find hold
    · obtain ⟨cX, hcX, hcEq⟩ := hcoh.coherent c hmem
      cases c with
      | thmInfo cv _ =>
        obtain ⟨-, vX, rfl⟩ := ConstantInfo.eraseThmVal_eq_thmInfo_iff.mp hcEq.symm
        exact ⟨vX, hcX⟩
      | axiomInfo cv =>
        have hEq : cX = .axiomInfo cv :=
          (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp hcEq.symm
        rwa [← hEq]
      | defnInfo cv v hi =>
        have hEq : cX = .defnInfo cv v hi :=
          (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp hcEq.symm
        rwa [← hEq]
      | indInfo cv caps =>
        have hEq : cX = .indInfo cv caps :=
          (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp hcEq.symm
        rwa [← hEq]
      | ctorInfo cv nP nF =>
        have hEq : cX = .ctorInfo cv nP nF :=
          (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp hcEq.symm
        rwa [← hEq]
      | recInfo cv mI rP rs =>
        have hEq : cX = .recInfo cv mI rP rs :=
          (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp hcEq.symm
        rwa [← hEq]
      | projInfo tbl =>
        have hEq : cX = .projInfo tbl :=
          (ConstantInfo.eraseThmVal_eq_nonThm_iff (fun _ _ e => nomatch e)).mp hcEq.symm
        rwa [← hEq]
  tables := fun {T} {cv} {caps} hT => by
    rcases installIdempSpec_find_mem hT with hold | ⟨hmem, rfl⟩
    · rw [installIdempSpec_find_of_ne (fun ci hci => hcoh.noBackTable ci hci T cv caps hold)]
      exact hx.tables hold
    · exact (hcoh.tablesMatch (.indInfo cv caps) hmem cv caps rfl).symm

/-- **`advanceAssumedListFinal` preserves `EnvExtThmBlind`**:
connects the executable shard-immutable assumed-constant advance (`FinalCheck.lean`)
directly to `EnvExtThmBlind` preservation against the glued environment `X`. -/
theorem advanceAssumed_preserves_envExtThmBlind
    {ctx ctx' : FinalEnv md} {limit limit' : Nat} {env env' X : Env md}
    {cis : List (ConstantInfo md)}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env'))
    (hx : EnvExtThmBlind env X) (hcoh : CoherentAssumed env X cis) :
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
  exact installIdempSpec_preserves_envExtThmBlind hx hcoh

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

/-- A complete multi-leaf partition schedule starting from empty leaf environments and
the empty glued environment. -/
inductive PartitionSchedule (n : Nat) : (Fin n → Env md) → Env md → Prop where
  | empty : PartitionSchedule n (fun _ => Env.empty) Env.empty
  | step {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md} :
      PartitionSchedule n leafEnvs X →
      PartitionStep n leafEnvs X leafEnvs' X' →
      PartitionSchedule n leafEnvs' X'

/-- **Single-step preservation of the multi-leaf gluing invariant**:
`EnvModelT V .verified X ∧ ∀ j, EnvExtThmBlind (leafEnvs j) X`. -/
theorem partition_step_envModelT {V : Type w} [SetTheory V] {n : Nat}
    {leafEnvs leafEnvs' : Fin n → Env md} {X X' : Env md}
    (hstep : PartitionStep n leafEnvs X leafEnvs' X')
    (hM : EnvModelT V .verified X)
    (hExt : ∀ j : Fin n, EnvExtThmBlind (leafEnvs j) X) :
    EnvModelT V .verified X' ∧ ∀ j : Fin n, EnvExtThmBlind (leafEnvs' j) X' := by
  cases hstep with
  | assumed k hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtThmBlind hinv hag hcaps hrc hadv (hExt k) hcoh
    refine ⟨hM, fun j => ?_⟩
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx'
    · rw [if_neg hjk]; exact hExt j
  | owned k hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
    have hcompat : TwinEnvCompat (leafEnvs k) X :=
      twinEnvCompat_of_leaf_invariants hwf hrc hnlm
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hrel₁⟩ :=
      partition_owned_step_envModelT hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck
        (hExt k) hcompat hfresh hfreshInd hfreshPt hM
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
    refine ⟨hM₁, fun j => ?_⟩
    by_cases hjk : j = k
    · rw [if_pos hjk]; exact hx₁
    · rw [if_neg hjk]; exact (hExt j).trans (EnvExtThmBlind.of_envExt hXX₁)

/-- **Multi-leaf DAG gluing theorem (`EnvModelT`)**:
every completed `PartitionSchedule` yields a full verified model `EnvModelT V .verified X`
(with `ThmValOk` and `EtaFamiliesClosed`) on the glued union `X`, and every leaf's
environment embeds into `X` via `EnvExtThmBlind`. -/
theorem partition_fold_envModelT (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    EnvModelT V .verified X ∧ ∀ j : Fin n, EnvExtThmBlind (leafEnvs j) X := by
  induction hsched with
  | empty => exact ⟨EnvModelT.empty, fun _ => EnvExtThmBlind.refl Env.empty⟩
  | step _ hstep ih => exact partition_step_envModelT hstep ih.1 ih.2

/-- **Public `Ix.Kernel.Model` soundness for a glued multi-leaf partition**. -/
theorem partition_glued_model_sound (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    Nonempty (Ix.Kernel.Model V X) := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT V hsched
  exact ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩

/-- **Consistency (`False`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `False`. -/
theorem partition_no_proof_of_False (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT V hsched
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- **Consistency (`Empty`) for the glued union of a multi-leaf partition**:
no constant in `X` has type `Empty`. -/
theorem partition_no_proof_of_Empty (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) :
    ∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := partition_fold_envModelT V hsched
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-- **Per-leaf consistency (`False`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `False`. -/
theorem partition_leaf_no_proof_of_False (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const falseName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, hExt⟩ := partition_fold_envModelT V hsched
  have h1 : (leafEnvs k).eraseThmVals.find? name = some c.eraseThmVal := by
    rw [Env.find?_eraseThmVals, hf]; rfl
  obtain ⟨cX, hcX, _, hcv⟩ := (hExt k).find_erase_any h1
  rw [ConstantInfo.eraseThmVal_toConstantVal] at hcv
  exact no_constant_of_False mp cX (List.mem_of_find?_eq_some hcX) (by rw [hcv, hty])

/-- **Per-leaf consistency (`Empty`)**: no constant looked up on ANY leaf `k` of a
partition schedule can have type `Empty`. -/
theorem partition_leaf_no_proof_of_Empty (V : Type w) [SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Env md} {X : Env md}
    (hsched : PartitionSchedule n leafEnvs X) (k : Fin n)
    {name : Key md} {c : ConstantInfo md}
    (hf : (leafEnvs k).find? name = some c)
    (hty : c.toConstantVal.type = .const emptyName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, hExt⟩ := partition_fold_envModelT V hsched
  have h1 : (leafEnvs k).eraseThmVals.find? name = some c.eraseThmVal := by
    rw [Env.find?_eraseThmVals, hf]; rfl
  obtain ⟨cX, hcX, _, hcv⟩ := (hExt k).find_erase_any h1
  rw [ConstantInfo.eraseThmVal_toConstantVal] at hcv
  exact no_constant_of_Empty mp cX (List.mem_of_find?_eq_some hcX) (by rw [hcv, hty])

end Ix.Kernel
