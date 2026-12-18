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

set_option maxHeartbeats 2400000

@[expose] public section

/-!
# Partition coherence: judgement lift, theorem-value-blind congruence and weakening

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
3. **`K1` + non-`Prop` projection-guard declaration weakening**:
   `DeclRunJ.weaken_coherent_indRoutes` along any `EnvExtCoherent env X`.
4. **Extending `EnvExtCoherent` and `EnvExtThmBlind`** across synchronized owned steps.

The owned-step gluing, the `K1–K5` laws, the assumed-step preservation, cross-leaf
isolation and the multi-leaf schedules over the circuit step are in
`Model/PartitionCoherence.lean`, which builds on this file and on the uniform-route
counterparts in `Model/PartitionCoherenceU.lean`.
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
  whnf : ∀ {env d e w}, J₁.whnf env d e w → J₂.whnf env d e w

/-- Every `Red.deltaThm`-free judgement in `rulesJND` embeds into full `Model.rulesJ`. -/
theorem rulesJND_to_rulesJ : JudgementsHom (rulesJND (md := md)) (rulesJ (md := md)) where
  annot := fun h => h
  infer := fun h => inferND_self h
  defeq := fun h => defEqND_self h
  sort := fun h => redND_self h
  isZero := fun h => h
  thmValue := fun _ _ => rfl
  whnf := fun h => redND_self h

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
(`.thmInfo cv _ ↦ .thmInfo cv (.bvar 0)`) and erase semantically vacuous `guards` lists
on non-`Prop` projection tables (`ProjTable.canonNonPropGuards`). -/
def ConstantInfo.canonCoherent : ConstantInfo md → ConstantInfo md
  | .thmInfo cv _ => .thmInfo cv (.bvar 0)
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

/-- Whether `c` is a theorem or a projection table (the two constant kinds normalized by
`ConstantInfo.canonCoherent`). -/
def ConstantInfo.isThmOrProj : ConstantInfo md → Bool
  | .thmInfo _ _ => true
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
    | thmInfo _ _ | projInfo _ => exact nomatch hnt
    | _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | projInfo _ =>
    cases c' with
    | thmInfo _ _ | projInfo _ => exact nomatch hnt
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
      · rintro (⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, _, _⟩ | h)
        · cases h1; cases h2; rfl
        · exact nomatch h1
        · cases h; rfl
    | _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, _, h2⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h2
        · exact nomatch h1
        · exact nomatch h
  | projInfo tbl₁ =>
    cases c₂ with
    | projInfo tbl₂ =>
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨tbl₁, tbl₂, rfl, rfl, ConstantInfo.projInfo.inj h⟩)
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, h1, h2, hcg⟩ | h)
        · exact nomatch h1
        · cases h1; cases h2; exact congrArg ConstantInfo.projInfo hcg
        · cases h; rfl
    | _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, _, h2, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h2
        · exact nomatch h
  | _ =>
    cases c₂ with
    | thmInfo _ _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h
    | projInfo _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h1
        · exact nomatch h
    | _ =>
      constructor
      · intro h; exact Or.inr (Or.inr h)
      · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _, _⟩ | h)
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
        ⟨cv, v₁, v₂, rfl, rfl⟩ | ⟨t1, t2, rfl, rfl, hcg⟩ | rfl
      · exact Or.inr (Or.inl ⟨cv, v₁, v₂, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t1, t2, rfl, rfl, hcg⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c₁, rfl, rfl⟩))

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
  rcases h.find_cases k with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨t1, t2, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
  · rw [h1, h2]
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
    ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨t1, t2, h1, h2, hcg⟩ | ⟨c, h1, h2⟩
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
    rcases h.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some,
        ConstantInfo.eraseThmVal]
  | _ => rfl

theorem natLitSupported_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) :
    natLitSupported env₁.eraseThmVals = natLitSupported env₂.eraseThmVals := by
  unfold natLitSupported
  congr 1
  · congr 1
    · rcases h.find_cases natName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal] <;>
        rfl
    · rcases h.find_cases natZeroName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal] <;>
        rfl
  · rcases h.find_cases natSuccName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal] <;>
      rfl

theorem strLitSupported_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) :
    strLitSupported env₁.eraseThmVals = strLitSupported env₂.eraseThmVals := by
  have hcv : ∀ (p : Option (ConstantInfo md) → Bool) (k : Key md),
      (∀ c₁ c₂, c₁.toConstantVal = c₂.toConstantVal → p (some c₁) = p (some c₂)) →
      p (env₁.eraseThmVals.find? k) = p (env₂.eraseThmVals.find? k) := by
    intro p k hp
    rcases h.find_cases k with ⟨h1, h2⟩ | ⟨cv, v₁, v₂, h1, h2⟩ | ⟨t1, t2, h1, h2, hcg⟩ | ⟨c, h1, h2⟩
    · simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none]
    · simp only [Env.find?_eraseThmVals, h1, h2, Option.map_some, ConstantInfo.eraseThmVal]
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
  rcases h.find_cases c with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal]

theorem natAddTyOk_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) :
    Rules.natAddTyOk (env₁.eraseThmVals.find? natAddName) =
      Rules.natAddTyOk (env₂.eraseThmVals.find? natAddName) := by
  rcases h.find_cases natAddName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some,
      ConstantInfo.eraseThmVal, Rules.natAddTyOk]

theorem isUnitLikeTy_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂) (e : Expr md) :
    isUnitLikeTy env₁.eraseThmVals e = isUnitLikeTy env₂.eraseThmVals e := by
  cases e with
  | const c us =>
    simp only [isUnitLikeTy]
    congr 1
    · congr 1
      rcases h.find_cases punitName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal]
    · rcases h.find_cases punitRecName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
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
  rcases h.find_cases (projFnName T j) with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
    simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some, ConstantInfo.eraseThmVal]

theorem headTypePW_erase_eq {env₁ env₂ : Env md} (h : EnvCohEquiv env₁ env₂)
    (e : Expr md) (n : Nat) :
    headTypePW env₁.eraseThmVals.find? e n = headTypePW env₂.eraseThmVals.find? e n := by
  cases e with
  | const I us =>
    simp only [headTypePW]
    rcases h.find_cases I with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      simp only [Env.find?_eraseThmVals, h1, h2, Option.map_none, Option.map_some,
        ConstantInfo.eraseThmVal, ConstantInfo.isTowerEntry, ConstantInfo.toConstantVal, ↓reduceIte]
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
    rcases h.find_cases c with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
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
    rcases heq.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
      rw [h1, h2]
  · split
    · congr 1
      · rcases heq.find_cases boolTrueName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; rfl
        · rw [h1, h2]
          obtain ⟨_, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
          simp only [ConstantInfo.toConstantVal, hlps]
        · rw [h1, h2]
      · rcases heq.find_cases boolFalseName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
        · rw [h1, h2]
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
    rcases heq.find_cases boolName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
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
  rcases heq.find_cases n with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨c₁, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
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
    rcases heq.find_cases boolTrueName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      obtain ⟨_, hlps, _⟩ := ProjTable.canonNonPropGuards_eq_fields hcg
      simp only [ConstantInfo.toConstantVal, hlps]
    · rw [h1, h2]
  · rcases heq.find_cases boolFalseName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, hcg⟩ | ⟨_, h1, h2⟩
    · rw [h1, h2]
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
        · rcases heq.find_cases iffName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
            rw [h1, h2]
      · rcases heq.find_cases iffIntroName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
          rw [h1, h2]
    · rcases heq.find_cases iffRecName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
        rw [h1, h2]
  · split
    · congr 1
      congr 1
      · congr 1
        · rcases heq.find_cases nonemptyName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
            rw [h1, h2]
        · rcases heq.find_cases nonemptyIntroName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
            rw [h1, h2]
      · rcases heq.find_cases nonemptyRecName with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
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
  rcases heq.find_cases ctor with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨c, h1, h2⟩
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
        rcases heq.find_cases T with ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2⟩ | ⟨_, _, ht1, ht2, _⟩ | ⟨_, ht1, ht2⟩ <;>
          rw [ht1, ht2]
      | _ => rfl
    | _ => rfl

theorem EnvCohEquiv.recRuleEtaOf_eq {env₁ env₂ : Env md} (heq : EnvCohEquiv env₁ env₂)
    (recName ctor : Key md) :
    recRuleEtaOf env₁.find? recName ctor = recRuleEtaOf env₂.find? recName ctor := by
  unfold recRuleEtaOf
  rcases heq.find_cases ctor with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨c, h1, h2⟩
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
        rcases heq.find_cases T with ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2⟩ | ⟨_, _, ht1, ht2, _⟩ | ⟨_, ht1, ht2⟩ <;>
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
  rcases heq.find_cases w with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2⟩ | ⟨_, _, h1, h2, _⟩ | ⟨_, h1, h2⟩ <;>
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
  exact ⟨type', hcv.congr_cohEquiv_rulesJND heq, heqA, hsuf, cvm, mval, hint,
    heq.find?_nonThmProj_mp hfm rfl, hlps, hty⟩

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
    (heq : EnvCohEquiv env₁ env₂) {block : List (ConstantInfo md)}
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
      exact heq.find?_nonThmProj_mp hmod rfl
    | none =>
      rw [hm] at hmod
      exact ⟨fun cvm mval hint hf2 =>
        hmod.1 cvm mval hint (heq.find?_nonThmProj_mpr hf2 rfl), hmod.2⟩
  · rcases htybr with hA | ⟨a1, a2, a3, a4, sty, hsty⟩ | hC
    · exact Or.inl hA
    · exact Or.inr (Or.inl ⟨a1, a2, by rw [← heq.constsResolve_eq]; exact a3, a4,
        sty, rulesJND_infer_of_cohEquiv heq hsty⟩)
    · exact Or.inr (Or.inr (hC.of_cohEquiv heq))

theorem IndRoutesJ.congr_cohEquiv_rulesJND {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {block : List (ConstantInfo md)} {nP : Nat}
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
  · obtain ⟨added, rfl, hT₂⟩ := hT.congr_cohEquiv_rulesJND heq
    exact ⟨added, rfl, Or.inr (Or.inr (Or.inr hT₂))⟩

/-- **Symmetric theorem-value-blind congruence across all declaration kinds and inductive routes**:
if `env₁` and `env₂` agree up to stored theorem values, any `rulesJND` step from `env₁`
replays identically from `env₂` installing the exact same `added` constants (including real
annotated theorem proof terms). -/
theorem DeclRunJ.congr_cohEquiv_indRoutes {env₁ env₁' env₂ : Env md}
    (heq : EnvCohEquiv env₁ env₂) {d : Declaration md}
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d ⟨added ++ env₂.consts⟩ := by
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
      rw [hpin] at h
      obtain ⟨added, rfl, hind₂⟩ := IndRoutesJ.congr_cohEquiv_rulesJND heq h
      exact Or.inr ⟨added, rfl, hind₂⟩

/-- Backwards-compatible `EnvThmEquiv` corollary of `DeclRunJ.congr_cohEquiv_indRoutes`. -/
theorem DeclRunJ.congr_thmEquiv_indRoutes {env₁ env₁' env₂ : Env md}
    (heq : EnvThmEquiv env₁ env₂) {d : Declaration md}
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env₁) env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d env₂) ∨
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND env₂) env₂ d ⟨added ++ env₂.consts⟩ :=
  h.congr_cohEquiv_indRoutes (EnvCohEquiv.of_thmEquiv heq)

/-! ### `K1` + Non-`Prop` Projection-Guard Declaration Weakening (reusing `DeclWeaken.lean`) -/

theorem TwinEnvCompat.canonCoherent {env X : Env md} (hc : TwinEnvCompat env X) :
    TwinEnvCompat env.canonCoherent X.canonCoherent where
  ctorTypesResolve := fun {k} {cv} {cnP} {cnF} hf => by
    rw [Expr.constsResolve_canonCoherent]
    exact hc.ctorTypesResolve (Env.find?_canonCoherent_nonThmProj_mp hf rfl)
  recCtorsResolve := fun hf r hr => by
    rw [Env.find?_canonCoherent_isSome]
    exact hc.recCtorsResolve (Env.find?_canonCoherent_nonThmProj_mp hf rfl) r hr
  noLateModel := fun hf hno cvm mval hint hX =>
    hc.noLateModel (Env.find?_canonCoherent_nonThmProj_mp hf rfl)
      (fun c m h hf1 => hno c m h (Env.find?_canonCoherent_nonThmProj_mpr hf1 rfl))
      cvm mval hint (Env.find?_canonCoherent_nonThmProj_mp hX rfl)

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

/-- **Coherent declaration weakening across all declaration kinds and inductive routes**:
weakens any `rulesJND` declaration run from a leaf environment `env` (whose assumed theorems
may carry placeholders and whose assumed non-`Prop` structures may carry dummy `guards` such
as `[.zero, ...]`) to any glued environment `X` satisfying `EnvExtCoherent env X`, adding the
exact same `added` constants. -/
theorem DeclRunJ.weaken_coherent_indRoutes {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtCoherent env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND X) X d ⟨added ++ X.consts⟩ := by
  have heqL := EnvCohEquiv.of_canonCoherent_right env
  have heqR := EnvCohEquiv.of_canonCoherent_left X
  rcases h.congr_cohEquiv_indRoutes heqL with ⟨rfl, -⟩ | ⟨added, rfl, hE⟩
  · exact Or.inl rfl
  · rcases DeclRunJ.weaken_indRoutes judgementsWeaken_rulesJND hx.toEnvExt_canonCoherent
      hcompat.canonCoherent hfresh.canonCoherent
      (fun b nP hd hpin => (hfreshInd b nP hd hpin).canonCoherent) hE with hnoop | ⟨added', hlen, hXE⟩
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
      rcases hXE.congr_cohEquiv_indRoutes heqR with ⟨hnoop', -⟩ | ⟨added'', hEq', hX⟩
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

/-- **`K1` Theorem-value-blind declaration weakening across all declaration kinds and inductive routes**:
backwards-compatible corollary of `DeclRunJ.weaken_coherent_indRoutes`. -/
theorem DeclRunJ.weaken_thmBlind_indRoutes {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExtThmBlind env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (h : DeclRunJ rulesJND (IndRoutesJ rulesJND env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ rulesJND (IndRoutesJ rulesJND X) X d ⟨added ++ X.consts⟩ :=
  h.weaken_coherent_indRoutes (EnvExtCoherent.of_envExtThmBlind hx) hcompat hfresh hfreshInd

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
